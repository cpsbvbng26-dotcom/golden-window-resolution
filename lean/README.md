# Lean 4 による形式化

稿（Figshare、DOI [`10.6084/m9.figshare.35050300`](https://doi.org/10.6084/m9.figshare.35050300)）の新しい部分を、Lean 4 と Mathlib で形式化したものです。
既に知られている結果は証明せず、`axiom` として置いています。
置いた仮定は、`#print axioms` ですべて見えます。

## 版

Lean は 4.15.0 です（`lean-toolchain`）。
Mathlib は v4.15.0 です（`lakefile.lean`、`lake-manifest.json`）。

## ビルドと監査

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` は、`GoldenWindow.lean` が読み込む四つのファイルをすべて組みます。
`Audit.lean` は、`GoldenWindow` の名の下の宣言をすべて調べます。
`sorryAx` に依る宣言が一つでもあれば、落ちます。
置かれた `axiom` が下の表の四つと食い違えば、落ちます。
主定理 `theorem_3_2_3_along_curve` が、Lean の標準の三つ（`propext`、`Classical.choice`、`Quot.sound`）と `zStar_spec` と次元公式のほかの `axiom` に依れば、落ちます。
2026-12-15 に、この手順でビルドと監査が通ることを確かめました。
同じ日に、`sorry` の定理を一つ足すと監査が落ちること、`axiom` を一つ足すと監査が落ちることも確かめました。
CI（`.github/workflows/verify.yml` の `lean`）も、同じ手順を回します。
`verification/check_lean.py` は、ビルドをせずに、このフォルダの形を確かめます。

## axiom として置いた結果

| `axiom` | 中身 | 出どころ |
| --- | --- | --- |
| `survivorS_eq_image_survivorK` | 帰着 S = δ⁻¹K（§2.2） | 変数の置き換え。稿も新しい数学としていません |
| `zStar_spec` | 窓の中で Gδ が (0,1) に根を持ち、`zStar δ` がその根であること（§2.3） | z*(δ) の定め方 |
| `known_lu_steiner_zou_measure_zero` | 定理 3.1（S の Lebesgue 測度が零） | Lu–Steiner–Zou の特別な場合 |
| `known_lu_steiner_zou_dimension_formula` | 定理 3.2(1)(2)（次元公式と dim < 1） | Lu–Steiner–Zou [Theorem 1.2, Proposition 2.5] の特別な場合 |

主定理が依る `axiom` は、`zStar_spec` と次元公式の二つです。
帰着と測度零の `axiom` には依りません。
稿の dimB S = dimH S は、Mathlib に箱次元が無いため形式化していません。
`axiom` が正しいかどうかは、形式化した定義（`survivorS`、`returnSet`、`G`、`h`、`dim` など）が紙面の定義と合っているかに懸かります。
合っていなければ、`axiom` は偽になり、そこから何でも導けます。
定義と紙面との突き合わせは、注釈を読み比べた範囲にとどまります。
機械では確かめていません。

## 何を証明したか

| 稿の結果 | Lean の名 | 状態 |
| --- | --- | --- |
| 定理 3.2(3)：曲線に沿った次元の狭義単調性・連続性・両端の極限 | `theorem_3_2_3_along_curve`（`Basic.lean`） | 証明済み |
| 定理 A(2) の前半：W(N) < N log(1/ζN) < W(N)/(1 − W(N)/N) | `theoremA_two`（`TheoremA.lean`） | 証明済み |
| 定理 A(1)、A(2) の後半、A(3) | なし | 形式化の途中 |
| 定理 B の定数：A* が δ = 2/3 での帰還集合であること、Σ (2/3)ⁿ = 1、M と C が正であること | `AStar_eq_returnSet`、`tsum_pow_AStar`、`M_pos`、`C_pos`（`TheoremBC.lean`） | 証明済み |
| 定理 B の極限 | なし | 形式化の途中 |
| 定理 C(1)：U が開集合で、Aδ が U の各成分の上で一定の有限集合であること | `isOpen_plateauU`、`theoremC1_component`（`TheoremBC.lean`） | 証明済み |
| 定理 C(3)(5) の、U の上での点ごとの中身 | `hasDerivAt_h_of_mem_plateauU`、`hasDerivAt_dim_of_mem_plateauU`（`TheoremBC.lean`） | 証明済み |
| 定理 C(2)、C(4) | なし | 形式化の途中 |
| 定理 D：三つの恒等式と、二つの閾値が δ3(c/b) に一致すること | `theoremD`（`TheoremD.lean`） | 証明済み |

定理 D では、輪番が均衡である条件と (C,D,C) の枝が使える条件を、稿が述べる判定（Σrot ≥ 0、Σseg ≥ 0）のまま定義に置いています。
その判定が均衡の条件と同値であることは、形式化していません。
§4 の残りの形式化は進んでいます。
ここに置いたのは 2026-12-15 の時点のものです。

## 形式化の経路

定理 3.2(3) は、稿 §3 と同じく、エントロピー h を経て証明しています。
次元公式 dim = h / log(1/δ) から、h の単調性・連続性・両端の極限を dim に移します。
両端の極限は、帰還の間隔の評価と、恒等式 (F3) Gδ(δ) = δX + δ^{n*}(1 − s_{n*−1}) から出しています。
h の単調性は、符号化の集合 Ωδ の語の数と位相的エントロピーを自前で組み、初帰還の分解でエントロピーと h が等しいことを示して出しています（`entropy_eq_h`）。
Mathlib には部分シフトの位相的エントロピーが無いためです。
h の右連続性は語の数の右連続性から、左連続性は Aδ の有限部分が保たれることとブロックの繰り返しから出しています（`continuousOn_h_window`）。
各段の細部は、`GoldenWindow/Basic.lean` の注釈にあります。

## 注釈の直し

受け取ったファイルの冒頭の注釈を、2026-12-15 にファイルの中身に合わせて直しました。
`Basic.lean` は、§4 をまだ形式化していないと書いていました。
`TheoremA.lean` は、定理 A(1) を証明したと書いていましたが、ファイルにその定理はありませんでした。
`TheoremBC.lean` は、定理 C(3) と C(5) の一部をここで言い直したと書いていましたが、言い直しの定理はありませんでした。
証明の中身には手を入れていません。
`GoldenWindow.lean` には、§4 の三つのファイルを読み込む行を足しました。
足す前は、`lake build` が §4 のファイルを組んでいませんでした。

## 言語モデルの利用

このフォルダの Lean のコードと注釈を書いた道具は、受け取ったファイルに記録がありません。
所有者は、たぶん Muse（Meta）だと述べています。
確かめてはいません。
このリポジトリに入れる作業は、Claude Code（Anthropic）で行いました。
ビルド、`Audit.lean` による監査、注釈の直し、この README がそれにあたります。
内容の責任は著者が負います。
Claude は著者ではありません。

## ライセンス

このフォルダのコードは MIT（`../LICENSE-CODE`）です。
Mathlib はこのフォルダに含めていません。
`lake exe cache get` と `lake build` が取ってくるもので、Mathlib のライセンス（Apache 2.0）に従います。
