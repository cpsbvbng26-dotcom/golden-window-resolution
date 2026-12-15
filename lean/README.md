# Lean 4 による形式化

稿（Figshare、DOI [`10.6084/m9.figshare.35050300`](https://doi.org/10.6084/m9.figshare.35050300)）の新しい部分を、Lean 4 と Mathlib で形式化したものです。
定理 3.2(3) と、§4 の定理 A・B・C・D を、`sorry` 無しで証明しています。
稿の新しい結果でないものは証明せず、`axiom` として置いています。
Lu–Steiner–Zou の定理の特別な場合、§2.2 の変数の置き換え、§2.3 の z*(δ) の定め方がそれにあたります。
置いた仮定は、`#print axioms` ですべて見えます。
`GoldenWindow/Defense.lean` は、突かれやすいところへの答えを証明したものです（下の「突かれやすいところと守り」）。

## 版

Lean は 4.15.0 です（`lean-toolchain`）。
Mathlib は v4.15.0 です（`lakefile.lean`、`lake-manifest.json`）。

## 所在

この形式化の範囲・axiom・監査・限界を書いた短い技術報告を、Figshare に稿（Preprint）として置き、このフォルダと根の Lean の設定をまとめた束を添えます。
DOI は [`10.6084/m9.figshare.35335351`](https://doi.org/10.6084/m9.figshare.35335351) です。
2026-12-16 に利用者が DOI を予約し、同じ日（日本時間）に公開しました。
Figshare の API と DataCite で、公開されていることと、上げた二つのファイルがこちらで作ったものと MD5 まで同じことを確かめました。
Figshare の記録の題は、稿の PDF の題と違います。

## ビルドと監査

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` は、`GoldenWindow.lean` が読み込む八つのファイルをすべて組みます。
リポジトリの根でも、`lake exe cache get`、`lake build`、`lake env lean lean/Audit.lean` で同じものが組めます。
根では、MathDB に出す `Submission.lean` も組みます。
`Audit.lean` は、`GoldenWindow` の名の下の宣言をすべて調べます。
`sorryAx` に依る宣言が一つでもあれば、落ちます。
置かれた `axiom` が下の表の四つと食い違えば、落ちます。
下の「何を証明したか」の表に名を挙げた定理は、一つずつ、`Audit.lean` の `expectedDeps` に書いた `axiom` と照らされます。
違うものに依れば、落ちます。
表の「依る axiom」の列は、その行の定理の `expectedDeps` を合わせたものです。
Lean の標準の三つ（`propext`、`Classical.choice`、`Quot.sound`）は、表に書いていません。
2026-12-15 に、この手順でビルドと監査が通ることを確かめました。
同じ日に、`sorry` の定理を一つ足すと監査が落ちること、`axiom` を一つ足すと監査が落ちること、表の定理の依存を一つ書き換えると監査が落ちることも確かめました。
CI（`.github/workflows/verify.yml` の `lean`）は、根と `lean/` の中の両方で、同じ手順を回します。
`verification/check_lean.py` は、ビルドをせずに、このフォルダの形を確かめます。
表の「依る axiom」の列が `Audit.lean` の `expectedDeps` と合うことも、そこで確かめます。

## axiom として置いた結果

| `axiom` | 中身 | 出どころ |
| --- | --- | --- |
| `survivorS_eq_image_survivorK` | 帰着 S = δ⁻¹K（§2.2） | 稿の変数の置き換え。稿も新しい数学としていません |
| `zStar_spec` | 窓の中で Gδ が (0,1) に根を持ち、`zStar δ` がその根であること（§2.3） | z*(δ) の定め方。文献の結果ではありません |
| `known_lu_steiner_zou_measure_zero` | 定理 3.1（S の Lebesgue 測度が零） | Lu–Steiner–Zou の特別な場合 |
| `known_lu_steiner_zou_dimension_formula` | 定理 3.2(1)(2)（次元公式と dim < 1） | Lu–Steiner–Zou [Theorem 1.2 と Lemma 2.7、Proposition 2.5] の特別な場合 |

帰着と測度零の `axiom` には、どの定理も依っていません。
稿の dimB S = dimH S は、Mathlib に箱次元が無いため形式化していません。
`axiom` が正しいかどうかは、形式化した定義（`survivorS`、`returnSet`、`G`、`h`、`dim` など）が紙面の定義と合っているかに懸かります。
合っていなければ、`axiom` は偽になり、そこから何でも導けます。
定義と紙面との突き合わせは、注釈を読み比べた範囲にとどまります。
機械では確かめていません。

`zStar` は、Gδ(z) = 1 の (0,1) の根が在れば、その一つを選ぶものとして定義されています。
そのため `zStar_spec` は、根が在ることだけから出ます。
根が在ることは、次元公式の `axiom` から z = δ^dim をとれば出ます。
`Defense.lean` の `zStar_spec_of_dimension_formula` が、これを次元公式の `axiom` だけから証明しています。
測度零の `axiom` も、`measure_zero_of_dimension_formula` が次元公式の `axiom` だけから証明しています（dimH S < 1 なので、1 次元の Hausdorff 測度、つまり Lebesgue 測度が 0 になる）。
受け取った `axiom` の宣言は残しているので、`#print axioms` にはそのまま出ます。
主定理の `#print axioms` には、`zStar_spec` と次元公式の二つが出ます。
主定理を `zStar_spec` 無しに証明し直してはいません。
`zStar_spec` が次元公式から出るので、中身としては次元公式一つに頼っている、というところまでが言えることです。

## 何を証明したか

| 稿の結果 | Lean の名 | 状態 | 依る axiom |
| --- | --- | --- | --- |
| 定理 3.2(3)：S の次元の、曲線に沿った狭義単調性・連続性・両端の極限 | `theorem_3_2_3_along_curve`（`Basic.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 3.2 の Tδ（利得の集合）についての部分 | なし | 形式化していない（Tδ を定義していない） | なし |
| 定理 A(1)：min(Aδ∖{1}) = N、帰還の長さの差、次元の上下の界と左の等号の条件 | `theoremA_one`（`TheoremA.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 A(2) の前半：W(N) < N log(1/ζN) < W(N)/(1 − W(N)/N) | `theoremA_two`（`TheoremA.lean`） | 証明済み | なし |
| 定理 A(2) の後半と A(3)：N log(1/ηN) = W(N)(1 + O(log N/N))、dim の漸近の形 | `theoremA_two_three`（`TheoremA.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 B の定数：A* が δ = 2/3 での帰還集合であること、Σ (2/3)ⁿ = 1、M と C が正であること | `AStar_eq_returnSet`、`tsum_pow_AStar`、`M_pos`、`C_pos`（`TheoremBC.lean`） | 証明済み | なし |
| 定理 B の M のもう一つの表し方 Σ (2/3)ʲ Tʲ(1) | `M_eq_tsum_betaTransform`（`TheoremB.lean`） | 証明済み | なし |
| 定理 B：(1 − dim)/(2/3 − δ) → C | `theoremB`（`TheoremB.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 C(1) の前半：U が開集合であること | `isOpen_plateauU`（`TheoremBC.lean`） | 証明済み | なし |
| 定理 C(1) の後半：Aδ が U の各成分の上で一定の有限集合であること | `theoremC1_component`（`TheoremBC.lean`） | 証明済み | `zStar_spec` |
| 定理 C(2)：D が可算、E が零集合、U が開・稠密で補集合が零集合 | `theoremC2`（`TheoremCE.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 C(3) のうち、h の連続性・単調性・両端の極限 | `theoremC3_proved_part`（`TheoremBC.lean`） | 証明済み | `zStar_spec` |
| 定理 C(3) のうち、h′ = 0 がほとんどいたるところで成り立つこと | `hasDerivAt_h_eq_zero_ae`（`TheoremCE.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 C(4)：σᵏu ≺ u、u が底 e^h での 1 の貪欲展開であること、単純 Parry 数、成分ごとに h が異なること、台地の同定 | `theoremC4_unconditional`（`TheoremC45.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 C(5)：dim の狭義単調性、dim′ の式がほとんどいたるところで成り立つこと、dim が絶対連続でないこと | `theoremC5_unconditional`（`TheoremC45.lean`） | 証明済み | `zStar_spec`、`known_lu_steiner_zou_dimension_formula` |
| 定理 D：三つの恒等式と、二つの閾値が δ3(c/b) に一致すること | `theoremD`（`TheoremD.lean`） | 証明済み | なし |
| 守り：dimH S は ⊤ にならず、dim の toReal は何も失わない | `dimH_survivorS_ne_top`（`Defense.lean`） | 証明済み | なし |
| 守り：`zStar_spec` は次元公式から出る | `zStar_spec_of_dimension_formula`（`Defense.lean`） | 証明済み | `known_lu_steiner_zou_dimension_formula` |
| 守り：測度零は次元公式から出る | `measure_zero_of_dimension_formula`（`Defense.lean`） | 証明済み | `known_lu_steiner_zou_dimension_formula` |
| 守り：S のアフィン像に挟まれた集合は、S と同じ次元を持ち、S が零集合なら零集合 | `dimH_eq_and_null_of_affine_sandwich`（`Defense.lean`） | 証明済み | なし |

## 紙面と違うところ

形式化した定理の文は、次の二つを除いて紙面の文に沿っています。
残りは、証明の経路と、紙面が前提にしている語の扱いの違いです。

- 定理 D では、輪番が均衡である条件と (C,D,C) の枝が使える条件を、稿が述べる判定（Σrot ≥ 0、Σseg ≥ 0）のまま定義に置いています。紙面はこの同値を定理の文の中で述べていますが、形式化していません。
- 定理 C(5) の「dim は絶対連続でない」は、「窓の中のどの区間 [a, b] の上でも絶対連続である、ということは無い」という形で述べています（`theoremC5_unconditional`）。紙面の一言を、このように読んだものです。
- 定理 B は、紙面の平均値の定理の一歩を、商を両側から挟む評価に置き換えています（`TheoremB.lean` の冒頭）。
- 定理 C(2) の E が零集合であることは、紙面の密度定理の経路ではなく、円筒による被覆と測度の縮み（紙面の Lemma T の一部）で示しています（`TheoremCE.lean` の冒頭）。この経路は、エントロピーと h の同定と dim < 1 を使うので、次元公式の `axiom` に依ります。
- 定理 C(4) と C(5) の語は、Mathlib に無いので `TheoremC45.lean` の中で定義しています。絶対連続（`AbsolutelyContinuousOn`）は、互いに素な有限個の区間による ε-δ の形です。1 の貪欲展開（`IsGreedyExpansionOfOne`）は、桁が 0 と 1 の場合に限った剰余の算法の形です。底が 2 のときはこの形では 1 の展開が正しく出ないので、正しいのは底が 2 未満のときです。単純 Parry 数（`IsSimpleParryNumber`）は、その展開が有限であることです。台地（`IsNondegeneratePlateauLevel`）は、窓の中の長さのある区間の上で h がとる値です。この稿の底 e^h は、h < log(1/δ) < log φ から φ 未満で、2 未満なので、この限り方で足ります。
- 定理 A(1) の帰還の長さの差は、紙面の「Aδ∖{1} の隣り合う元」より広く、Aδ の任意の二元について示しています。
- `TheoremA.lean` の大きな証明の二つに、`set_option maxHeartbeats 400000 in` が付いています。

## 突かれやすいところと守り

2026-12-15 に、攻める側の読み手として別の担当に紙面と Lean を読ませ、突かれやすいところを挙げさせました。
致命的なものは見つかりませんでした。
挙がったものと、それへの答えを並べます。
守りと書いたものは、機械で確かめています。
残ると書いたものは、機械では塞いでいません。

| 突かれやすいところ | 答え | 状態 |
| --- | --- | --- |
| 予想は利得の集合 Tδ についてだが、Lean は Tδ を定義していない | S のアフィン像に挟まれた集合へ、次元と零集合を移す一歩は `dimH_eq_and_null_of_affine_sandwich` で証明した。Tδ がそのように挟まれること自体（二つの包含）は、紙面が [note] に引いて述べるだけである | 移す一歩は守り、二つの包含は残る |
| 次元公式は `axiom` で、Lu–Steiner–Zou の特別な場合だという同一視は紙面の上の議論である。LSZ の Ω_{a,b} は 1^∞ や許されない頭 1^k を含み、穴 (t,1) と穴 (t/β,1/β) の生き残りの集合も等しくはない（等しいのは次元だけ）。ℓ(0w,10^∞) と 1_{Aδ} の同一視も、紙面は述べるだけである | 紙面は初等的な証明を与えている。LSZ の根との一致は、紙面の表では七つの δ で数値を比べただけである | 残る |
| `zStar_spec` は根拠の薄い仮定ではないか | 次元公式から証明した（`zStar_spec_of_dimension_formula`） | 守り |
| 測度零は仮定ではないか | 次元公式から証明した（`measure_zero_of_dimension_formula`） | 守り |
| dim は toReal なので、dimH が ⊤ なら 0 に化ける | dimH S ≤ 1 を証明した（`dimH_survivorS_ne_top`） | 守り |
| 形式化した定義が紙面と違えば、`axiom` が偽になり何でも出る（強制路から h まで） | `forcedPath`・`returnSet`・`G`・`zStar`・`h` を Python に一字ずつ写し、紙面に印字された数（台地 {1, 4} の h と両端の dim、1/φ + 10⁻¹⁰ と 10⁻⁸⁰ の Aδ と dim、2/3 − 10⁻⁴・10⁻⁶・10⁻¹⁰ の比）が出ることを確かめた（`verification/check_lean_defs.py`）。紙面の台本と同じ定義から出した数なので、食い違いが無いことの確かめであって、別の道からの確かめではない。強制路がちょうど 1 か δX を踏む可算個の δ での境界の取り方は数では見えないので、読み比べで確かめた | 守り（境界は読み比べ） |
| 同じ攻め（S の側）：`survivorS`・`T`・`L`・`R`・`H`・`survivorK`・`betaTransform`・`holeEnd` | 台本では写していない。2026-12-15 に、こちらと攻める側の担当がそれぞれ紙面 §2 と読み比べ、どちらも合っていると判断した | 残る（読み比べだけ） |
| S は `axiom` の中にしか出てこず、符号化の集合 Ωδ と S の対応は Lean で証明していない | 対応は紙面 §3 の初等的な議論である | 残る |
| 定理 3.2(3) は Lu–Steiner–Zou の Theorem 1.4 から短く導けるのではないか（新しさへの攻め） | 紙面は Theorem 1.4 の証明を確かめておらず、定理 E をそれに条件付けている。3.2(3) の証明はそれに頼らない初等的なもので、Lean はその証明を通した | 新しさの主張は紙面の書き方どおり（読んだ文献には無かった）で、残る |
| 紙面の左連続性の証明の書き方が粗い（r が導入されていない。sₖ = 1 は「最後の元の後」ではなく、最後の元を作る位置に出る） | Lean の `continuousOn_h_window` が証明を通している。紙面は凍結してあり、書き方は直していない | Lean では守り、紙面の書き方は残る |
| Submission.lean の依存が黙って変わる | `#print axioms` の出力を `#guard_msgs` で固定した。変われば `lake build` が落ちる | 守り |
| `sorry` や、検査を素通りする書き方（`native_decide` など）が紛れる | `Audit.lean` が `sorryAx` を数え、`check_lean.py` がその書き方を探す | 守り |
| dimB S = dimH S は形式化していない | Mathlib に箱次元が無い | 残る |
| 紙面の細かい書き方：sₖ = 1 のとき Aδ は有限だが強制路は止まらず、「n* = max Aδ（止まらなければ ∞）」の書き方とぶつかる。h > 0 を凍結した [v1] に引いている（Aδ が二つ以上の元を持つことからすぐ出る）。測度零を LSZ の Proposition 2.5 に帰しているが、測度零は dim < 1 から出る | 恒等式 (F3) はこの場合も成り立つ。Lean の `h_pos_of_mem_window` と `measure_zero_of_dimension_formula` は、それぞれを次元公式から証明している。紙面は凍結してあり、書き方は直していない。LSZ の Proposition 2.5 の中身は、ここでは読み直していない | 残る |
| 査読を受けていない | 稿はプレプリントである | 残る |

「絶対の守り」は無いと考えています。
Lean が守れるのは、置いた `axiom` と、形式化した定義を受け入れた先までです。
その手前（Tδ の二つの包含、次元公式、定義の写し方）は、紙面と読み比べと数で支えています。

## 形式化の経路

定理 3.2(3) は、稿 §3 と同じく、エントロピー h を経て証明しています。
次元公式 dim = h / log(1/δ) から、h の単調性・連続性・両端の極限を dim に移します。
両端の極限は、帰還の間隔の評価と、恒等式 (F3) Gδ(δ) = δX + δ^{n*}(1 − s_{n*−1}) から出しています。
h の単調性は、符号化の集合 Ωδ の語の数と位相的エントロピーを自前で組み、初帰還の分解でエントロピーと h が等しいことを示して出しています（`entropy_eq_h`）。
Mathlib には部分シフトの位相的エントロピーが無いためです。
h の右連続性は語の数の右連続性から、左連続性は Aδ の有限部分が保たれることとブロックの繰り返しから出しています（`continuousOn_h_window`）。
§4 は、第八段階と第九段階で証明しました。
各段の細部は、各ファイルの冒頭と本文の注釈にあります。

## 残りの作業の順序（定理 3.2(3) まで）

`Basic.lean` の注釈が「ordered list」「item」と呼ぶのは、次の並びです。
第三段階で、早く証明できる順に並べたものです。
受け取った README にあった表を写しました。
`Basic.lean` の注釈が名を挙げるのは項 2 から項 10 までで、項 1 の中身はその README だけにあります。
どれも済んでいます。

| 項 | 中身 | 済んだ段階 |
| --- | --- | --- |
| 1 | 窓の代数、強制路の初項、G の評価、両端の初等的な極限 | 第三段階 |
| 2 | (F2) の一般形と強制路の範囲（停止の条件を仮定に入れた形） | 第四段階 |
| 3 | 右連続性の集合の形 Ωδ = ⋂ Ωδ′ | 第四段階 |
| 4 | 左端での帰還の間隔 | 第四段階 |
| 5 | 左端の極限 h → 0 | 第四段階 |
| 6 | 恒等式 (F3) | 第四段階 |
| 7 | 右端の極限 h → log(3/2) | 第四段階 |
| 8 | h の単調性（語の数、Fekete の補題、`entropy_eq_h`） | 第五段階・第六段階 |
| 9 | h の連続性 | 第七段階 |
| 10 | 主定理の組み立て | 第七段階 |

`Basic.lean` と `TheoremBC.lean` の本文の注釈は、それぞれの段階を書いた時点の状態を述べています。
`Basic.lean` で、後の段階で済んだことを「まだ」と書いた箇所には、2026-12-15 に、どこで済んだかを書き足しました。
`TheoremBC.lean` には、本文が第八段階の状態を述べていることを冒頭に書き足しました。
そのうえで、本文の二か所に、どこで済んだかを書き足しました。

## 注釈の直し

受け取ったファイルの注釈を、2026-12-15 に、ファイルの中身と紙面に合わせて直しました。

- `Basic.lean` の冒頭は、§4 をまだ形式化していないと書いていました。§4 のファイルの名を書きました。
- `Basic.lean` の本文は、受け取った README の注記と順序の表を指していました。その README はここに置いていません。上の「残りの作業の順序」を置き、指す先を直しました。
- `Basic.lean` の本文の五か所は、エントロピーと h の同定や h の三つの性質を「まだ」と書いていました。どの段階で済んだかを書き足しました。
- `Basic.lean` の主定理の注釈は、Tδ についても同じことが成り立つと書いていました。Tδ は定義されていません。稿がそう述べることと、形式化していないことに直しました。
- `Basic.lean` の Lu–Steiner–Zou の引用は、紙面の「Theorem 1.2 with Lemma 2.7, and Proposition 2.5」に合わせました。
- `TheoremBC.lean` の冒頭と本文の二か所は、第八段階の時点で、定理 B・M のもう一つの表し方・E が零集合であること・C(4)・dim が絶対連続でないことを「まだ」と書いていました。第九段階でどのファイルで済んだかを書き足しました。
- `TheoremCE.lean` の本文の一か所は、dim が絶対連続でないことを「ここでは証明していない」と書いていました。`TheoremC45.lean` にあることに直しました。

証明の中身には手を入れていません。

## 言語モデルの利用

このフォルダの Lean のコードと注釈を書いた道具は、受け取ったファイルに記録がありません。
所有者は、たぶん Muse（Meta）だと述べています。
確かめてはいません。
このリポジトリに入れる作業は、Claude Code（Anthropic）で行いました。
ビルド、`Audit.lean` による監査、注釈の直し、この README がそれにあたります。
`GoldenWindow/Defense.lean` と `verification/check_lean_defs.py` は、Claude Code で書きました。
突かれやすいところを挙げる読み手も、Claude Code の別の担当です。
内容の責任は著者が負います。
Claude は著者ではありません。

## ライセンス

このフォルダのコードは MIT（`../LICENSE-CODE`）です。
2026-12-15 に、所有者が MIT と決めました。
同じ日に、Lean と Mathlib に合わせて Apache 2.0 にする案も出ました。
MIT のままにしました。
MIT は OSI の承認したライセンスで、Apache 2.0 の Mathlib を依存として取ってくることと矛盾しません。
Apache 2.0 で増えるのは主に特許の許諾で、証明のコードでは効く場面がありません。
サブディレクトリのライセンスが GitHub の判定に出ないことは、どちらを選んでも同じです。
Mathlib はこのフォルダに含めていません。
`lake exe cache get` と `lake build` が取ってくるもので、Mathlib のライセンス（Apache 2.0）に従います。
