# golden-window-resolution

Figshare に置いた稿（`10.6084/m9.figshare.35050300`）"Resolution of the Golden-Window Conjecture and Related Results on β-Transformations with a Hole and on the Trinity-Infinity Series II Game" の原稿・PDF・台本。
黄金比の窓の予想（Figshare `10.6084/m9.figshare.34419198`）の続き。10 リポジトリの外に置く（sophaxis・deposit-check と同じ扱い）。

## 決めごと

1. **DOI を推測で埋めない**。利用者から受け取った番号だけを書く。この稿の Figshare の番号 `10.6084/m9.figshare.35050300` は、2026-11-18 に受け取った。
2. **公開した PDF を改変しない・再生成しない**。Figshare に載った版は凍結する。誤りは正誤表と `self-correction` に記録する。
3. **所属を書かない**。特定の大学名は、どの綴りでも書かない。`verification/check_text.py` が止める（語は符号で組んであり、ここには書き写さない）。
4. **知られている結果を自分の結果として書かない**。紙面の状態の表（known / not found in the texts read / conditional）と本文を食い違わせない。条件付きの定理（Theorem E）は条件を外さない。
5. **紙面に数を書いたら、出した台本と出力を置き、`check_numbers.py` に一行足す**。小数点以下三桁以上の数で行の無いものは落ちる。
6. **検査の期待値・乱数種を、通すために変えない**。`expected/` は台本の出力そのもの。落ちたら中身を直す。足した検査は壊して落ちることを確かめる（`--break`）。
7. **引用は、読んだものと読み方を紙面に書く**。DOI は文献の確認（lit-check）と査読の記録にある綴りのまま。番号を当てにいかない。
8. **言語モデル利用の開示は消さない。Claude を著者にしない**（紙面・CITATION.cff・README）。
9. 稿と散文は CC BY 4.0、台本は MIT。勝手に変えない。
10. `SECURITY.md` と `.github/ISSUE_TEMPLATE/error-report.yml` と `.github/workflows/empty-issue.yml`（本文の空の issue に答える仕事、2026-11-19）と、突き合わせの受付の `.github/checked-intake/verify.js` と `.github/workflows/checked-intake.yml`（2026-11-19）の五つは、cpsbvbng26-dotcom の正本と一字一句同じに置く。`check_copies.py` がハッシュで見る。受付の設定 `.github/checked-intake/config.json` はこのリポジトリのもので、写しではない。
11. 枝を切って PR にする。コミットは種別ごとに分ける（原稿・PDF・台本・検査・文書）。マージの本文に開示の二行を入れる。
12. **Claude は利用者に命令しない**（cpsbvbng26-dotcom の決めごと 16）。返答・PR・文書に利用者の作業の一覧を書かない。Figshare・Sophaxis への登録のように Claude に触れられないものは、触れられないという事実だけを書く。利用者が自分から手順を求めたときだけ手順を書く。
13. **他人の書いたものを言語モデルに渡さない。**
    運営者のほかの人が書いたもの（issue の題・本文・コメント、図鑑の寄せ書き、知らせ、メール）は、
    Claude にもほかの言語モデルにも渡さない。同意があっても渡さない。
    どの様式にも、言語モデルに渡すことへの同意の欄を置かない。
    Claude は、運営者のほかの人が開いた issue・コメント・投稿・メールを読まない。
    `list_issues` で一覧を取らない（本文も返る）。`search_issues` には `author:cpsbvbng26-dotcom` を付け、
    利用者（運営者）が開いた issue だけを読む。
    2026-11-13 から 2026-11-29 までは、同意の欄に印のある題と本文を読んでいた。その事実は記録から消さない。
    2026-11-30 に利用者が求め、Claude が決めた。
14. **公開の前に、紙面全体に対して敵対的な査読を一度通す**（決めごと 18）。主な主張を導き直し、数を台本と突き合わせ、引用を文献の確認と突き合わせる。各部分が少なくとも十の検査のうちどれを通ったかを記録に書く（決めごと 18 は 2026-11-19 に 3 回から 10 回に引き上げた）。

二つ目の稿 "Joint Continuity in (β, t) of the Hausdorff Dimension of Survivor Sets of β-Transformations with a Hole at 0, for All β > 1" は `continuity/` に置く（原稿 `continuity/paper/`、台本 `continuity/scripts/`、出力 `continuity/expected/`、査読の記録 `continuity/REFEREE.md`）。
Figshare に別の項目として置く稿で、DOI はまだ受け取っていない。受け取るまで番号を書かない。PDF を組み直したら、`check_copies.py` のハッシュと README の頁数を一緒に直す。

黄金比の窓の予想について Figshare に置く五つの品（図・数表・台本の束・ポスター・スライド）と、貼り付ける欄の文面 `figshare/METADATA.md` は `figshare/` に置く（2026-11-24）。
どれも `figshare/build.py` の生成物で、手で直さない。台本を直して作り直し、`SHA256SUMS` も一緒に変わる。数は `expected/` から取り、手で並べない。
台本の束は commit `c2a47fd` に固定してある。固定を動かすなら、`build.py` と `check_figshare.py` の commit と README の数を一緒に直す。
登録は所有者が自分のアカウントで行う。Claude は欄の文面を書くだけで、DOI は受け取るまで書かない。

```
python3 verification/run_scripts.py [curve|edges|symbolic|symbolic-referee|trinity|continuity]   # 台本を回して expected/ と比べる（合わせて二十分ほど。continuity は三十秒ほど）
python3 verification/check_numbers.py      # 紙面の数と台本の出力（--break で壊して確かめる）
python3 verification/check_numbers_continuity.py   # 二つ目の稿の数（--break）
python3 verification/check_text.py         # 所属・使わない語・CITATION.cff（--break）
python3 verification/check_copies.py       # 正本の写し・題・PDF の題・二つの PDF のハッシュ（--break）
python3 figshare/build.py                  # Figshare に置く五つの品を作り直す（要: matplotlib・pdflatex・pdftoppm・全履歴）
python3 verification/check_figshare.py [--rebuild]   # 五つの品の検査（--rebuild で作り直して一字一句比べる。--break）
cd continuity/paper && pdflatex joint-continuity.tex && pdflatex joint-continuity.tex   # 二つ目の稿だけ。凍結した一つ目は組み直さない
```

## 法務の書き方（2026-12-16）

**法に触れないことは、書く理由にならない。** 法務の点検（適法性・権利・個人情報・名の扱い）では、違法かどうかで止めない。
書く必要の無い第三者の名（団体・流派・会社・個人）と、運営者の経歴の細目（学校・稽古した武術・勤め先）は、法に触れなくても省く。迷ったら書かない。
各リポジトリの「書かない」の決めは、サイトの頁だけでなく、外に出す稿・本・登録の記述・README・PR にも掛かる。
2026-12-16 に、創作武術のサイトの Zenodo の稿が、運営者が稽古した武術の団体の名を経歴として書いた。違法ではなかったが、利用者は本来は省くべきだったと言い、すべての法務に掛けるよう求めた。同じ日に、利用者がその稿のファイルを差し替えて名を外した。
