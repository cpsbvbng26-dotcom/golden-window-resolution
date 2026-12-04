# arXiv への投稿

この稿を arXiv の `math.DS` に出すため、推薦（endorsement）を待っています。

## いまの状態

推薦の依頼は、2026-12-02 より前に送りました。
依頼の文面と推薦者を選んだのは Claude です。
その作業は記録に残っておらず、2026-12-04 に Claude が見つけられませんでした。
誰に何通送ったかは、この記録からは分かりません。
送り先は、分かっても書きません（決めごと 9）。

2026-12-03 と 2026-12-04 の時点で、返事はありません。

## 分類

`math.DS` です。紙面の主分類が MSC 37E05 で、力学系だからです。

## 推薦の条件

条件は trinity-infinity の `ARXIV.md` が原典で確かめています。
2025年12月10日から、数学の区分では、機関のメールだけでは推薦が下りません。
推薦できるのは、同じ分野で 3 か月前から 5 年前までに arXiv に出している人です。

## 依頼に書くこと

推薦者を欺かないため、稿の限界を先に書きます。

1. 名乗りと ORCID と、所属が無いこと。
2. 表題、MSC、Figshare の DOI。
3. 査読を受けていないこと。
4. 結合連続性が条件付きであること。β が (1, 2] では Lu・Steiner・Zou の定理に依ります。β > 1 に広げた二つ目の稿は、Allaart・Kong の補題と、外の査読を通っていない定理 7.1 に依ります。
5. Trinity-Infinity の部の一つの恒等式は、片側を九つの値での計算機の証明書で示していること。
6. Claude Code を使ったこと。紙面に開示の節があります。

推薦者は、紙面が引いて功績を認めている人から選びます。

## 2026-12-04 に作り直した文面

前の文面が見つからなかったので、Claude が作り直しました。

```
Subject: Request for arXiv endorsement (math.DS): golden-window conjecture and beta-transformations with a hole

Dear Professor [name],

My name is Takuya Nemoto (ORCID 0009-0000-1406-0547). I am an undergraduate in Japan with no research affiliation, and I am asking whether you would be willing to endorse me for arXiv in math.DS. I am writing to you because the paper builds directly on your work [the cited paper], which it cites and credits.

Title: Resolution of the Golden-Window Conjecture and Related Results on beta-Transformations with a Hole and on the Trinity-Infinity Series II Game
MSC 2020: 37E05, 28A80, 11A63, 91A20
Current version: https://doi.org/10.6084/m9.figshare.35050300

In short: a set of equilibrium payoffs in a repeated game is, up to scaling, the survivor set of the greedy beta-transformation with a moving hole. Measure zero, the dimension formula and dim < 1 are special cases of a theorem of Lu, Steiner and Zou, and the paper credits them. What the paper adds is that along this curve the dimension is continuous and strictly increasing, its exact rates at both ends, a devil's-staircase description of the entropy, and a joint-continuity statement for the hole at 0.

So that you can judge the request fairly, I state its limits plainly:

1. The paper has not been peer reviewed.
2. The joint-continuity result for the hole at 0 is conditional. On beta in (1, 2] it rests on a continuity theorem of Lu, Steiner and Zou. A separate note extending it to all beta > 1 rests on Lemmas 4.1, 4.2 and 6.2 of Allaart and Kong, and on one theorem of my own paper that has not been externally refereed.
3. Part of the paper checks claims of my own earlier, non-refereed papers on a game. One identity there is proved in one direction for all parameters, but in the other direction only by an exact computer-assisted certificate at nine values.
4. Claude Code (Anthropic) was used to search and read the literature, to draft and check the proofs, to write and run the verification scripts, and to draft the text. The paper discloses this in its own section.

If you are able and willing to endorse, I will send the endorsement code that arXiv issued to me. If not, no reply is needed, and thank you for reading.

Sincerely,
Takuya Nemoto
```
