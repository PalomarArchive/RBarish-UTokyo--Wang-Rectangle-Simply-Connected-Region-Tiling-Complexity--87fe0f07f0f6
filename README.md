# Wang-Rectangle-Simply-Connected-Region-Tiling-Complexity: tiling simply connected regions with five Wang tiles having two colors and with three rectangles

Author and maintainer: Robert D. Barish (rbarish@ims.u-tokyo.ac.jp).

Given a finite region of the square grid without holes, can it be tiled with translated copies of a fixed set of tiles? For rectangles, the question is whether the region can be partitioned into copies of the rectangles. For Wang tiles, unit squares with a color on each side, the input also prescribes a color on every edge of the boundary of the region, and neighboring tiles must agree on their common side, as must the tiles along the boundary with the prescribed colors. This repository contains a Lean 4 proof that five Wang tiles and three rectangles suffice for NP-completeness, while every set of fewer tiles gives a problem in P:

> Deciding whether a simply connected region can be tiled is NP-complete for the five Wang tiles 0000, 0010, 1110, 1011, and 0101, even if the input word marks only the colors 0 and 1, and for the three rectangles 97 × 3, 98 × 2938, and 122 × 148. It is in P for every set of at most four Wang tiles, for every set of Wang tiles that show the same color on one of their four sides, and for every set of at most two rectangles.

Consequently, five Wang tiles, three rectangles, and two colors are the least possible numbers if and only if P ≠ NP. The statement for three rectangles proves the conjecture of Pak and Yang (2013). Chao Yang and Jian Shen were the first to publish a proof of this conjecture, in a stronger form; the proof given here, for other rectangles, was developed independently and concurrently (see [Literature](#literature)). The statement for at most two rectangles is the theorem of Rémila (2005), of which this repository contains an independent proof. The statement for five Wang tiles answers the question of Yang and Zhang (2024) whether fewer than 23 Wang tiles suffice. Both hardness proofs pass through a new problem on strings, the feasibility of a prefix-to-suffix rewriting program, which is NP-complete as well.

**Status: all eleven theorems selected by `comparator.json` are proved.** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of them, and there is no `sorry`, `native_decide`, `implemented_by`, or custom axiom outside the statement file `TilingChallenge.lean`. The Lean kernel and the independent kernels NanoDa and con-ron accept the solution (see [Checking](#checking)). The conventions behind the statements (the input words, the frames, the machine model, and the kind of reduction) are fixed under [Terminology](#terminology) and compared with the usual formulations under [Comparison with the usual formulations](#comparison-with-the-usual-formulations).

[![The reduction as an animation](images/15-match.jpg)](video/RBarish_UTokyo_Wang_Rectangle_Tiling_Complexity.mp4)

The picture links to a silent animation of the reductions and of the algorithm for two rectangles, [`video/RBarish_UTokyo_Wang_Rectangle_Tiling_Complexity.mp4`](video/RBarish_UTokyo_Wang_Rectangle_Tiling_Complexity.mp4) (33 min 46 s). The section [The reductions, step by step](#the-reductions-step-by-step) walks through it.

## Terminology

**Cell, region.** A cell is a unit square of the grid, named by two integer coordinates (*x*, *y*), where *x* increases to the east and *y* to the south. A *region* is a nonempty finite set of cells that is connected through sides of cells and whose complement in the plane is connected as well, i.e., a set without holes (`IsRegion`).

**Input word.** A set of cells is given as a binary word: the cell (*x*, *y*) with *x*, *y* ≥ 1 belongs to the set exactly if the bit at the position 2((*x* + *y*)<sup>2</sup> + *x*) is 1 (`wordCells`). A word that does not describe a region is a no-instance of every tiling problem here.

**Wang tile, frame.** A Wang tile is a unit square with a color, a natural number, on each of its sides, and we name it by its colors on the north, east, south, and west sides, e.g., 1110. For Wang tiles, the input also prescribes a color on every edge of the boundary of the region; we refer to these colors as the *frame*. They are marked by the bits at the odd positions of the word (`wordMarks`, `IsFrameOf`). A tiling assigns a tile to every cell, such that the sides of neighboring tiles have the same color and every side on the boundary has the color of the frame (`WangTiling`). A word that does not mark exactly one color on every edge of the boundary describes no frame, and is a no-instance. In the binary variant (`WangTilingBinary`), every color that the word marks is 0 or 1 (`BinaryFrame`); this concerns all marks of the word, including marks on sides that are not on the boundary of the region. Tiles are translated, but never rotated, and each may be used any number of times.

**Rectangle tiling.** For a list of sizes (width × height), a tiling covers the region exactly with translated copies of the rectangles, without overlap (`RectTiling`). Rectangles are never rotated.

**P, NP, NP-complete.** Languages are sets of binary words, and machines, polynomial time, the class P (`InP`), the class NP (`InNP`, by polynomial-time verifiers and polynomially bounded certificates), polynomial-time many-one reductions (`PolyRed`), and NP-completeness (`NPComplete`) are those of the author's Lean 4 proof of the Cook–Levin theorem (see [Literature](#literature)): deterministic Turing machines with one two-way infinite tape over a four-symbol alphabet. The statement file repeats these definitions word for word.

**Prefix-to-suffix rewriting program (PSRP).** A list of steps that edit a binary string at its two ends: *R-Append* adds a bit of free value at the right end; *L-to-R-Rotate* moves the leftmost bit to the right end; *Duplicate-L-to-R-Rotate* moves it there twice; and *Prefix-Match-Delete* deletes the two or three leftmost bits, provided that at least one of them equals a prescribed bit. The steps are carried out once each, in order, starting with the empty string, and we say that a program is *feasible* if the bits of its R-Append steps can be chosen such that every step can be carried out and exactly one bit remains (`Feasible`). PSRP Feasibility is the set of codes of feasible programs (`RewritingFeasibility`).

The terms of the constructions (wire, switch, stored bit, breakpoint, stack, signal, guard) are explained where they first appear in the walkthrough below.

## Statements

`comparator.json` selects eleven theorems. Their statements, with every definition they use, are in `TilingChallenge.lean`, which depends only on Lean core. The proofs are imported by `TilingSolution.lean`.

| Declaration | Statement |
| --- | --- |
| `Tiling.rewritingFeasibility_np_complete` | PSRP Feasibility, the set of codes of feasible prefix-to-suffix rewriting programs, is NP-complete. |
| `Tiling.rectTiling_inNP` | For every finite set of rectangles, the tiling problem on regions is in NP. |
| `Tiling.wangTiling_inNP` | For every finite set of Wang tiles, the tiling problem on framed regions is in NP. |
| `Tiling.threeRectangles_inNP` | In particular, the problem for the three rectangles is in NP. |
| `Tiling.threeRectangles_np_complete` | For the three rectangles 97 × 3, 98 × 2938, and 122 × 148, the tiling problem on regions is NP-complete. |
| `Tiling.fiveTiles_np_complete` | For the five Wang tiles 0000, 0010, 1110, 1011, and 0101, the tiling problem on framed regions is NP-complete. |
| `Tiling.fiveTiles_binary_np_complete` | The same, for the words that mark only the colors 0 and 1, on the boundary of the region or elsewhere. |
| `Tiling.rectTiling_inP_of_length_le_two` | For every set of at most two rectangles, the tiling problem on regions is in P. |
| `Tiling.wangTiling_inP_of_length_le_four` | For every set of at most four Wang tiles, with any colors, the tiling problem on framed regions is in P. |
| `Tiling.wangTiling_inP_of_constant_side` | For every finite set of Wang tiles that show the same color on one of the four sides, the problem is in P; in particular, for every set with only one color. |
| `Tiling.leastPossible` | Each of the following holds if and only if P ≠ NP: three is the least number of rectangles, five the least number of Wang tiles, and two the least number of colors for which the problem is NP-complete. |

**On the hardness proofs.** The video reduces 3-SAT to PSRP Feasibility, and the program of a formula is verified in Lean (`feasible_swept_formulaQ_iff` in `Tiling/Rewriting/Formula.lean`). The compared hardness theorems, however, treat every language in NP at once: the occurrence table of the tableau formula of its verifier, from the Cook–Levin theorem, is compiled into a program in the same manner, with the same gates, and the program is then turned into a framed region for the five Wang tiles, or into a region for the three rectangles.

## Comparison with the usual formulations

The statements follow the usual formulation of the tiling problems on simply connected regions. The first five items below are conventions fixed by the definitions in `TilingChallenge.lean`, and the last one delimits what is claimed.

* **Regions.** A region is connected through sides of cells, and so is its complement: neither the region nor its exterior may hold together only through a corner.
* **Input cell by cell.** The input word is a bitmap of the cells, so that its length is at least linear in the number of cells and at least quadratic in the largest coordinate. Any other list of the cells, with coordinates in unary, differs from it by polynomial-time translations in both directions. A list of the corners of the boundary with coordinates in binary can be exponentially shorter; it gives a different problem, and nothing is claimed about it.
* **No-instances.** A word that describes no region, or that leaves an edge of the boundary without a color, is a no-instance. One direction of `leastPossible` uses this convention: otherwise the problem of the 1 × 1 square, which tiles every region, would have no no-instance.
* **Translations only.** Tiles are never rotated or reflected, so that the rectangles 2 × 3 and 3 × 2 are different tiles. For Wang tiles, every tile may be used any number of times, and without a frame the single tile 0000 would tile every region.
* **Machine model.** P, NP, and polynomial-time many-one reductions are defined by deterministic Turing machines, as in the Cook–Levin development, and P ≠ NP in `leastPossible` refers to these classes.
* **Decision, not counting.** The hardness results concern the decision problems. The reduction to the five Wang tiles is not parsimonious, and nothing is claimed about counting tilings, about regions with holes, or about whether the three rectangles are the smallest possible.

## The reductions, step by step

The animation has three parts, after an introduction: the five Wang tiles, the three rectangles, and the algorithm for two rectangles. It uses one running example, the formula (*x* ∨ *y* ∨ ¬*z*) ∧ (¬*x* ∨ *z* ∨ *w*) ∧ (¬*y* ∨ ¬*z* ∨ ¬*w*), which is satisfied, e.g., by *x* = 0, *y* = 1, *z* = 1, and *w* = 0, but not by any assignment with *x* = 0, *y* = 0, and *z* = 1. The time given with each step is the position in the video of the picture below it.

**Opening slides (0:00 to 1:56).** The first slide names this repository and states what is proved. The introduction then states the starting point, 3-SAT, with the running example, and the results (0:48). The result for five Wang tiles appears to be new (1:21): to the best of our knowledge, the smallest set of Wang tiles for which the problem was previously known to be NP-complete has 23 tiles (Yang and Zhang, 2024). The result for three rectangles settles the conjecture of Pak and Yang (1:38).

![The title slide](images/00a-title.jpg)

![The running example](images/00b-example.jpg)

**1. The plan (1:56).** We reduce in two steps, by way of PSRP Feasibility, a problem on strings that is new.

![From 3-SAT to tiling, by way of a problem on strings](images/01-plan.jpg)

**2. Prefix-to-suffix rewriting programs (2:43).** A step removes a prefix and appends a suffix, either of which may be empty; rules of this form go back to Post (1943). There are four kinds of steps, and the only free choices are the bits of the R-Append steps.

![The four kinds of steps](images/02-steps.jpg)

**3. Patterns (3:19).** A Prefix-Match-Delete has one of four patterns, each a disjunction of the two or three leftmost bits of the string or of their negations. It deletes these bits if its pattern evaluates to True, and cannot be carried out otherwise. Thus, each of the four patterns has exactly one mismatch: 00, 000, 11, or 111.

![The four patterns and their mismatches](images/03-patterns.jpg)

**4. The decision problem (3:49).** PSRP Feasibility asks whether the bits of the R-Append steps can be chosen such that a run from the empty string carries out every step and ends with exactly one bit. The video refers to these chosen bits as the *input string* of the program; the string that the program edits is always empty at the start. It is NP-complete (`rewritingFeasibility_np_complete`). Perhaps the closest problems in the literature are rewriting with programmed rules, bounded Post correspondence, and bounded string rewriting; they are mentioned for comparison only.

![PSRP Feasibility is NP-complete](images/04-theorem.jpg)

**5. An example program (4:41).** A program with seven steps, whose only choices are the bits *a* and *b* of its two R-Append steps. With *a* = 0 and *b* = 0, the prefix of the last step is 000, the mismatch; with *a* = 1 and *b* = 0, it matches, and the program is feasible. A smaller program of the same kind, with five steps and a pattern of two bits, is `exampleProgram` in `Tiling/Rewriting/Formula.lean`, where `exampleProgram_feasible` shows that it is feasible.

![A feasible run of the example program](images/05-example.jpg)

**6. From a formula to a program (5:27).** The program first appends one cell for each variable. Each clause is then checked on a substring of its own, three adjacent cells at the left end of the string, which are copies of the cells of its variables, made by Duplicate-L-to-R-Rotate and negated where the clause has ¬. As no step changes a bit, every literal of a variable reads the one bit chosen for it.

![The substrings of the three clauses](images/06-substrings.jpg)

**7. Gates (6:44).** No step negates a bit or exchanges two bits, and both are built from one gate, NAND: its output is appended as an input bit, and three patterns check that this bit is right, so that only the bits of the variables are free. The program of the example has 285 NAND gates and 64,340 steps: 61,465 rotations, 1,723 duplications, 290 appended bits, and 862 match steps (`exampleFormula_swept`).

![The program as a circuit of NAND gates](images/07-circuit.jpg)

**8. A fixed list (7:22).** Each step moves all cells in the same manner, whatever their values, so the place of each cell after every step is known in advance. A copy of the third cell takes two rotations, a Duplicate-L-to-R-Rotate, and two more rotations. In the Lean program, every such group follows one full turn of the string, and addressed steps are replaced by these *sweeps* (`Tiling/Rewriting/Sweep.lean`).

![Every cell takes the same path, for every assignment](images/08-fixed-list.jpg)

**9. The run (8:38).** The program of the example runs, with the strings evaluated from its Lean definition: of the 862 match steps, 3 check the clauses, 855 check the gates, and 4 delete the variables (`exampleFormula_matches`).

![The run of the program of the example formula](images/09-run.jpg)

**10. Five Wang tiles (9:29).** The tiles 0000, 0010, 1110, 1011, and 0101 use the colors 0 (light yellow) and 1 (green). A small framed region has exactly one tiling, and after one color of its frame is changed, it has none.

![A framed region and its only tiling](images/10-framed-region.jpg)

**11. The tiles, reflected (10:27).** From here on, each tile is drawn reflected along its diagonal. The colors at the top and at the bottom are a bit that comes in and goes out, and the colors at the left and at the right are a signal (orange for on). Two *pass tiles* copy the bit while the signal is off, two *flip tiles* complement it while the signal is on, and the *switch tile* turns the signal on; it fits only on a bit 0, and no tile turns the signal off.

![Pass tiles, flip tiles, and the switch tile](images/11-tiles.jpg)

**12. Rows (11:25).** The frame fixes the signal at the two ends of a row. A row copies its word, flips every bit, or, with the signal off at the left end and on at the right end, is a *switch*: it picks a 0 of the word and flips every bit to the right of it, with one tiling for each 0. Three rows—flip, switch, flip—pick a 1 instead, and we refer to them as a *switch at a 1*.

![The four tilings of a switch](images/12-switch.jpg)

**13. Wires and stored bits (12:37).** A column is a *wire*, which carries one bit down the page, and where a wire ends, its bit must equal the color of the frame. A cell of the string is stored on four wires, as 0100 for 0 and as 0001 for 1, where the frame asks for 0011: a stored 0 needs one switch, and a stored 1 needs two.

![A stored 0 and a stored 1](images/13-stored-bits.jpg)

**14. Breakpoints (13:42).** A *breakpoint* is a place where a wire whose bit is still wrong meets one whose bit is right. A switch changes the count by exactly one, and it lowers the count only if its switch tile stands just to the left of a breakpoint. Every region of the reduction has exactly as many switches as it has breakpoints to remove, so that none of them can be wasted.

![A switch removes one breakpoint](images/14-breakpoints.jpg)

**15. The match step (14:55).** The region of the match step for *x* ∨ *y* ∨ ¬*z*, laid out as in the Lean proof, has eight switches. For the bits 0, 1, and 0, each switch removes one breakpoint, and the region has exactly one tiling.

![The tiled match step](images/15-match.jpg)

**16. A mismatch (15:33).** For the bits 0, 0, and 0, a search that fills the region row by row has 1,413 branches, and all of them stop. For the eight triples of bits, the region has 0, 1, 1, 4, 4, 10, 10, and 23 tilings, i.e., a tiling exactly when the clause is True. The reduction is therefore not parsimonious.

![No tiling for a mismatch](images/16-mismatch.jpg)

**17. Three facts (16:07).** A value is chosen once, in the patch of an R-Append; it is never changed, as its breakpoints stay where they are; and it is copied exactly in a rotation, where the last wire of the new patch, the *guard*, forces the copy. Consequently, a tiling chooses only the bits of the R-Append steps, i.e., an input string of the program in the sense of step 4.

![The new stored bit is a copy of the leftmost one](images/17-copy.jpg)

**18. The region of the formula (17:46).** The beginning of the region for the example, drawn from the Lean definitions and tiled for the assignment of the example. The whole region has 5,809,063 rows in this picture and 821,811,692 cells, and it has a tiling exactly when the formula is satisfiable.

![The beginning of the region of the formula](images/18-region.jpg)

**19. Three rectangles (19:42).** The tiles are now A = 97 × 3, B = 98 × 2938, and C = 122 × 148, with no colors and no frame. Until the end of Part 2, the pictures use the small sizes 8 × 1, 9 × 10, and 11 × 5, which work in the same manner.

![The three rectangles](images/19-rectangles.jpg)

**20. Stacks and stored bits (20:15).** In place of wires there are *stacks*: rectangles of one kind, one below the other. Where a rectangle ends and its neighbors go on, only a rectangle of the same kind fits below, and the steps of the edge of the region decide where each stack begins and ends. Four stacks store a bit, where the place of the C's gives its value.

![A stored bit made of four stacks](images/20-stacks.jpg)

**21. The signal (20:58).** A *signal* is a stack of A's that has to cross the stored bits from left to right. Two neighboring stacks can change places only on a line on which both end; consequently, the signal needs ten rows to cross a 1 and twenty to cross a 0. Where Part 1 has just enough switches, Part 2 has just enough rows.

![The signal cannot cross a stored 0 in ten rows](images/21-signal.jpg)

**22. The match step for rectangles (22:18).** With 50 rows, the signal can cross two 0's, but not three. For the eight triples of bits, the small match step has 0, 4, 4, 38, 4, 38, 38, and 223 tilings.

![The match step for the bits 0, 1, and 0](images/22-match-rectangles.jpg)

**23. Three facts, and the real sizes (22:57).** *Guards*, signals with no room for extra rows, keep every stack of C's on its side, and two signals compare a new stored bit with the one it copies. With the real sizes, a signal that crosses a 0 goes down until A and B end on a common line again, which happens once in every 3 · 2938 = 8814 rows, and a real stored bit has six stacks of B's.

![A real stored bit](images/23-real-bit.jpg)

**24. At most two rectangles (25:45).** Below the threshold, the problem is in P: this is the theorem of Rémila (2005). Several steps of the published proof do not appear to hold as stated, and Part 3 records them with small examples. This part is based on our best efforts at interpreting the published proof, and none of the examples contradicts the theorem, as they concern only its proof.

![The theorem of Rémila, with the disclaimer](images/24-disclaimer.jpg)

**25. Four issues (26:59).** First, an equation between the labels of the endpoints of a path in a tiling group does not imply that the path cuts no tile. Second, consistent labels on the edges of a proposed stair do not imply that the stair can be removed: a region with 105 cells and exactly one tiling loses all tilings after the removal of such a stair. Third, the choice at a vertex of maximal height can remove the only eligible stair of a region with 72 cells and exactly one tiling, which again leaves no tiling. Fourth, the bound on the cost of the search does not hold as argued. The regions of these examples, their tilings, and the absence of tilings after the removals are verified in Lean (`Tiling/Rect/Stairs.lean`).

![A path that passes the test and cuts a tile](images/25a-path.jpg)

![A stair that passes the tests and cannot be removed](images/25b-stair.jpg)

**26. The repair (29:57).** Heights are attached to edges, and a suitably minimal tiling has, at every highest boundary edge, an actual side of a tile at a position that is fixed by a congruence; a proposed stair is tested at every boundary edge on its horizontal sides, including the exposed parts at its turns; and an extraction lemma shows that every tile of a stair that passes these tests occurs in the minimal tiling, so that removing the stair keeps the region tileable. Hence the theorem stands, with a self-contained proof, which is the one formalized here. We neither prove nor refute two further statements of the published article: its quadratic running time, and the connectivity of the set of tilings under local moves.

![How the proof is repaired](images/26-repair.jpg)

**27. The conjecture of Pak and Yang (31:35).** Pak and Yang proved NP-completeness for a fixed set of at most 10<sup>6</sup> rectangles and conjectured that three suffice. Chao Yang and Jian Shen were the first to publish a proof of the conjecture. Our proof was developed independently and concurrently, and we learned of their work after it was complete. Their theorem is stronger than the one we would have claimed: it holds for the far smaller rectangles 26 × 1, 30 × 1, and 7 × 2, and it remains true for row-convex regions, in which the cells of every row form an interval. Furthermore, their reduction from 3-SAT is direct, without Wang tiles as an intermediate step. It is, in our view, very nice work.

![The conjecture of Pak and Yang](images/27-yang-shen.jpg)

**28. What has been shown (32:44 to the end).** The last slide states the results and their assumptions.

![The results and their assumptions](images/28-result.jpg)

### What the proofs have to show

The walkthrough mostly shows the easy direction: a satisfying assignment, or a run of the program, gives a tiling. The work is in the converse, that every tiling arises in this way. For the five Wang tiles, the count of breakpoints shows that a tiling of the region of a program cannot waste a switch anywhere, so that every gadget carries out its step (`Tiling/Wang/`). For the three rectangles, the arithmetic of the heights fixes the lines on which stacks can change places, and a tiling is followed line by line through the region (`Tiling/Rect3/`). For the problems in P, each case is decided by an algorithm that is proved correct and implemented by polynomial-time rounds (`Tiling/Wang4/`, `Tiling/Rect2/`, `Tiling/Poly/`), where the planar facts that they need (rows of a region form a tree, the boundary is one closed walk, labelings by group elements) are proved in `Tiling/Topo/`.

### Simplifications in the video

The program in the video is the program of the example formula; the compared theorems start from an arbitrary language in NP (see [Statements](#statements)). The rectangles of Part 2 have small sizes until its last scene. In Part 2, the side of the C's that means 1 is drawn as fixed; in the real region, a copy stands on the other side than its original, and the side that means 1 alternates accordingly. The counts of tilings and of branches of searches were computed by exhaustive search for the video, outside Lean, from the same lists of operations and regions.

## Provenance

AI assistance is acknowledged. The reduction and the methodology of the proof were designed by the author, Robert D. Barish, who directed the project. For both Wang tiles and rectangles, the number of tiles was reduced in collaboration with GPT-6.2 Astra and GPT-6.3 Astra (OpenAI) and with Claude Opus 5.5, Claude Opus 5.6, and Claude Fable 5.2 (Anthropic). The adaptation of the reduction to three rectangles was designed by the author in collaboration with the same programs, and simplified over repeated rounds of Lean verification. The Lean formalization was written with the assistance of Claude Opus 5.5, Claude Opus 5.6, and Claude Fable 5.2 under the direction of the author, and every proof in it is checked by the Lean kernel. Its machine model and its Cook–Levin theorem come from the author's earlier formalization (see [Literature](#literature)). The documentation, including this README, its pictures, and the video, was prepared with the assistance of Claude Opus 5.5, Claude Opus 5.6, and Claude Fable 5.2 at the request of the author.

## Literature

- Robert D. Barish, *NP-completeness of SAT, 3-SAT and their variants (the Cook–Levin theorem) in Lean 4*, registered as PALOMAR-2026-10-02-000013, version 2, supplies the machine model, the classes P and NP, the reductions, and the Cook–Levin theorem on which the statements here rest. It is the only dependency of this project, pinned in `lakefile.toml`. [Registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-10-02-000013&version=2)
- Igor Pak and Jed Yang, *Tiling simply connected regions with rectangles*, Journal of Combinatorial Theory, Series A 120(7), 2013, pages 1804–1816, prove NP-completeness for a fixed set of at most 10<sup>6</sup> rectangles and conjecture that three rectangles suffice.
- Jed Yang, *Computational Complexity and Decidability of Tileability*, PhD thesis, University of California, Los Angeles, 2013, lowers the number of rectangles to 117, by way of a set of 35 Wang tiles.
- Chao Yang and Zhujun Zhang, *NP-completeness of tiling finite simply connected regions with a fixed set of Wang tiles* (2024), lower the number of rectangles to 111 and the number of Wang tiles to 23, and ask whether fewer than 23 Wang tiles suffice. [arXiv:2405.01017](https://arxiv.org/abs/2405.01017)
- Chao Yang and Jian Shen, *NP-completeness of Tiling Simply Connected Regions with Three Rectangles* (December 2026), give the first published proof of the conjecture of Pak and Yang, for the rectangles 26 × 1, 30 × 1, and 7 × 2 and even for row-convex regions, by a direct reduction from 3-SAT. The proof for three rectangles here was developed independently and concurrently, and does not use their work. [arXiv:2612.31055](https://arxiv.org/abs/2612.31055)
- Eric Rémila, *Tiling a polygon with two kinds of rectangles*, Discrete & Computational Geometry 34(2), 2005, pages 313–330, gives an algorithm for every fixed pair of rectangles on regions without holes. The statement for two rectangles here is his theorem, with an independent, self-contained proof (see step 26).
- Claire Kenyon and Richard Kenyon, *Tiling a polygon with rectangles*, FOCS 1992, pages 610–619, treat two bars; John H. Conway and Jeffrey C. Lagarias, *Tiling with polyominoes and combinatorial group theory*, Journal of Combinatorial Theory, Series A 53(2), 1990, and William P. Thurston, *Conway's tiling groups*, The American Mathematical Monthly 97(8), 1990, introduce the tiling groups.
- Danièle Beauquier, Maurice Nivat, Eric Rémila, and Mike Robson, *Tiling figures of the plane with two bars*, Computational Geometry 5(1), 1995, show that with holes, two bars already give an NP-complete problem.
- Hao Wang, *Proving theorems by pattern recognition—II*, Bell System Technical Journal 40(1), 1961, introduces Wang tiles; Emil L. Post, *Formal reductions of the general combinatorial decision problem*, American Journal of Mathematics 65(2), 1943, uses rules that remove a prefix and append a suffix.
- Joel D. Day, Florin Manea, and Dirk Nowotka, *The hardness of solving simple word equations*, MFCS 2017; Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979 (bounded Post correspondence); and Jie Wang, *Random instances of bounded string rewriting are hard*, Journal of Computing and Information 1, 1995, study problems similar to PSRP Feasibility. They are mentioned for comparison only.

## Repository

The project has 394 Lean files with about 115,000 lines, on Lean core and the pinned Cook–Levin development, without Mathlib.

| Path | Contents |
| --- | --- |
| `TilingChallenge.lean` | The compared statements with all their definitions, on Lean core only, and with the proofs left open |
| `TilingSolution.lean` | The entry point that imports the proofs |
| `Tiling.lean` | The root of the library, which imports every module |
| `comparator.json` | The compared declarations and the three permitted axioms |
| `formalization.yaml` | Metadata for the Palomar registry |
| `Tiling/Grid/` | Cells, regions, input words, and certificates of regions |
| `Tiling/Rewriting/` | Prefix-to-suffix rewriting programs, gates, sweeps, the hardness of PSRP Feasibility, its membership in NP, and the program of a 3-SAT formula (`Formula.lean`) |
| `Tiling/Machines/` | Transducers, verifiers, and the checks used for membership in NP |
| `Tiling/Wang/` | Wang tiles and frames, membership in NP, and the hardness of the five tiles: words on wires, the count of breakpoints, gadgets, boards, and their emitter |
| `Tiling/Rect/` | Tilings by rectangles, membership in NP, the three rectangles, and the examples for the published proof for two rectangles (`Stairs.lean`) |
| `Tiling/Rect3/` | The hardness of the three rectangles: the arithmetic of the heights, the plan of signals, the region of a program, soundness, completeness, and the emitter |
| `Tiling/Wang4/` | At most four Wang tiles and a constant side: symmetries, criteria, the classification of binary palettes, and the algorithms (2-CNF formulas, messages along the tree of rows, integer heights), each carried out by polynomial-time rounds |
| `Tiling/Rect2/` | At most two rectangles: one rectangle, common factors, a side of length one, free products of cyclic groups, a bar and a second rectangle, the general case (heights in the tree of cosets, the highest exterior edge, the extraction lemma, the search for stairs), and the polynomial-time machines of all procedures |
| `Tiling/Poly/` | Tools for polynomial-time algorithms: closure of P, iterated rounds, first-order rounds, and the test whether a word describes a region (`RegionTest.lean`) |
| `Tiling/Topo/` | Planar facts about regions: crossing parity, rows as a tree, the boundary walk, potentials with values in a group, and removing a connected set |
| `Tiling/LeastDefs.lean`, `Tiling/Thresholds.lean`, `Tiling/Least.lean` | Least possible numbers of tiles and colors, and the proof that the thresholds are sharp |
| `images/`, `video/` | The pictures and the animation used in this file |

## Checking

The toolchain is `leanprover/lean4:v4.35.0-rc2`, and the only dependency is the Cook–Levin development at commit `5b2a587059094d045be8e4f718a93ad89fa06005` of <https://github.com/RBarish-UTokyo/NPCompleteness-Lean4>. From the root of the repository:

```sh
lake build TilingChallenge TilingSolution
lake comparator --config=comparator.json
```

`TilingChallenge.lean` builds with exactly eleven `sorry` warnings, one for each open statement. The proofs use no axioms other than `propext`, `Classical.choice`, and `Quot.sound`. Comparator needs `bwrap` for its sandbox.

The following checks were run on this source on a two-core machine on December 25, 2026.

- The default build, `lake build`, succeeds, and `TilingChallenge.lean` builds with its eleven `sorry` warnings and no other message.
- Comparator, run without its sandbox, finds that the statements of `TilingChallenge.lean` and of the proofs agree, and that the proofs use only the three axioms.
- The default Lean kernel accepts the solution in about 30 minutes on one thread, and the independent kernel NanoDa accepts it as well.
- The independent kernel con-ron, which also ships with the toolchain, accepts the export of the solution that Comparator checks (31,578 declarations) in about 45 minutes on one thread, with at most 5 GB of memory.

License: Apache-2.0, see `LICENSE`.
