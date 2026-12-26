> On this branch this package is here because `lean/lattice` imports it. The paper `ropelength/ropelength.tex` and the ropelength notes are on branch `research/handoff`.

# Lean files for `ropelength/ropelength.tex`

Lean 4.25.0 with Mathlib v4.25.0. Build with `lake build`; it also prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

## The theorem
`ropelength_ge_of_alternating` in `Smooth.lean`: for every non-split alternating link type L, R(L) >= 2.7 (Cr(L) + 2).
`ropelength_alternating_thick` is the same statement for one link of thickness at least 1. The links are those of the paper: the unit tangent need not be differentiable.
`ropelength_alternating_link` in `Final.lean` is the case of smooth links, from which the general case follows by smoothing.

**No step of our own paper is assumed.** The theorem has three hypotheses, stated as `Prop` and listed below. Nothing is declared as an `axiom`.
The invariance of the linking number and the change of framing used to be hypotheses too. They are now proved.

## The hypotheses
| Lean | Content | Reference | How close is the wording? |
|---|---|---|---|
| `IsotopyExtensionThm` (`IsotopyThm.lean`) | a locally flat isotopy of a compact manifold X in R^3 is covered by an ambient isotopy | R. D. Edwards, R. C. Kirby, *Deformations of spaces of imbeddings*, Ann. of Math. (2) 93 (1971), 63-88, Corollary 1.4 | The quoted theorem, for X of dimension 1 without boundary and M = R^3. The quotation is in the file. |
| `DynnikovPrasolovThm` (`Contact.lean`) | the largest tb of Legendrian links of type L and of type mL exist, and their sum is -(arc index of L) | I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams. Proof of Jones' conjecture and related questions*, arXiv:1206.0898, Corollary 3 with equation (2) | Their contact form x dy + dz, their piecewise smooth Legendrian links (Section 2.1), their tb (Section 2.3). It joins two statements and identifies rectangular diagrams with arc presentations (Section 4.1); see below. |
| `MortonBeltrami` (`Defs.lean`) | arc index >= crossing number + 2 for non-split alternating links | H. R. Morton, E. Beltrami, *Arc index and the Kauffman polynomial*, Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48, Corollary 6 | The quoted corollary, assumed only for non-split links. Compared with the paper. |

The isotopy extension theorem was compared with the paper of Edwards and Kirby (page 64, and Section 2 for the conventions). Manifolds there are metric and otherwise arbitrary, so M = R^3 is allowed. They define local flatness with cubes, we use discs.

For Dynnikov and Prasolov the quotations are at the top of `Contact.lean`. Equation (2) says -c(R) = tb(L_R) + tb(L_{R^y}), where R^y represents the mirror image. Corollary 3 says that tb(L_R) is the largest possible if R is the simplest diagram of its type. If R is simplest for L, then R^y is simplest for mL, so the two largest numbers add up to -c(R), and the least c(R) is the arc index. This short deduction is not in Lean, because rectangular diagrams are not defined there. The linking number is the Gauss integral.

Morton and Beltrami define an arc presentation as an embedding of L in finitely many pages of an open book of S^3 such that it meets each of them in a single simple arc with ends on the binding (Section 4). `Link.IsArcPresentation` is this definition with the z-axis as binding and half-planes as pages. Their proof of Corollary 6 uses their Theorem 5 and work of Thistlethwaite (*Kauffman's polynomial and alternating links*, Topology 27 (1988), 311-318), through a remark of Cromwell (Banach Center Publ. 42 (1998), 57-64). We cite the corollary and have not read those two papers.

**Limits**
- `ThickLink` asks for (T1) and, in place of (T2), that a chord normal to the link at both ends has length at least 2. `normal_of_discs` proves that (T2) gives this, so no link of the paper is left out.
- If a hypothesis were stated wrongly, the theorem could be empty. They were compared with the three source papers by an AI, not by a human expert. An AI reviewer found no counterexample to earlier versions; `IsotopyExtensionThm` in its present form was not part of that review. `DynnikovPrasolovThm` in its present form was not part of it either. Its sign conventions were tested numerically with `check_tb.py` (unknot -1 and -1, trefoil 1 and -6, Hopf link 0 and -4; the sums are minus the arc indices 2, 5, 4).
- The definitions (link type, arc index, crossing number, alternating, split) are in `Defs.lean` and have not been reviewed by a human expert. Two early drafts had errors that made a hypothesis false; `not_isArcPresentation_one` and the condition `0 < L.n` fixed them. `Examples.lean` checks the round circle only.
- The Lean proof uses smooth lifts, not the polygon of the paper (Lemmas 4.1 to 4.4). It is a different proof of Theorem 1.3.

## From the isotopy extension theorem to links
The proof needs `IsotopyExtension`: the link type does not change along a `RegularFamily`. `isotopyExtension_of_thm` proves it from the quoted theorem.
| File | Step |
|---|---|
| `ParamLemma.lean` | a family of curves that may rest gets parameters without rests, continuous in the time |
| `FlatChart.lean` | a moving arc that is a graph over a line is locally flat (Definition 2.19) |
| `InverseCont.lean` | the inverses of an ambient isotopy depend continuously on the time |
| `Collapse.lean` | the last curve, without its rests, is a component of a link |
| `IsotopyDerive.lean` | [0,1] is covered by short intervals on which the family is locally flat; the ambient isotopies are composed |

## From the theorem of Dynnikov and Prasolov to the lifts
`arcIndex_le_framing`: for two curves of type L, Legendrian in the two contact structures of a frame, the arc index is at most the difference of the contact framing numbers.
| File | Step |
|---|---|
| `LinIso.lean` | the change of coordinates is isotopic to the identity, up to a reflection for one of the two structures |
| `Contact.lean` | the change of coordinates carries the contact form to x dy + dz and the push along the contact normal to the shift along e_z; mirror images |
| `GaussMap.lean` | the Gauss integral under change of parameter, isotopy and reflection |
| `Legend.lean` | the rests are removed, the result is a Legendrian link in the standard structure, its tb is the framing number up to sign |
| `SmoothCells.lean` | the lifts are smooth on every cell and disjoint from their small pushes |

## The change of framing
`Cells.frame_gauss`: if the contact normal makes N half-turns against the horizontal normal, the two linking numbers differ by N/2. No hypothesis is used.
| File | Step |
|---|---|
| `GaussForm.lean`, `LinkingInv.lean` | Stokes for the Gauss form; `linking_invariance` |
| `Push.lean`, `GoodCells.lean` | push-offs along transverse fields are disjoint from the curve; the angle between the two normals |
| `Ramp.lean` | all turns are moved into a window in one vertical cell |
| `LocalTurn.lean`, `TurnFamily.lean` | there the difference of the Gauss integrals is that of a small circle |
| `Meridian.lean` | the linking number of the curve with that circle is the number of turns |
| `FrameTurn.lean`, `ArcBound.lean` | `frame_gauss`; the bound of the arc index by the half-twists |

## How the topological step is proved
| File | Content |
|---|---|
| `Published.lean` | the statements used by the proof, and coordinates |
| `Cells.lean` | curves made of unit cells; the family from the straightened link to a lift is regular |
| `Framing.lean`, `Turns.lean`, `ArcBound.lean` | push-offs, Legendrian lifts, and `arcIndex_le`: the arc index is at most half the number of half-twists of the two lifts |
| `Zig.lean`, `Track.lean`, `Assemble.lean` | the cells of a component that is cut at division points |
| `Triple.lean` | for almost every direction no three points of the link lie on one line of sight |
| `Concrete.lean` | this data for a thick link |
| `Straighten.lean` | the straightening of the short arcs is a regular family |
| `Final.lean` | `topological_step` and the theorem for smooth links |
| `LinkEquiv.lean` | isotopy is an equivalence relation; crossing number, alternating and split respect it |
| `Robust.lean` | curves C^1-close to a thick link are embedded, have its link type, and have no short normal chord |
| `Smooth.lean` | every thick link is a limit of smooth thick links of the same type; the final theorems |

## Proved
| Paper | Lean | Content |
|---|---|---|
| Lemma 3.1 | `arc_monotone`, `two_le_chord` | an arc of curvature at most 1 and length below pi runs upwards along its chord; at length pi the chord is at least 2 |
| Lemmas 3.1 to 3.3 for links | `ThickLink`, `arc_up`, `near`, `width` | points at distance less than 2 are joined by an arc shorter than pi; such an arc stays within distance 1 of its vertical chord; every component has length at least 2 pi |
| Lemma 3.4 | `disc_inter_link`, `disc_inter_disc` | the discs used for straightening meet the link only in their own arcs, and each other at most in end points |
| Lemma 4.2, order of heights | `H_lt` | strands at pressed distance at least 1 keep their order |
| Choice of the short arcs (Section 3) | `exists_listing`, `exists_choice`, `ae_generic` | for almost every direction of a C^2 link there are finitely many short arcs, and a suitable family of them can be chosen |
| Lemma 3.5, distances | `free_free`, `free_chord`, `chord_chord` | the facts about the points that are not replaced and about the vertical chords |
| Section 5, turning | `turning`, `abs_arg_le`, `max_abs_integral_le` | change of direction of a plane curve |
| Section 6, mean over directions | `mean_viewCost`, `mean_cost` | the mean of the cost over all directions is at most c |
| Theorem 1.2 from Theorem 1.3 | `le_const_mul_length`, `alternating_le_length` | for C^2 thick links: the inequality for one direction (`ViewInequality`) gives the bound on the length |
| Theorem 1.3 from the topology | `viewInequality_of_twistBound`, `alternating_le_length_of_twistBound` | all the analysis of Theorem 1.3, from `TwistBound`, which `topological_step` proves |
| Lemma 4.2, parts of `TwistBound` | `window_legendrian`, `lift_legendrian`, `lift_order` | the lifted pieces satisfy the contact condition and keep the order at crossings |
| Lemma 4.3, signs | `sign_joint` | the signed number of half-twists is the absolute value |
| Lemma 4.4 | `mean_joint`, `le_sum_max` | the mean over c gives the sum of the maxima |
| Lemma 6.1 | `ropeConst_lt` | c < 1/2.7, by hand: c <= 1/pi + pi/64 + pi^3/16384 + 0.29 pi^5/131072 |
| end of Section 6 | `ropelength_ge`, `ropelength_alternating` | the last deduction, from the assumptions |

`ropeConst` is c after the substitution a = sin t.

`Main.lean` keeps an older form of the last deduction, with the assumptions `hmean` and `hMB`. It is superseded by `Final.lean`.
