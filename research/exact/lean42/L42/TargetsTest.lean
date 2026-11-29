/-
  L42.TargetsTest — the counts in `targets` are the counts of the knots.

  For every target K the representative polygon of K below (the minimal-diagram seed polygons of
  research/data/seeds.json for 3_1 ... 7_7 and 8_20, the 40-edge polygons research/exact/out/witness40.txt
  for 3_1#3_1 and 3_1#-3_1, and the 42-edge polygon research/exact/out/witness42_8_19.txt for 8_19) is
  projected along each of the six directions of the test; for every quandle of the target the number of
  colourings, computed by `countCert` (hence exact, by `countCert_sound`), is one of the listed counts.
  The build fails if one of these checks fails.  That the representative has the stated knot type is a
  separate fact (research/data/seeds.json records its source; the witnesses were identified in the 5_2
  project); it is what the hypothesis `TopHypQ` relies on, together with Joyce's theorem.
-/
import L42.Targets

namespace L42
open L42.Col

def letterWord (s : String) : List Nat := s.toList.map fun c => "ewnsud".toList.idxOf c

def reps : List (String × String) := [
  ("3_1", "nnwwwwsussdseennnunndnwwwwsssseeeueede"),
  ("4_1", "nnnneeeesussdssussdseeeennnnnnwwwwwwsussdseeeennwuwwdwww"),
  ("5_1", "nnnunndnwwwwsssssussdseennnneueedennwwwwwuwwdwsssseeeueede"),
  ("5_2", "eeeesssssswwwuwwdwwwnneueedeeennwuwwdwsssussdseennnunndnnn"),
  ("6_1", "sussdseennnnnunndnwwwwsssussdssswwwwnnnnnneeeueedeeeeesssswuwwdwwuwwdwnneeee"),
  ("6_2", "wwnnnunndnnnwwsussdseeeueedesswwwuwwdwwwnnnneeeueedesssussds"),
  ("6_3", "nunndneesssussdssseeeennnunndnnnnnwwwwwwwwsssseeeueedesssseueedennwwwuwwdwww"),
  ("3_1#3_1", "uessddnndwwwuwsseennnwdwsseuueeeeddwwunu"),
  ("3_1#-3_1", "nneesssuuwnndddeeeuuesswdwnnneesswuwwwwd"),
  ("8_19", "dddwwwuueeseenddnnwwussseeennwwdwwussuueen"),
  ("7_1", "wwwwwwwwsssssussdseennnneesussdseeeueedennnnnnwwwwwwwwwuwwdwsssseeeueedeeesussdseennnnnnnunndn"),
  ("7_2", "eeeeeeeesssssssussdswwnnnnnnwwwwsussdseeeueedeeennnnnnwuwwdwwwwwwwwwsssseueedeeesussdswwwwnnnnnnnunndn"),
  ("7_3", "eesssssussdseeeennnunndnwwwuwwdwwwsssseueedeeeeueedennwwwwnunndnnnwwwwwwwwsssssssssseeeennnnnunndn"),
  ("7_4", "nnnunndnwwsssussdssswwnunndnnneueedeeesswuwwdwwuwwdwsseeeueede"),
  ("7_5", "sssswwnunndnnnwwsussdssswwnunndnnnnneeeeeeeesssssswuwwdwwuwwdwwwnneueedeeueede"),
  ("7_6", "wwsssussdswwwwnneueedeeueedeeesssswwwwwwwwnunndnnneueedeeesussdswwnnnunndn"),
  ("7_7", "sssssssseeeeeeeenunndnnnwuwwdwwwnunndneesssussdseeeueedesswwwwnunndnnnwuwwdwww"),
  ("8_20", "nnwwwuwwdwwuwwdwsssssseeeeeenunndnnnnnwwsussssdseeeennnunndnnnwwwwwwsssssseeeueeeede")]

/-- every regular diagram of the representative, along the test directions, has an allowed count for
    every quandle of the target, and at least one direction is regular -/
def repOk (t : Target) : Bool :=
  match reps.find? (·.1 == t.name) with
  | none => false
  | some (_, s) =>
    let w := letterWord s
    (colDirs.any fun D => (diagram D w).isSome) &&
    t.qs.all fun qa => colDirs.all fun D =>
      match diagram D w with
      | none => true
      | some cs => match countCert qa.1 cs with
        | none => false
        | some v => qa.2.contains v

#guard targets.all repOk

-- the square part of `CompCert2`: every 4-letter polygon passes the separation test of every target
#guard targets.all squareCheck

end L42
