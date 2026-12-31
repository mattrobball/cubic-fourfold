module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_operator
import HodgeAtoms.Nodes.«def».scheme_grr.line_vanishing
import HodgeAtoms.Nodes.«def».scheme_grr.rank_two
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The two branch classes at the nodes commute. -/
@[blueprint "scheme_grr.nodal_branch_commute"]
theorem nodal_branch_commute {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X)
    [LocallyOfFiniteType g] [IsClosedImmersion D.inc]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] :
    Commute
      (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁))
      (lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)) := by
  have ra := @isFiniteLocallyFreeOfRank_pullback_obj _ _ (pullback.fst D.inc g) D.branchSeq.X₁ 1 D.left_rank
  have rb := @isFiniteLocallyFreeOfRank_pullback_obj _ _ (pullback.fst D.inc g) D.branchSeq.X₃ 1 D.right_rank
  have h := commute_rationalChowCap_chernCharacterOfFiniteLocallyFree C
    (pullback.fst D.inc g ≫ D.inc ≫ sX)
    ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)
    ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃) 1 1
  rwa [← lineCap_eq_chernCharacter, ← lineCap_eq_chernCharacter] at h

/-- Pushing forward from the nodes and applying the Gysin map is the product of the two branch
classes. -/
@[blueprint "scheme_grr.nodal_self_intersection"]
theorem nodal_selfIntersection {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X)
    [LocallyOfFiniteType g] [IsClosedImmersion D.inc]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)]
    [IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)] :
    regularGysinAlong C sX D.inc D.regular g ∘ₗ
        rationalProperChowPushforward C (pullback.fst D.inc g ≫ D.inc ≫ sX) (g ≫ sX)
          (f := pullback.snd D.inc g)
          (by rw [← Category.assoc, ← pullback.condition, Category.assoc]) =
      lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁) *
        lineCap C (pullback.fst D.inc g ≫ D.inc ≫ sX)
          ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃) := by
  have flf : ∀ {T : Scheme.{u}} {E : T.Modules} (n : ℕ),
      IsFiniteLocallyFreeOfRank.{u, u, u} E n → IsFiniteLocallyFree.{u, u, u} E := fun n h =>
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ n
  have b1 := flf 1 D.left_rank
  have b3 := flf 1 D.right_rank
  have b2 : IsFiniteLocallyFree.{u, u, u} D.branchSeq.X₂ :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFree_of_shortExact D.branchSeq D.branch_exact b1 b3
  let f := pullback.fst D.inc g
  have b2' : IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback f).obj D.branchSeq.X₂) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme f _ b2
  let S' : ShortComplex (pullback D.inc g).Modules := D.branchSeq.map (Scheme.Modules.pullback f)
  have hS' : S'.ShortExact :=
    Stacks.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree f
      D.branchSeq D.branch_exact
  have t1 : IsFiniteLocallyFree.{u, u, u} S'.X₁ := ‹IsFiniteLocallyFree.{u, u, u}
    ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₁)›
  have t2 : IsFiniteLocallyFree.{u, u, u} S'.X₂ := b2'
  have t3 : IsFiniteLocallyFree.{u, u, u} S'.X₃ := ‹IsFiniteLocallyFree.{u, u, u}
    ((Scheme.Modules.pullback (pullback.fst D.inc g)).obj D.branchSeq.X₃)›
  have ra : IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₁ 1 :=
    @isFiniteLocallyFreeOfRank_pullback_obj _ _ f D.branchSeq.X₁ 1 D.left_rank
  have rb : IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₃ 1 :=
    @isFiniteLocallyFreeOfRank_pullback_obj _ _ f D.branchSeq.X₃ 1 D.right_rank
  exact (selfIntersection C sX D.inc two_ne_zero D.regular g D.branchSeq.X₂ D.branchIso).trans
    (totalCap_two_extension C (f ≫ D.inc ≫ sX) S' hS')

/-- The dualizing bundle is trivial over the nodes, along a test map. -/
@[blueprint "scheme_grr.nodal_dualizing_unit"]
theorem nodal_dualizing_unit {r m : ℕ} (D : NodalResolution X r m) (g : Y ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (pullback.snd D.inc g)).obj
      ((Scheme.Modules.pullback g).obj D.dualizing) ≅
      (SheafOfModules.unit (pullback D.inc g).ringCatSheaf : (pullback D.inc g).Modules)) :=
  ⟨(Scheme.Modules.pullbackComp (pullback.snd D.inc g) g).app D.dualizing ≪≫
      (Scheme.Modules.pullbackCongr pullback.condition.symm).app D.dualizing ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst D.inc g) D.inc).app D.dualizing).symm ≪≫
      (Scheme.Modules.pullback (pullback.fst D.inc g)).mapIso D.dualizingUnit ≪≫
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (pullback.fst D.inc g)⟩

end HodgeAtoms.SchemeGRR
