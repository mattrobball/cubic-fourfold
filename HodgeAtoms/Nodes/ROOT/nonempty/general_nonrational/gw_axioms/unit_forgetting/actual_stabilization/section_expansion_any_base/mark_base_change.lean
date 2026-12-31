module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_geometric_fibre
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.PicardDescent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- A marked geometric fibre of any base change of the expansion projection. -/
theorem expansionSheaf_collisionBaseChange {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S)
    [δ.ker.sheaf.IsFinitePresentation] {K : Type u} [Field K] [IsAlgClosed K]
    (z : Spec (.of K) ⟶ S) (i : Fin n)
    (h : δ (z (IsLocalRing.closedPoint K)) = P.marking i (z (IsLocalRing.closedPoint K)))
    {X Y : Scheme.{u}} (r : X ⟶ Y) (u : Y ⟶ P.total)
    (d : Spec (.of K) ⟶ Y) (hd : d ≫ u = z ≫ δ)
    (v : X ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))
    (sq : IsPullback v r (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) u) :
    ∃ l : projectiveLine K ⟶ X, IsPullback l (projectiveLine K ↘ Spec (.of K)) r d := by
  have hr : Set.range (z ≫ δ) ⊆ Set.range (P.marking i) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨z (IsLocalRing.closedPoint K), ?_⟩
    rw [Scheme.Hom.comp_apply, Subsingleton.elim x (IsLocalRing.closedPoint K), h]
  obtain ⟨w, hw⟩ := Stacks.Curves.exists_comp_eq_of_range_subset_of_isClosedImmersion
    (P.marking i) (z ≫ δ) hr
  have hwz : w = z := by
    have e := congrArg (fun f => f ≫ P.toBase) hw
    rwa [Category.assoc, Category.assoc, P.marking_comp_toBase, hδ,
      Category.comp_id, Category.comp_id] at e
  obtain ⟨l, hl⟩ := expansionSheaf_collisionFibre P hδ z i (by rw [← hw, hwz])
  rw [← hd] at hl
  exact ⟨_, hl.of_right' sq⟩

end HodgeAtoms.Stack
