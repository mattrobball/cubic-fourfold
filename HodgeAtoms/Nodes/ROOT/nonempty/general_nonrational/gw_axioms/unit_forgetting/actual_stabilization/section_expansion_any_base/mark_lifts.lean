module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_disjoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_lift

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The old markings lift to pairwise disjoint sections of the expanded family. -/
theorem expansionSheaf_liftMarkings {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    (I : P.total.IdealSheafData)
    [I.sheaf.IsFinitePresentation] :
    let J := ∏ j, (P.marking j).ker
    let p := projectiveBundle.projection P.total (expansionSheaf P.total I J)
    let q := cokernel.π (expansionSheafMap P.total I J) ≫
      eqToHom (expansionSheaf_def P.total I J).symm
    let u := projectiveBundle.universalQuotient P.total (expansionSheaf P.total I J)
    ∃ l : Fin n → (S ⟶ projectiveBundle P.total (expansionSheaf P.total I J)),
      (∀ i, l i ≫ p = P.marking i) ∧ (∀ i, l i ≫ p ≫ P.toBase = 𝟙 S) ∧
      (Pairwise fun i j ↦ Disjoint (Set.range (l i)) (Set.range (l j))) ∧
      (∀ i,
        (Scheme.Modules.pullback (l i)).map ((Scheme.Modules.pullback p).map
          (biprod.inl ≫ q) ≫ u) = 0) ∧
      ∀ t : S ⟶ projectiveBundle P.total (expansionSheaf P.total I J),
        (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map
          (biprod.inr ≫ q) ≫ u) = 0 → ∀ i, Disjoint (Set.range (l i)) (Set.range t) := by
  let J := ∏ j, (P.marking j).ker
  have hJ : J.IsEffectiveCartier := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  have le (i : Fin n) : J ≤ (P.marking i).ker := by
    dsimp only [J]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (P.marking j).ker) (Finset.mem_univ i)]
    exact Stacks.AlgebraicGeometry.Scheme.IdealSheafData.mul_le_left _ _
  choose l hl hz using fun i => expansionSheaf_liftMark (P.marking i) I J hJ (le i)
  refine ⟨l, hl, ?_, ?_, hz, ?_⟩
  · intro i
    rw [← Category.assoc, hl, P.marking_comp_toBase]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    let p := projectiveBundle.projection P.total (expansionSheaf P.total I J)
    have ha : p (l i s) ∈ Set.range (P.marking i) := ⟨s, by rw [← hl i]; rfl⟩
    have hb : p (l i s) ∈ Set.range (P.marking j) :=
      ⟨t, by rw [← hl j, Scheme.Hom.comp_apply, ht]⟩
    exact Set.disjoint_left.mp (P.pairwise_disjoint_range hij) ha hb
  · intro t ht i
    let E := expansionSheaf P.total I J
    have : E.IsQuasicoherent := by dsimp only [E, J]; infer_instance
    let q := cokernel.π (expansionSheafMap P.total I J) ≫
      eqToHom (expansionSheaf_def P.total I J).symm
    have : Epi q := epi_comp _ _
    exact disjoint_of_biprod_quotient (projectiveBundle.projection P.total E) q
      (projectiveBundle.twistingSheaf P.total E 1)
      (projectiveBundle.universalQuotient P.total E) (l i) t (hz i) ht

end HodgeAtoms.Stack
