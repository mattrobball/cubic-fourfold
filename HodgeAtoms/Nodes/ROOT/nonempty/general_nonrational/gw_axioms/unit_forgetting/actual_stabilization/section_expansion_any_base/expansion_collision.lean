module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_mark_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_isolate
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- Near a collision only the marking met by the new section contributes to the
product ideal. The expansion is étale locally nodal there. -/
theorem expansionSheaf_collisionChart {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S)
    [δ.ker.sheaf.IsFinitePresentation] (s : S) (i : Fin n) (h : δ s = P.marking i s) :
    let J := ∏ j, (P.marking j).ker
    let p := projectiveBundle.projection P.total (expansionSheaf P.total δ.ker J)
    ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker J)),
      Etale e ∧ (∀ x, p x = δ s → x ∈ Set.range e) ∧
      AtWorstNodalOfRelativeDimensionOne (e ≫ p ≫ P.toBase) := by
  let J := ∏ j, (P.marking j).ker
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have hi : δ s ∈ Set.range (P.marking i) := ⟨s, h.symm⟩
  obtain ⟨V, hs, he⟩ := exists_open_prod_marking_eq P i hi
  exact expansionSheaf_markedEtaleChart hδ (P.marking_comp_toBase i) J s h
    (P.range_marking_subset_smoothLocus i hi) V hs he

end HodgeAtoms.Stack
