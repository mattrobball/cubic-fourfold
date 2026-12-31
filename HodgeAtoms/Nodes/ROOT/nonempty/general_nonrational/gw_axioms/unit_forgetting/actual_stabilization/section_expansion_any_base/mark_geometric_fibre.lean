module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_bundle_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_cartier_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_eval_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_mark_polynomial
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic fibre of the expansion over a geometric point of the
new section meeting an old marking is a projective line. -/
theorem expansionSheaf_collisionFibre {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S)
    [δ.ker.sheaf.IsFinitePresentation] {K : Type u} [Field K] [IsAlgClosed K]
    (z : Spec (.of K) ⟶ S) (i : Fin n) (h : z ≫ δ = z ≫ P.marking i) :
    let J := ∏ j, (P.marking j).ker
    ∃ l : projectiveLine K ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker J),
      IsPullback l (projectiveLine K ↘ Spec (.of K))
        (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker J)) (z ≫ δ) := by
  let J := ∏ j, (P.marking j).ker
  have hJ : J.IsEffectiveCartier := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have meet : δ (z default) = P.marking i (z default) := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  obtain ⟨A, c, b, hb, a, _, U, t, g, l, m, ht, hg, _, hr, _, _, pl, _, ql, _⟩ :=
    exists_etale_markedPolynomialChart_section hδ (P.marking_comp_toBase i)
      inferInstance inferInstance (z default) meet
      (P.range_marking_subset_smoothLocus i ⟨_, meet.symm⟩)
  obtain ⟨u, hu⟩ := hr
  obtain ⟨w, hw⟩ := Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed t (z ≫ δ) u hu
  let σ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))
  have : IsClosedImmersion σ := (evalSection_cartier a).1
  have hI : (δ.ker.comap t).IsEffectiveCartier := by
    rw [← δ.ker_eq_comap_of_isPullback_of_flat pl.flip,
      σ.ker_eq_comap_of_isPullback_of_flat ql.flip]
    exact (evalSection_cartier a).2.comap g
  have le (M : P.total.IdealSheafData) (hm : M ≤ (z ≫ δ).ker) :
      M.comap t ≤ w.ker := by
    rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, ← Scheme.IdealSheafData.comap_comp, hw]
    exact (M.le_ker_iff_comap_eq_bot _).mp hm
  have hj : J ≤ (z ≫ δ).ker := by
    rw [h]
    apply le_trans _ (Scheme.Hom.le_ker_comp z (P.marking i))
    dsimp only [J]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (P.marking j).ker) (Finset.mem_univ i)]
    exact Stacks.AlgebraicGeometry.Scheme.IdealSheafData.mul_le_left _ _
  have fp {X : Scheme.{u}} {M : X.IdealSheafData} (hm : M.IsEffectiveCartier) :
      M.sheaf.IsFinitePresentation := by
    exact TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (R := X.ringCatSheaf) (M := M.sheaf) (hM := hm.isInvertible_sheaf)
  have := fp hI
  have := fp hJ
  have := fp (hJ.comap t)
  obtain ⟨k, hk⟩ := expansionSheaf_projectiveBundle_isPullback t δ.ker J
    (δ.ker.comap t) (J.comap t) rfl rfl
  obtain ⟨j, hj'⟩ := expansionSheaf_cartierFibre w _ _ hI (hJ.comap t)
    (le _ (Scheme.Hom.le_ker_comp z δ)) (le _ hj)
  have sq := hj'.paste_horiz hk
  rw [hw] at sq
  exact ⟨_, sq⟩

end HodgeAtoms.Stack
