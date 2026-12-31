module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_cartier
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_opens

public section
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles
namespace HodgeAtoms.Stack
universe u

/-- On the complement of the collision the contraction is an open immersion
on a neighbourhood of the surviving section. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_away"]
theorem forgettingCartier_away {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (ρ : F.curve.total ⟶ G.curve.total) (hr : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 ρ hr)
    (hm : ρ ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ ρ = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hzero : F.curve.marking 0 ≫ ρ = δ)
    (i : Fin n) (s : S) (hne : δ s ≠ G.curve.marking i s) :
    ∃ (U : S.Opens) (W : Scheme.{u}) (e : W ⟶ F.curve.total) (l : U.toScheme ⟶ W),
      s ∈ U ∧ IsOpenImmersion e ∧ IsOpenImmersion (e ≫ ρ) ∧
      l ≫ e = U.ι ≫ F.curve.marking i.succ ∧
      ∀ {T : Scheme.{u}} [Nonempty T] (z : T ⟶ U.toScheme),
        z ≫ U.ι ≫ δ ≠ z ≫ U.ι ≫ G.curve.marking i := by
  let P := G.curve
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have hδfp := sectionIdeal_isFinitePresentation
    (show AtWorstNodalOfRelativeDimensionOne P.toBase from
      PrestableFamily.atWorstNodalOfRelativeDimensionOne) hδ
  let J := ∏ j, (P.marking j).ker
  have hJfp : J.sheaf.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (R := P.total.ringCatSheaf) (M := J.sheaf)
      (hM := (markingIdeal_isEffectiveCartier P).isInvertible_sheaf)
  obtain ⟨e, he, _⟩ := forgettingCartier_expansion_projection F G hF hG sF sG ρ hr hfib hm hs δ hδ hzero
  let p := projectiveBundle.projection P.total (expansionSheaf P.total δ.ker J)
  obtain ⟨V, _, hV, _, hmem, _⟩ := expansionProjection_isIso_opens P hδ
  let U := P.marking i ⁻¹ᵁ V
  have hsU : s ∈ U := by
    apply (hmem _).mpr
    rintro ⟨x,hx⟩
    have heq : x = s := by
      have h : (δ ≫ G.curve.toBase) x = (G.curve.marking i ≫ G.curve.toBase) s :=
        congrArg P.toBase hx
      rw [hδ, G.curve.marking_comp_toBase] at h
      exact h
    exact hne (heq ▸ hx)
  let w := pullback.fst p V.ι ≫ e.inv
  let b := U.ι ≫ F.curve.marking i.succ ≫ e.hom
  have hb : b ≫ p = (P.marking i ∣_ V) ≫ V.ι := by
    rw [morphismRestrict_ι]
    dsimp only [b, p, J, P]
    rw [Category.assoc, Category.assoc, he, hs]
  let l := pullback.lift b (P.marking i ∣_ V) hb
  have hw : IsOpenImmersion (w ≫ ρ) := by
    dsimp only [w]
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, pullback.condition]
    infer_instance
  refine ⟨U, _, w, l, hsU, by unfold w; infer_instance, hw, ?_, ?_⟩
  · dsimp only [w,l]
    rw [pullback.lift_fst_assoc]
    dsimp only [b]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro T hT z hz
    obtain ⟨x⟩ := hT
    have hm : P.marking i (U.ι (z x)) ∈ V := (z x).property
    exact (hmem _).mp hm ⟨U.ι (z x), congrArg (fun f : T ⟶ P.total => f x) hz⟩

end HodgeAtoms.Stack
