module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_mark_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_away
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_expansion_model
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack
universe u

/-- An old marking with Cartier collision has at most one lift to the
expansion. The base need not be reduced. -/
theorem forgettingCartier_expansion_lift_unique {C S : Scheme.{u}} (I J : C.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] (hJ : J.IsEffectiveCartier)
    [IsSeparated (projectiveBundle.projection C (expansionSheaf C I J))]
    (z : S ⟶ C) (hz : (I.comap z).IsEffectiveCartier)
    (f g : S ⟶ projectiveBundle C (expansionSheaf C I J))
    (hf : f ≫ projectiveBundle.projection C (expansionSheaf C I J) = z)
    (hg : g ≫ projectiveBundle.projection C (expansionSheaf C I J) = z) :
    f = g := by
  let p := projectiveBundle.projection C (expansionSheaf C I J)
  let U : C.Opens := I.support.compl
  let V : S.Opens := z ⁻¹ᵁ U
  have hd : IsSchemeTheoreticallyDominant V.ι := by
    have h := hz.isSchemeTheoreticallyDominant_support_compl_ι
    rw [Scheme.IdealSheafData.support_comap] at h
    exact h
  have hU : I.comap U.ι = ⊤ :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_eq_top_of_le_support_compl I le_rfl
  have hi : IsIso (pullback.snd p U.ι) := expansionProjection_isIso_off_section I J hJ U.ι hU
  apply TauCeti.ext_of_isSchemeTheoreticallyDominant V.ι p (hf.trans hg.symm)
  have wf : (V.ι ≫ f) ≫ p = (z ∣_ U) ≫ U.ι := by
    rw [Category.assoc, show f ≫ p = z from hf, morphismRestrict_ι]
  have wg : (V.ι ≫ g) ≫ p = (z ∣_ U) ≫ U.ι := by
    rw [Category.assoc, show g ≫ p = z from hg, morphismRestrict_ι]
  have he : pullback.lift _ _ wf = pullback.lift _ _ wg := by
    rw [← cancel_mono (pullback.snd p U.ι), pullback.lift_snd, pullback.lift_snd]
  exact (pullback.lift_fst _ _ wf).symm.trans
    ((congrArg (fun k => k ≫ pullback.fst p U.ι) he).trans (pullback.lift_fst _ _ wg))

/-- On the smooth polynomial chart of the expansion the old marking is
the zero section and the projection multiplies its coordinate by a. -/
theorem forgettingCartier_shifted_chart (A : Type u) [CommRing A] (a : A)
    (I J : (Spec (CommRingCat.of (Polynomial A))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X - Polynomial.C a})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X})
    (hcart : J.IsEffectiveCartier)
    [IsSeparated (projectiveBundle.projection _ (expansionSheaf _ I J))] :
    let X := Spec (CommRingCat.of (Polynomial A))
    let Y := projectiveBundle X (expansionSheaf X I J)
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    let z := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))
    ∃ (j : X ⟶ Y) (h : Polynomial A →ₐ[A] Polynomial A),
      IsOpenImmersion j ∧ j ≫ p = Spec.map (CommRingCat.ofHom h.toRingHom) ∧
      h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X ∧
      ∀ {S : Scheme.{u}} (v : S ⟶ Spec (.of A)), (I.comap (v ≫ z)).IsEffectiveCartier →
        ∀ b : S ⟶ Y, b ≫ p = v ≫ z → v ≫ z ≫ j = b := by
  intro X Y p z
  obtain ⟨_, j, _, h, _, hj, _, hp, _, hx, _⟩ := expansionSheaf_markCharts A a I J hI hJ
  refine ⟨j, h, hj, hp, hx, ?_⟩
  intro S v hv b hb
  have he : h = Polynomial.aeval (Polynomial.C a * Polynomial.X) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    exact hx
  have hr : (Polynomial.evalRingHom (0 : A)).comp h.toRingHom =
      Polynomial.evalRingHom (0 : A) := by
    rw [he]
    exact congrArg AlgHom.toRingHom (markExpansionModel_oldMarkLift a)
  have hz : z ≫ j ≫ p = z := by
    rw [show j ≫ p = _ from hp]
    dsimp only [z]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
  refine forgettingCartier_expansion_lift_unique I J hcart (v ≫ z) hv _ b ?_ hb
  change (v ≫ z ≫ j) ≫ p = v ≫ z
  rw [Category.assoc, Category.assoc, hz]

end HodgeAtoms.Stack
