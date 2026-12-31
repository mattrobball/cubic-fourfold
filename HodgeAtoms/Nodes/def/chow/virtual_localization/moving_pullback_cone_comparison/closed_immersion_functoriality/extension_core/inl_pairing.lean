module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_dual_section_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_ends
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.evaluation_map
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_inlPairing (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    {K' : DerivedCategory Mod(X'.toSchPseudofunctor)} (P' : GlobalTwoTermPresentation X' hX' K')
    (B : StackFiniteLocallyFreeModule X) (A : StackFiniteLocallyFreeModule X')
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (dual' : (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale A) ≅ P'.neg.dual)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'} [IsAffine W'.U]
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
  let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
  let _m := Sheaf.modulePullbackMonoidal (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
  let Q := stackFiniteLocallyFree_pullback g B
  let D := SheafOfModules.restrictScalars.{1} (structureSheafComparison X').hom
  let R := structureSheafCommRing X'.toSchPseudofunctor
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  ∀ (f : F.obj P.neg ⟶ P'.neg)
    (eQ : D.obj (stackFiniteLocallyFree_toEtale Q) ≅ (F.obj P.neg).dual)
    (_ : stackFiniteLocallyFree_etalePullbackComparison g hX hX' B ≫ eQ.hom =
      F.map dual.hom ≫ monoidalInternalDualComparison F P.neg)
    (pr : A.carrier ⟶ Q.carrier)
    (_ : D.map (stackFiniteLocallyFree_toEtaleMap pr) ≫ eQ.hom =
      dual'.hom ≫ (MonoidalClosed.pre f).app (SheafOfModules.unit (ringCatSheaf R)))
    {U : StackFiniteLocallyFreeModule X'} (j : U.carrier ⟶ A.carrier) (_ : j ≫ pr = 0)
    {n l : ℕ} (b₀ : Module.Basis (Fin n) Γ(W.U, ⊤) (B.carrier.val.obj (op W.point)))
    (a : Module.Basis (Fin n ⊕ Fin l) Γ(W'.U, ⊤) (A.carrier.val.obj (op W'.point)))
    (c : Fin l → U.carrier.val.obj (op W'.point))
    (_ : ∀ r, (pr.val ≫ eqToHom (stackFiniteLocallyFree_pullback_carrier_val g B)).app
      (op W'.point) (a (.inl r)) = B.carrier.val.map sq.pointMap.op (b₀ r))
    (_ : ∀ r, a (.inr r) = j.val.app (op W'.point) (c r))
    (y : Fin n → P.neg.val.obj (op Z₁))
    (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z₁))
    (_ : ∀ r, (ub r).1 (Functor.elementsMk Z₁.V.obj (op W.U) (𝟙 W.U)) = b₀ r)
    (_ : ∀ r h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z₁
      (y h) (dual.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection B (op Z₁) (ub r))) =
        if r = h then 1 else 0)
    (y' : Fin n ⊕ Fin l → P'.neg.val.obj (op Z₂))
    (ub' : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor A.carrier Z₂))
    (_ : ∀ r, (ub' r).1 (Functor.elementsMk Z₂.V.obj (op W'.U) (𝟙 W'.U)) = a r)
    (_ : ∀ r h, evaluateSheafDualSection R P'.neg Z₂
      (y' h) (dual'.hom.val.app (op Z₂) (stackFiniteLocallyFree_toEtaleSection A (op Z₂) (ub' r))) =
        if r = h then 1 else 0),
    ∀ r, y' (.inl r) = f.val.app (op Z₂) (etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u (y r)) := by
  intro F m Q D R Z₁ Z₂ u f eQ hq pr hp U j hj n l b₀ a c ha hc y ub hub hy y' ub' hub' hy' r
  let t := etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u (y r)
  let δ := dualTermIso hX hX' g B P.neg P.neg_locallyFree dual
  have hd : δ.hom = eQ.hom := by
    have := stackFiniteLocallyFree_etalePullbackComparison_iso g hX hX' B
    unfold δ
    rw [dualTermIso_hom]
    exact (IsIso.inv_comp_eq _).mpr hq.symm
  obtain ⟨k, hk, hs⟩ := regularSpecialization_chartSectionEval hX' W'
  obtain ⟨ea, _, hea⟩ := hs A
  obtain ⟨eq, _, heq⟩ := hs Q
  obtain ⟨L, _, hL⟩ := coneSpecialization_chartPairing hX' P' A dual' W'
  let x := fun i => stackFiniteLocallyFree_toEtaleSection A (op Z₂) (ub' i)
  let v := fun i => (D.map (stackFiniteLocallyFree_toEtaleMap pr)).val.app (op Z₂) (x i)
  have hv (i) : eq (v i) = pr.val.app (op W'.point) (a i) := by
    refine (regularSpecialization_chartEvalMap W' pr eq ea heq hea (x i)).trans ?_
    rw [show ea (x i) = a i from (hea (ub' i)).trans (hub' i)]
  have val (z : P'.neg.val.obj (op Z₂)) (i) :
      L z (a i) = k (evaluateSheafDualSection R P'.neg Z₂ z (dual'.hom.val.app (op Z₂) (x i))) := by
    rw [← hub']
    apply hL
    rw [chartRingSection_eq]
    exact hk _
  apply L.injective
  apply a.ext
  intro i
  rw [val, val]
  apply congrArg k
  have comm := congrArg (fun m => m.val.app (op Z₂) (x i)) hp
  refine Eq.trans ?_ (Eq.trans (congrArg (evaluateSheafDualSection R (F.obj P.neg) Z₂ t) comm)
    (evaluateSheafDualSection_pre f t (dual'.hom.val.app (op Z₂) (x i))))
  change evaluateSheafDualSection R P'.neg Z₂ (y' (.inl r)) (dual'.hom.val.app (op Z₂)
    (stackFiniteLocallyFree_toEtaleSection A (op Z₂) (ub' i))) =
    evaluateSheafDualSection R (F.obj P.neg) Z₂ t (eQ.hom.val.app (op Z₂) (v i))
  rw [hy']
  cases i with
  | inl i =>
    obtain ⟨s, hval, he⟩ := EmbeddingChartMorphism.chartDualSection_pullback hX hX' P B dual sq (ub i)
    have hv' : v (.inl i) = stackFiniteLocallyFree_toEtaleSection Q (op Z₂) s := by
      apply eq.injective
      rw [hv, heq, hval, hub]
      exact ha i
    rw [hv', ← hd]
    refine Eq.trans ?_ (he (y r)).symm
    rw [hy]
    by_cases h : i = r <;> simp [h]
  | inr i =>
    have hv' : v (.inr i) = 0 := by
      apply eq.injective
      rw [hv, map_zero, hc]
      exact congrArg (fun m => m.val.app (op W'.point) (c i)) hj
    rw [hv', map_zero, ite_eq_right (by simp)]
    have he := evaluateSheafDualSection_add (R := R) (M := F.obj P.neg) (W := Z₂) t 0 0
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero _).trans he))

end HodgeAtoms.Stack
