module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.CategoryTheory.Bicategory.Basic

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refined_chart
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Restrict an embedding chart to a principal open of the ambient scheme through
the marked point, keeping both the Cartesian square and the ambient dimension. -/
theorem coneSpecialization_basicChart {K : Type} [Field K]
    {M S₀ : StackOver (Spec (.of K))} {π : StackOver.Hom M S₀}
    (W : RelativeConeEmbeddingChart π.left) [IsAffine W.P] [AlgebraicGeometry.IsIntegral W.P]
    (x : W.U) (s : W.P ⟶ Spec (.of K)) (hs : W.toTarget.vcomp S₀.toBase = schemeStackMap s)
    (n : ℕ) (hd : SmoothOfRelativeDimension n s)
    (f : Γ(W.P, ⊤)) (hx : W.i x ∈ W.P.basicOpen f) :
    let p : M.X.toSchPseudofunctor ⟶ S₀.X.toSchPseudofunctor := π.left
    ∃ (W' : RelativeConeEmbeddingChart p)
      (sq : EmbeddingChartMorphism (g := 𝟙 M.X.toSchPseudofunctor)
        (i := 𝟙 S₀.X.toSchPseudofunctor) ((λ_ p) ≪≫ (ρ_ p).symm) W W') (x' : W'.U),
      sq.h x' = x ∧ IsAffine W'.U ∧ IsAffine W'.P ∧ AlgebraicGeometry.IsIntegral W'.P ∧
      IsOpenImmersion sq.h ∧ IsOpenImmersion sq.r ∧ IsPullback W'.i sq.h sq.r W.i ∧
      Set.range sq.r = (W.P.basicOpen f : Set W.P) ∧
      Set.range sq.h = (W.U.basicOpen (W.i.appTop f) : Set W.U) ∧
      W'.toTarget.vcomp S₀.toBase = schemeStackMap (sq.r ≫ s) ∧
      SmoothOfRelativeDimension n (sq.r ≫ s) := by
  intro p
  let X := M.X
  let B := S₀.X
  let := W.isClosedImmersion
  let V := W.P.basicOpen f
  let P' : Scheme := V
  let V₀ : Scheme := W.i ⁻¹ᵁ V
  let r := V.ι
  let h := (W.i ⁻¹ᵁ V).ι
  let i' := W.i ∣_ V
  have hpb : IsPullback i' h r W.i := isPullback_morphismRestrict W.i V
  have hi'_closed : AlgebraicGeometry.IsClosedImmersion i' := inferInstance
  have hP : IsAffine P' := (isAffineOpen_top W.P).basicOpen f
  have hU : IsAffine V₀ := isAffine_of_isAffineHom i'
  have : Nonempty P' := ⟨⟨W.i x,hx⟩⟩
  have hI := isIntegral_of_isOpenImmersion r
  let pS : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
  let g0 : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 X.toSchPseudofunctor
  let i0 : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let e0 : g0 ≫ pS ≅ pS ≫ i0 := (λ_ pS) ≪≫ (ρ_ pS).symm
  let I : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap i'
  let R : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r
  let A : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap h
  let E : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap W.i
  let S : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let T : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let hcomp : I ≫ R ≅ A ≫ E :=
    eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq i' r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq h W.i)
  let over : E ≫ T ≅ S ≫ pS :=
    Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) T ≪≫
      W.overTarget
  let O1 : I ≫ (R ≫ T) ≅ (A ≫ S) ≫ pS :=
    (α_ I R T).symm ≪≫
      Bicategory.whiskerRightIso hcomp T ≪≫
      α_ A E T ≪≫
      Bicategory.whiskerLeftIso A over ≪≫
      (α_ A S pS).symm
  have hrsmooth : IsRepresentableWith (HoldsViaSome @Smooth) R := by
    have hret : IsRepresentableWith (HoldsViaSome @Etale) R :=
      schemeStackMap_representableEtale r
    obtain ⟨hF, hG, h⟩ := hret
    constructor
    · exact hF
    · constructor
      · exact hG
      · intro S0 s
        obtain ⟨RS0, hRS0⟩ := h S0 s
        obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists _).mp hRS0
        exact ⟨RS0, (holdsViaSome_iff_exists _).mpr ⟨πs, inferInstance⟩⟩
  let W1 : RelativeConeEmbeddingChart p :=
    { U := V₀
      toSource := A ≫ S
      etale := by
        dsimp only [A, S]
        exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap h) W.toSource
          (schemeStackMap_representableEtale h) W.etale
      P := P'
      toTarget := R ≫ T
      smooth := by
        have h := compositionRepresentableSmooth R T hrsmooth W.smooth
        exact h
      i := i'
      isClosedImmersion := hi'_closed
      overTarget := O1 }
  let c1 : (W1.toSource ≫ g0) ≅ (A ≫ S) := by
    dsimp only [W1, g0]
    exact ρ_ (A ≫ S)
  let c2 : (W1.toTarget ≫ i0) ≅ (R ≫ T) := by
    dsimp only [W1, i0]
    exact ρ_ (R ≫ T)
  have hStep :
      (Bicategory.whiskerRightIso
          (eqToIso (HodgeAtoms.schemeStackMap_def i')) (R ≫ T) ≪≫ O1 :
        I ≫ (R ≫ T) ≅ (A ≫ S) ≫ pS) = O1 := by
    have hself : HodgeAtoms.schemeStackMap_def i' =
        (rfl : HodgeAtoms.schemeStackMap i' = HodgeAtoms.schemeStackMap i') :=
      Subsingleton.elim _ _
    apply Iso.ext
    rw [hself]
    simp [Bicategory.whiskerRightIso, O1, Iso.trans_hom, CategoryTheory.eqToIso_refl,
      Bicategory.id_whiskerRight]
  have hA : chartPastingIsoA e0 W W1 =
      (Bicategory.whiskerRightIso O1 i0 ≪≫
        α_ (A ≫ S) pS i0 ≪≫
        Bicategory.whiskerLeftIso (A ≫ S) e0.symm ≪≫
        (α_ (A ≫ S) g0 pS).symm) := by
    rw [chartPastingIsoA_def]
    dsimp only [W1]
    exact congrArg (fun η => η ≪≫ α_ (A ≫ S) pS i0 ≪≫
        Bicategory.whiskerLeftIso (A ≫ S) e0.symm ≪≫
        (α_ (A ≫ S) g0 pS).symm)
      (congrArg (fun η => Bicategory.whiskerRightIso η i0) hStep)
  have hB : chartPastingIsoComm W W1 h r hpb.w c1 c2 =
      (α_ I (R ≫ T) i0 ≪≫
        Bicategory.whiskerLeftIso I c2 ≪≫
        O1 ≪≫
        Bicategory.whiskerRightIso c1.symm pS) := by
    rw [chartPastingIsoComm_def]
    simp only [W1, O1, hcomp, over, I, R, A, E, S, T, pS, p, Iso.trans_assoc]
  have hC := chartPastingIso_bicategory_coherence O1
  let sq : EmbeddingChartMorphism (p := p) (p' := p)
      (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 B.toSchPseudofunctor) e0 W W1 :=
    ⟨h, r, hpb.w, c1, c2, by rw [hA, hB]; exact hC⟩
  refine ⟨W1,sq,show V₀ from ⟨x,hx⟩,rfl,hU,hP,hI,
    inferInstanceAs (IsOpenImmersion h), inferInstanceAs (IsOpenImmersion r), hpb, V.range_ι, ?_, ?_, ?_⟩
  · rw [← W.i.preimage_basicOpen_top f]
    exact (W.i ⁻¹ᵁ V).range_ι
  · change ((schemeStackMap r).vcomp W.toTarget).vcomp S₀.toBase = schemeStackMap (r ≫ s)
    rw [schemeStackMap_comp_eq, ← hs]
    exact (vcomp_assoc_schemeStack (schemeStackMap r) W.toTarget S₀.toBase).symm
  · have h0 := (Etale.iff_smoothOfRelativeDimension_zero r).mp (by infer_instance)
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + n) (r ≫ s))

end HodgeAtoms.Stack
