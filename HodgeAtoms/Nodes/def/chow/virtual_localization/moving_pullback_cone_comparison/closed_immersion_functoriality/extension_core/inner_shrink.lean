module
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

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


/-- Restrict the ambient scheme of a chart along an open immersion
through which its entire closed subscheme factors. -/
theorem coneSpecialization_innerShrink {X B : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (W : RelativeConeEmbeddingChart p)
    {P' : Scheme.{0}} (r : P' ⟶ W.P) [IsOpenImmersion r]
    (i' : W.U ⟶ P') (hi' : AlgebraicGeometry.IsClosedImmersion i')
    (comm : i' ≫ r = W.i) :
    ∃ (t : (schemeStack P').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
      (o : Stack.ofPresheafHom (yoneda.map i') ≫ t ≅ W.toSource ≫ p),
      let V : RelativeConeEmbeddingChart p := ⟨W.U,W.toSource,W.etale,P',t,ht,i',hi',o⟩
      ∃ sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor)
        (i := 𝟙 B.toSchPseudofunctor) ((λ_ p) ≪≫ (ρ_ p).symm) W V,
        sq.h = 𝟙 W.U ∧ sq.r = r ∧ t = schemeStackMap r ≫ W.toTarget := by
  let h := 𝟙 W.U
  have hw : i' ≫ r = h ≫ W.i := comm.trans (Category.id_comp _).symm
  let pS : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
  let g0 : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 X.toSchPseudofunctor
  let i0 : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let e0 : g0 ≫ pS ≅ pS ≫ i0 := (λ_ pS) ≪≫ (ρ_ pS).symm
  let I : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap i'
  let R : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r
  let A : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap h
  let E : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap W.i
  let S : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let T : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let hcomp : I ≫ R ≅ A ≫ E :=
    eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq i' r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hw) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq h W.i)
  let over : E ≫ T ≅ S ≫ pS :=
    Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) T ≪≫
      W.overTarget
  let O0 : I ≫ (R ≫ T) ≅ (A ≫ S) ≫ pS :=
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

  let u : A ≫ S ≅ S :=
    Bicategory.whiskerRightIso (eqToIso (schemeStackMap_id_eq (X := W.U))) S ≪≫ λ_ S
  let O1 : I ≫ (R ≫ T) ≅ S ≫ pS := O0 ≪≫ Bicategory.whiskerRightIso u pS
  have ht := compositionRepresentableSmooth R T hrsmooth W.smooth
  let W1 : RelativeConeEmbeddingChart p := ⟨W.U,S,W.etale,P',R ≫ T,ht,i',hi',O1⟩
  let c1 : W1.toSource ≫ g0 ≅ A ≫ S := ρ_ S ≪≫ u.symm
  let c2 : W1.toTarget ≫ i0 ≅ R ≫ T := ρ_ (R ≫ T)
  have hStep :
      (Bicategory.whiskerRightIso
          (eqToIso (HodgeAtoms.schemeStackMap_def i')) (R ≫ T) ≪≫ O1 :
        I ≫ (R ≫ T) ≅ S ≫ pS) = O1 := by
    have hself : HodgeAtoms.schemeStackMap_def i' =
        (rfl : HodgeAtoms.schemeStackMap i' = HodgeAtoms.schemeStackMap i') :=
      Subsingleton.elim _ _
    apply Iso.ext
    rw [hself]
    simp [Bicategory.whiskerRightIso, O1, Iso.trans_hom, CategoryTheory.eqToIso_refl,
      Bicategory.id_whiskerRight]
  have hA : chartPastingIsoA e0 W W1 =
      (Bicategory.whiskerRightIso O1 i0 ≪≫
        α_ S pS i0 ≪≫
        Bicategory.whiskerLeftIso S e0.symm ≪≫
        (α_ S g0 pS).symm) := by
    rw [chartPastingIsoA_def]
    dsimp only [W1]
    exact congrArg (fun η => η ≪≫ α_ S pS i0 ≪≫
        Bicategory.whiskerLeftIso S e0.symm ≪≫
        (α_ S g0 pS).symm)
      (congrArg (fun η => Bicategory.whiskerRightIso η i0) hStep)
  have hB : chartPastingIsoComm W W1 h r hw c1 c2 =
      (α_ I (R ≫ T) i0 ≪≫
        Bicategory.whiskerLeftIso I c2 ≪≫
        O1 ≪≫
        Bicategory.whiskerRightIso (ρ_ S).symm pS) := by
    rw [chartPastingIsoComm_def]
    apply Iso.ext
    simp only [W1, O1, O0, hcomp, over, c1, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
    rfl
  have hC := chartPastingIso_bicategory_coherence O1
  let sq : EmbeddingChartMorphism (p := p) (p' := p)
      (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 B.toSchPseudofunctor) e0 W W1 :=
    ⟨h, r, hw, c1, c2, by rw [hA, hB]; exact hC⟩
  exact ⟨R ≫ T,ht,O1,sq,rfl,rfl,rfl⟩

end HodgeAtoms.Stack
