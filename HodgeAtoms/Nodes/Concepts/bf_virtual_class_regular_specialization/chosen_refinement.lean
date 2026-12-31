module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_extension_closed
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.CategoryTheory.Bicategory.Basic

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refined_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_extension
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Retain a local condition on the ambient map while extending an étale neighbourhood. -/
theorem regularSpecialization_chosenRefinement {X B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom
X B)
    (W : RelativeConeEmbeddingChart p) {V : Scheme.{u}} (h : V ⟶ W.U) [Etale h] (v : V)
    (Z : ∀ P : Scheme.{u}, (P ⟶ W.P) → Prop)
    (localize : ∀ (P : Scheme.{u}) (r : P ⟶ W.P) [Etale r] (z : P),
      r z = W.i (h v) → ∃ (H : Scheme.{u}) (a : H ⟶ P),
        IsAffine H ∧ Etale a ∧ z ∈ Set.range a ∧ Z H (a ≫ r)) :
    let p₀ : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
    ∃ (W₁ : RelativeConeEmbeddingChart p) (a : W₁.U ⟶ V) (_ : Etale a) (_ : v ∈
Set.range a)
      (sq : RelativeChartSquare (p := p) (p' := p) (g := (𝟙 X.toSchPseudofunctor)) (i := (𝟙
B.toSchPseudofunctor))
        ((λ_ p₀) ≪≫ (ρ_ p₀).symm) W W₁),
      sq.h = a ≫ h ∧ IsAffine W₁.U ∧ IsAffine W₁.P ∧ Z W₁.P sq.r := by
  dsimp only
  have : IsClosedImmersion W.i := W.isClosedImmersion
  obtain ⟨U, P, b, j, t, hb, ⟨z,hz⟩, hj, ht, pb, _, _⟩ :=
    regularSpecialization_affineEtaleExtension W.i h v
  obtain ⟨P', l, hP, hl, ⟨w, hw⟩, hZ⟩ := localize P t (j z) (by
    change (j ≫ t) z = _
    rw [pb.w]
    change W.i (h (b z)) = _
    rw [hz])
  let V₀ := Limits.pullback l j
  let a : V₀ ⟶ V := Limits.pullback.snd l j ≫ b
  let i' : V₀ ⟶ P' := Limits.pullback.fst l j
  let r := l ≫ t
  have hpb : IsPullback i' (a ≫ h) r W.i := by
    unfold a
    rw [Category.assoc]
    exact (IsPullback.of_hasPullback l j).paste_vert pb
  have hi'_closed : IsClosedImmersion i' := inferInstance
  have : IsAffine P' := hP
  have hU : IsAffine V₀ := isAffine_of_isAffineHom i'
  obtain ⟨d, -, hd⟩ := Scheme.Pullback.exists_preimage_pullback w z hw
  have hv : v ∈ Set.range a := ⟨d, (congrArg b hd).trans hz⟩
  have : Etale a := inferInstance
  have : Etale r := inferInstance
  let pS : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
  let g0 : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 X.toSchPseudofunctor
  let i0 : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let e0 : g0 ≫ pS ≅ pS ≫ i0 := (λ_ pS) ≪≫ (ρ_ pS).symm
  let I : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap i'
  let R : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r
  let A : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (a ≫ h)
  let E : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap W.i
  let S : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let T : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let hcomp : I ≫ R ≅ A ≫ E :=
    eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq i' r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq (a ≫ h) W.i)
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
        exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap (a ≫ h)) W.toSource
          (schemeStackMap_representableEtale (a ≫ h)) W.etale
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
  have hB : chartPastingIsoB W W1 (a ≫ h) r hpb c1 c2 =
      (α_ I (R ≫ T) i0 ≪≫
        Bicategory.whiskerLeftIso I c2 ≪≫
        O1 ≪≫
        Bicategory.whiskerRightIso c1.symm pS) := by
    rw [chartPastingIsoB_def]
    simp only [W1, O1, hcomp, over, I, R, A, E, S, T, pS, Iso.trans_assoc]
  have hC := chartPastingIso_bicategory_coherence O1
  let sq : RelativeChartSquare (p := p) (p' := p)
      (g := (𝟙 X.toSchPseudofunctor)) (i := (𝟙 B.toSchPseudofunctor))
      e0 W W1 :=
    { h := a ≫ h
      r := r
      flat := inferInstance
      isPullback := hpb
      c₁ := c1
      c₂ := c2
      pasting := by
        rw [hA, hB]
        exact hC }
  exact ⟨W1, a, inferInstance, hv, sq, rfl, hU, hP, hZ⟩

end HodgeAtoms.Stack
