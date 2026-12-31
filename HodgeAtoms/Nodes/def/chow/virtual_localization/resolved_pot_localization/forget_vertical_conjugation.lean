module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

/-! # The classifying map of an action quotient on vertical arrows -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An arrow of a total category which lifts an identity has an equality of objects as its
base map. -/
theorem coGrothendieck_base_eq_eqToHom_of_isHomLift {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {x y : F.CoGrothendieck} (f : x ⟶ y) {b : C}
    (h : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 b) f) :
    ∃ r, f.base = eqToHom r := by
  let p := Pseudofunctor.CoGrothendieck.forget F
  have h₁ : x.base = b := IsHomLift.domain_eq p (𝟙 b) f
  have h₂ : y.base = b := IsHomLift.codomain_eq p (𝟙 b) f
  have h₃ : f.base = eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂.symm := IsHomLift.fac' p (𝟙 b) f
  exact ⟨h₁.trans h₂.symm, h₃.trans (by rw [Category.id_comp, eqToHom_trans])⟩

/-- A functor preserves a conjugation equation: if `mu` is conjugate via `δ` to `tau`, then
its image is conjugate via the image of `δ`. -/
theorem functor_map_conj_of_conj {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b : C} (δ : a ≅ b) {mu : a ⟶ a} {tau : b ⟶ b}
    (h : mu = δ.hom ≫ tau ≫ δ.inv) :
    F.map mu ≫ F.map δ.hom = F.map δ.hom ≫ F.map tau := by
  rw [h]
  refine ((F.map_comp _ _).symm.trans ?_)
  refine Eq.trans ?_ (F.map_comp _ _)
  refine congrArg F.map ?_
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Conjugation transports across a composite of three isomorphisms, given the three
naturality squares. -/
theorem iso_comp_conj_of_conj {C : Type*} [Category* C] {a b c d : C}
    (i₁ : a ≅ b) (i₂ : b ≅ c) (i₃ : c ≅ d)
    (m : a ⟶ a) (m' : b ⟶ b) (t' : c ⟶ c) (t : d ⟶ d)
    (n₁ : m ≫ i₁.hom = i₁.hom ≫ m')
    (n₂ : m' ≫ i₂.hom = i₂.hom ≫ t')
    (n₃ : t' ≫ i₃.hom = i₃.hom ≫ t) :
    m = (i₁ ≪≫ i₂ ≪≫ i₃).hom ≫ t ≫ (i₁ ≪≫ i₂ ≪≫ i₃).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  change _ ≫ i₁.hom ≫ i₂.hom ≫ i₃.hom = (i₁.hom ≫ i₂.hom ≫ i₃.hom) ≫ _
  rw [← Category.assoc, n₁, Category.assoc, ← Category.assoc _ i₂.hom, n₂, Category.assoc, n₃]
  simp only [Category.assoc]

/-- If the hom components of three composable isomorphisms in a total category each have
an identification of objects as their base, so does the composite. -/
theorem exists_eqToHom_comp_hom_base {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {a b c d : F.CoGrothendieck}
    (i₁ : a ≅ b) (i₂ : b ≅ c) (i₃ : c ≅ d)
    (h₁ : ∃ h, i₁.hom.base = eqToHom h) (h₂ : ∃ h, i₂.hom.base = eqToHom h)
    (h₃ : ∃ h, i₃.hom.base = eqToHom h) :
    ∃ h, (i₁ ≪≫ i₂ ≪≫ i₃).hom.base = eqToHom h := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  obtain ⟨r₃, hr₃⟩ := h₃
  refine ⟨r₁.trans (r₂.trans r₃), ?_⟩
  change i₁.hom.base ≫ i₂.hom.base ≫ i₃.hom.base = _
  rw [hr₁, hr₂, hr₃, eqToHom_trans, eqToHom_trans]

/-- The conjugation statement for automorphisms, for a fixed comparison isomorphism of
stacks in groupoids and the two comparison isomorphisms of total categories used to build
the conjugating isomorphism over the classifying stack. -/
theorem stackActionQuotientForget_vertical_conjugation_forall {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (x : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck)
    (X : (stackActionQuotientSlicePresentation G F A).1.CoGrothendieck)
    (δ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj x ≅ X)
    (η₁ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left ⋙
        sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1 ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (η₂ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A) ≅
      (stackActionQuotientSlicePresentation G F A).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget _) :
    ∀ (mu : x ⟶ x) (tau : X ⟶ X),
      (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map mu =
        δ.hom ≫ tau ≫ δ.inv →
      (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).map
          ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).map mu) =
        (η₁.app x ≪≫
          (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ ≪≫
          η₂.app X).hom ≫
          ((stackActionQuotientSlicePresentation G F A).2.val.functor.map tau).base ≫
        (η₁.app x ≪≫
          (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ ≪≫
          η₂.app X).inv := by
  intro mu tau h
  have n₁ : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).map
        ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).map mu) ≫
      (η₁.app x).hom = (η₁.app x).hom ≫
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).map
          ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map mu) :=
    η₁.hom.naturality mu
  have n₂ : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).map
        ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map mu) ≫
      ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ).hom =
      ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ).hom ≫
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).map tau :=
    functor_map_conj_of_conj (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)) δ h
  have n₃ : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).map tau ≫
        (η₂.app X).hom =
      (η₂.app X).hom ≫
        ((stackActionQuotientSlicePresentation G F A).2.val.functor.map tau).base :=
    η₂.hom.naturality tau
  exact iso_comp_conj_of_conj (η₁.app x)
    ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ)
    (η₂.app X) _ _ _ _ n₁ n₂ n₃

/-- The first comparison isomorphism for the classifying map of an action quotient, with
the identification of the base of its component at a given point. -/
theorem stackActionQuotientForget_exists_etaOne {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (x : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ η₁ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left ⋙
        sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1 ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A),
      ∃ h, (η₁.app x).hom.base = eqToHom h := by
  let P := stackActionQuotientSlicePresentation G F A
  let BG := quotientSlice G.X (Over.mk (𝟙 S))
  let q : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (stackActionQuotient G F A).X
      (quotientStackOver G.X (Over.mk (𝟙 S))).X := (stackActionQuotientForget G F A).left
  let E : P.1 ⟶ BG := stackActionQuotientSliceForget G F A
  have hBG (U : (Over S)ᵒᵖ) : IsGroupoid (BG.obj ⟨U⟩) := by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  have hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
  let η₁ : Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison BG ≅
      sliceExtensionTotalComparison P.1 ⋙ Pseudofunctor.CoGrothendieck.map E :=
    StackOver.ofSliceMapComparison hP.1 hBG hP.2 (quotientSlice_isStack G.X (Over.mk (𝟙 S))) E
  refine ⟨η₁, ?_⟩
  exact coGrothendieck_base_eq_eqToHom_of_isHomLift BG (η₁.app x).hom
    (StackOver.ofSliceMapComparison_vertical hP.1 hBG hP.2
      (quotientSlice_isStack G.X (Over.mk (𝟙 S))) E x)

set_option backward.isDefEq.respectTransparency false in
/-- The second comparison isomorphism for the classifying map of an action quotient, with
the identification of the base of its component at a given point. -/
theorem stackActionQuotientForget_exists_etaTwo {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (X : (stackActionQuotientSlicePresentation G F A).1.CoGrothendieck) :
    ∃ η₂ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A) ≅
        (stackActionQuotientSlicePresentation G F A).2.val.functor ⋙
          Pseudofunctor.CoGrothendieck.forget _,
      ∃ h, (η₂.app X).hom.base = eqToHom h := by
  let P := stackActionQuotientSlicePresentation G F A
  let BG := quotientSlice G.X (Over.mk (𝟙 S))
  let E : P.1 ⟶ BG := stackActionQuotientSliceForget G F A
  let f := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  have hBG (U : (Over S)ᵒᵖ) : IsGroupoid (BG.obj ⟨U⟩) := by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let o : f ⋙ Pseudofunctor.CoGrothendieck.forget BG ≅ Pseudofunctor.CoGrothendieck.forget P.1 :=
    eqToIso P.2.property
  let η₂ : Pseudofunctor.CoGrothendieck.map E ≅ f := strongTransOfFibredFunctorIso hBG f o
  refine ⟨η₂, ?_⟩
  have h : (η₂.app X).hom.base ≫ o.hom.app X = 𝟙 X.base :=
    strongTransOfFibredFunctorIso_base hBG f o X
  have ho : o.hom.app X = eqToHom (Functor.congr_obj P.2.property X) := by
    simp only [o, eqToIso.hom, eqToHom_app]
  rw [ho] at h
  refine ⟨(Functor.congr_obj P.2.property X).symm, ?_⟩
  rw [← cancel_mono (eqToHom (Functor.congr_obj P.2.property X)), h, eqToHom_trans,
    eqToHom_refl]
  rfl

/-- Assembly of the conjugating isomorphism over the classifying stack from the two
comparison isomorphisms of total categories and the three base identifications. -/
theorem stackActionQuotientForget_vertical_conjugation_of_comparisons {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (x : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck)
    (X : (stackActionQuotientSlicePresentation G F A).1.CoGrothendieck)
    (δ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj x ≅ X)
    (η₁ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left ⋙
        sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1 ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (η₂ : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A) ≅
      (stackActionQuotientSlicePresentation G F A).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget _)
    (h₁ : ∃ h, (η₁.app x).hom.base = eqToHom h)
    (h₂ : ∃ h, δ.hom.base = eqToHom h)
    (h₃ : ∃ h, (η₂.app X).hom.base = eqToHom h) :
    ∃ ε : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).obj x) ≅
        ((stackActionQuotientSlicePresentation G F A).2.val.functor.obj X).base,
      (∃ h, ε.hom.base = eqToHom h) ∧
      ∀ (mu : x ⟶ x) (tau : X ⟶ X),
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map mu =
          δ.hom ≫ tau ≫ δ.inv →
        (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).map
            ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).map mu) =
          ε.hom ≫ ((stackActionQuotientSlicePresentation G F A).2.val.functor.map tau).base ≫
            ε.inv := by
  refine ⟨η₁.app x ≪≫
      (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ ≪≫
      η₂.app X, ?_, ?_⟩
  · exact exists_eqToHom_comp_hom_base (η₁.app x)
      ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A)).mapIso δ)
      (η₂.app X) h₁ h₂ h₃
  · exact stackActionQuotientForget_vertical_conjugation_forall G F A x X δ η₁ η₂

set_option backward.isDefEq.respectTransparency false in
/-- The classifying map of an action quotient sends an arrow that is conjugate, by a comparison
over the identity, to an endomorphism of a point of the slice presentation, to an arrow conjugate
to the endomorphism of the torsor of that point. The conjugating isomorphism lies over the
identity and does not depend on the endomorphism. -/
theorem stackActionQuotientForget_vertical_conjugation {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (x : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck)
    (X : (stackActionQuotientSlicePresentation G F A).1.CoGrothendieck)
    (δ : (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).obj x ≅ X)
    (hδ : ∃ h, δ.hom.base = eqToHom h) :
    let P := stackActionQuotientSlicePresentation G F A
    let q : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (stackActionQuotient G F A).X
        (quotientStackOver G.X (Over.mk (𝟙 S))).X := (stackActionQuotientForget G F A).left
    ∃ ε : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
          ((Pseudofunctor.CoGrothendieck.map q).obj x) ≅ (P.2.val.functor.obj X).base,
      (∃ h, ε.hom.base = eqToHom h) ∧
      ∀ (mu : x ⟶ x) (tau : X ⟶ X),
        (sliceExtensionTotalComparison P.1).map mu = δ.hom ≫ tau ≫ δ.inv →
        (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).map
            ((Pseudofunctor.CoGrothendieck.map q).map mu) =
          ε.hom ≫ (P.2.val.functor.map tau).base ≫ ε.inv := by
  intro P q
  obtain ⟨η₁, h₁⟩ := stackActionQuotientForget_exists_etaOne G F A x
  obtain ⟨η₂, h₃⟩ := stackActionQuotientForget_exists_etaTwo G F A X
  show ∃ ε : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
        ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).obj x) ≅
      ((stackActionQuotientSlicePresentation G F A).2.val.functor.obj X).base,
    (∃ h, ε.hom.base = eqToHom h) ∧
    ∀ (mu : x ⟶ x) (tau : X ⟶ X),
      (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F A).1).map mu =
        δ.hom ≫ tau ≫ δ.inv →
      (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).map
          ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left).map mu) =
        ε.hom ≫ ((stackActionQuotientSlicePresentation G F A).2.val.functor.map tau).base ≫
          ε.inv
  exact stackActionQuotientForget_vertical_conjugation_of_comparisons G F A x X δ η₁ η₂
    h₁ hδ h₃

end HodgeAtoms.Stack
