module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_compositor_restriction_naturality

/-!
# Step of the joint monoidal assignment: the composition modification

The three differentials `d₁ : A₁ → B₁`, `d₂ : A₂ → B₂`, `d₃ : A₃ → B₃` define three
two-term complexes (hence three quotient stacks) and are not composed with each other.
For fibre-compatible monoidal stack-morphism data `F₂₁ : (d₁, d₂)`,
`F₃₂ : (d₂, d₃)`, `F₃₁ : (d₁, d₃)`, composable chain maps `φ : d₁ → d₂`, `ψ : d₂ → d₃`
have a modification from the transformation of the
composite to the composite of the transformations, with the canonical slice
components `c`.
-/
public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

open scoped Pseudofunctor.StrongTrans in
/-- It suffices to check a composite modification on the identified component
functors, using the ordinary pasted square for the two comparisons. -/
private theorem QuotientObject.MonoidalStackMorphism.pasted_modification_square
    {X Y Z : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (T : X ⟶ Y) (S : Y ⟶ Z) (K : X ⟶ Z)
    {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {PU : X.obj U ⥤ Y.obj U} {PV : X.obj V ⥤ Y.obj V}
    {QU : Y.obj U ⥤ Z.obj U} {QV : Y.obj V ⥤ Z.obj V}
    {LU : X.obj U ⥤ Z.obj U} {LV : X.obj V ⥤ Z.obj V}
    (hU : T.app U = PU.toCatHom) (hV : T.app V = PV.toCatHom)
    (kU : S.app U = QU.toCatHom) (kV : S.app V = QV.toCatHom)
    (lU : K.app U = LU.toCatHom) (lV : K.app V = LV.toCatHom)
    (a : (X.map f).toFunctor ⋙ PV ≅ PU ⋙ (Y.map f).toFunctor)
    (b : (Y.map f).toFunctor ⋙ QV ≅ QU ⋙ (Z.map f).toFunctor)
    (c : (X.map f).toFunctor ⋙ LV ≅ LU ⋙ (Z.map f).toFunctor)
    (ha : T.naturality f =
      eqToIso (congrArg (fun F => X.map f ≫ F) hV) ≪≫ Cat.Hom.isoMk a ≪≫
        eqToIso (congrArg (fun F => F ≫ Y.map f) hU.symm))
    (hb : S.naturality f =
      eqToIso (congrArg (fun F => Y.map f ≫ F) kV) ≪≫ Cat.Hom.isoMk b ≪≫
        eqToIso (congrArg (fun F => F ≫ Z.map f) kU.symm))
    (hc : K.naturality f =
      eqToIso (congrArg (fun F => X.map f ≫ F) lV) ≪≫ Cat.Hom.isoMk c ≪≫
        eqToIso (congrArg (fun F => F ≫ Z.map f) lU.symm))
    (eU : LU ≅ PU ⋙ QU) (eV : LV ≅ PV ⋙ QV)
    (hsq : ∀ x : X.obj U, c.hom.app x ≫ (Z.map f).toFunctor.map (eU.hom.app x) =
      eV.hom.app ((X.map f).toFunctor.obj x) ≫ QV.map (a.hom.app x) ≫ b.hom.app (PU.obj x)) :
    Bicategory.whiskerLeft (X.map f)
        (eqToHom lV ≫ (Cat.Hom.isoMk eV).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hV kV).symm) ≫
      ((T ≫ S).naturality f).hom =
    (K.naturality f).hom ≫ Bicategory.whiskerRight
      (eqToHom lU ≫ (Cat.Hom.isoMk eU).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hU kU).symm)
      (Z.map f) := by
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, ha, hb, hc]
  have pasted := HodgeAtoms.Stack.vcomp_naturality_conj
    (X.map f).toFunctor (Y.map f).toFunctor (Z.map f).toFunctor hU hV kU kV a b
  erw [pasted]
  refine naturality_eqToHom_conj (X.map f).toFunctor (Z.map f).toFunctor
    lU (congrArg₂ (· ≫ ·) hU kU) lV (congrArg₂ (· ≫ ·) hV kV) c _
    eU.hom eV.hom ?_
  ext x
  simpa using hsq x

set_option backward.isDefEq.respectTransparency false in
open scoped Pseudofunctor.StrongTrans in
/-- For the selected Picard structures and fibre-compatible stack-morphism data on the ordered pairs
`(d₁, d₂)`, `(d₂, d₃)`, `(d₁, d₃)` of differentials, the compositor `c` supplied by
`QuotientObject.canonicalPushforwardCompositor` gives the slice component comparison for a
modification of the strong transformations associated to composable chain maps `φ`, `ψ`. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_underlying"]
theorem QuotientObject.MonoidalStackMorphism.exists_composition_modification_underlying
    {A₁ B₁ A₂ B₂ A₃ B₃ : Sheaf J AddCommGrpCat.{w}} {d₁ : A₁ ⟶ B₁}
    {d₂ : A₂ ⟶ B₂} {d₃ : A₃ ⟶ B₃}
    (F₂₁ : QuotientObject.MonoidalStackMorphism J A₁ B₁ A₂ B₂ d₁ d₂
      (fun U => quotientPicardMonoidal J (Arrow.mk d₁) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d₂) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₁) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₂) ⟨op U⟩))
    (hF₂₁ : QuotientObject.MonoidalStackMorphism.fiberCompatible d₁ d₂ F₂₁)
    (F₃₂ : QuotientObject.MonoidalStackMorphism J A₂ B₂ A₃ B₃ d₂ d₃
      (fun U => quotientPicardMonoidal J (Arrow.mk d₂) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d₃) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₂) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₃) ⟨op U⟩))
    (hF₃₂ : QuotientObject.MonoidalStackMorphism.fiberCompatible d₂ d₃ F₃₂)
    (F₃₁ : QuotientObject.MonoidalStackMorphism J A₁ B₁ A₃ B₃ d₁ d₃
      (fun U => quotientPicardMonoidal J (Arrow.mk d₁) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d₃) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₁) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d₃) ⟨op U⟩))
    (hF₃₁ : QuotientObject.MonoidalStackMorphism.fiberCompatible d₁ d₃ F₃₁)
    (φ₀ : A₁ ⟶ A₂) (φ₁ : B₁ ⟶ B₂)
    (hφ : d₁ ≫ φ₁ = φ₀ ≫ d₂) (ψ₀ : A₂ ⟶ A₃) (ψ₁ : B₂ ⟶ B₃)
    (hψ : d₂ ≫ ψ₁ = ψ₀ ≫ d₃) :
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (F₃₁.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, hφ, Category.assoc, hψ, Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (F₂₁.trans φ₀ φ₁ hφ) (F₃₂.trans ψ₀ ψ₁ hψ)),
      ∀ U : C,
        let c := QuotientObject.canonicalPushforwardCompositor (J := J.over U)
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hφ])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hψ])
        ∃ (hl : (F₃₁.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, hφ, Category.assoc, hψ, Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hφ,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hψ, Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (F₂₁.trans φ₀ φ₁ hφ)
              (F₃₂.trans ψ₀ ψ₁ hψ)).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk hφ)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk hψ)).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm := by
  have h : d₁ ≫ (φ₁ ≫ ψ₁) = (φ₀ ≫ ψ₀) ≫ d₃ := by
    rw [← Category.assoc, hφ, Category.assoc, hψ, Category.assoc]
  let c (U : C) :=
    let s := J.overPullback AddCommGrpCat U
    QuotientObject.canonicalPushforwardCompositor (J := J.over U)
      (s.map φ₀) (s.map φ₁) (s.map_commSq (CommSq.mk hφ)).w
      (s.map ψ₀) (s.map ψ₁) (s.map_commSq (CommSq.mk hψ)).w
  have hl := hF₃₁.1 (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h
  have hr (U : C) := congrArg₂ (· ≫ ·) (hF₂₁.1 φ₀ φ₁ hφ U) (hF₃₂.1 ψ₀ ψ₁ hψ U)
  have key {U V : C} (g : V ⟶ U) :=
    QuotientObject.MonoidalStackMorphism.pasted_modification_square
      (X := abelianQuotientStack J A₁ B₁ d₁) (Y := abelianQuotientStack J A₂ B₂ d₂)
      (Z := abelianQuotientStack J A₃ B₃ d₃)
      (F₂₁.trans φ₀ φ₁ hφ) (F₃₂.trans ψ₀ ψ₁ hψ)
      (F₃₁.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h) g.op.toLoc
      (F₂₁.trans_app φ₀ φ₁ hφ U) (F₂₁.trans_app φ₀ φ₁ hφ V)
      (F₃₂.trans_app ψ₀ ψ₁ hψ U) (F₃₂.trans_app ψ₀ ψ₁ hψ V)
      (F₃₁.trans_app (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h U) (F₃₁.trans_app (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h V)
      (QuotientObject.restrictionPullbackComparison φ₀ φ₁ hφ g)
      (QuotientObject.restrictionPullbackComparison ψ₀ ψ₁ hψ g)
      (QuotientObject.restrictionPullbackComparison (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h g)
      (F₂₁.trans_naturality φ₀ φ₁ hφ g) (F₃₂.trans_naturality ψ₀ ψ₁ hψ g)
      (F₃₁.trans_naturality (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h g) (c U) (c V)
      (QuotientObject.sliceCompositor_restriction_naturality φ₀ φ₁ hφ ψ₀ ψ₁ hψ g)
  let Γ : Pseudofunctor.StrongTrans.Modification
      (F₃₁.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) h) (F₂₁.trans φ₀ φ₁ hφ ≫ F₃₂.trans ψ₀ ψ₁ hψ) :=
    { app := fun a => eqToHom (hl a.as.unop) ≫ (Cat.Hom.isoMk (c a.as.unop)).hom ≫
        eqToHom (hr a.as.unop).symm
      naturality := fun f => key f.as.unop }
  exact ⟨Γ, fun U => ⟨hl U, hr U, rfl⟩⟩

end HodgeAtoms.Stack

end
