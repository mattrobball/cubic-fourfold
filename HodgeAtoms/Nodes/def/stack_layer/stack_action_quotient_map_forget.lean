module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_inv_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- On the slice presentations of action quotients, the canonical total-category isomorphism
identifying the composite of equivariant postcomposition and the forgetful map to `BG`
with the forgetful map on the source, induced by equivariant postcomposition fixing the
underlying `G`-torsor. -/
def stackActionQuotientSliceForgetComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ⋙
      Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D) ≅
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A) := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y D
  let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
  have hQ := stackActionQuotient_isStack G Y D Q.1 Q.2.val Q.2.property
  have groupoid : ∀ U : (Over S)ᵒᵖ, IsGroupoid (BGSlice.obj ⟨U⟩) := fun U => by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let fFX := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFX : fFX ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget P.1 := eqToIso P.2.property
  let esForgetX : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A) ≅ fFX :=
    strongTransOfFibredFunctorIso groupoid fFX overFX
  let fFY := Q.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFY : fFY ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget Q.1 := eqToIso Q.2.property
  let esForgetY : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D) ≅ fFY :=
    strongTransOfFibredFunctorIso groupoid fFY overFY
  let q := stackActionQuotientProjection G D
  let m := stackActionQuotientTotalMap G f
  let fM := (P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse
  let inverseOver : Q.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅ q :=
    isoWhiskerLeft Q.2.val.inverse (eqToIso Q.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight Q.2.val.counitIso q ≪≫
      Functor.leftUnitor q
  let overM : fM ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅
      Pseudofunctor.CoGrothendieck.forget P.1 :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (P.2.val.functor ⋙ m) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G f)).trans
          P.2.property))
  let esMap : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ≅ fM :=
    Classical.choose (Classical.choose_spec (strongTrans_of_fibredFunctor hQ.1 fM overM))
  exact isoWhiskerRight esMap (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D)) ≪≫
    isoWhiskerLeft fM esForgetY ≪≫
    Functor.associator (P.2.val.functor ⋙ m) Q.2.val.inverse fFY ≪≫
    isoWhiskerLeft (P.2.val.functor ⋙ m)
      ((Functor.associator Q.2.val.inverse Q.2.val.functor _).symm ≪≫
        isoWhiskerRight Q.2.val.counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
    Functor.associator P.2.val.functor m _ ≪≫
    esForgetX.symm

/-- The canonical slice-presentation comparison `stackActionQuotientSliceForgetComparison` is
vertical over `Over S`: its image under `CoGrothendieck.forget` at every object is the identity. -/
theorem stackActionQuotientSliceForgetComparison_base {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (x : (stackActionQuotientSlicePresentation G X A).1.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map
      ((stackActionQuotientSliceForgetComparison G X Y A D f).hom.app x) = 𝟙 x.base := by
  dsimp only [stackActionQuotientSliceForgetComparison]
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Y D
  let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
  have hQ := stackActionQuotient_isStack G Y D Q.1 Q.2.val Q.2.property
  have groupoid : ∀ U : (Over S)ᵒᵖ, IsGroupoid (BGSlice.obj ⟨U⟩) := fun U => by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let fFX := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFX : fFX ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget P.1 := eqToIso P.2.property
  let esForgetX : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A) ≅ fFX :=
    strongTransOfFibredFunctorIso groupoid fFX overFX
  have hFX : ∀ z, (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.hom.app z) ≫
      overFX.hom.app z = 𝟙 z.base := strongTransOfFibredFunctorIso_base groupoid fFX overFX
  let fFY := Q.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFY : fFY ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget Q.1 := eqToIso Q.2.property
  let esForgetY : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y D) ≅ fFY :=
    strongTransOfFibredFunctorIso groupoid fFY overFY
  have hFY : ∀ z, (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetY.hom.app z) ≫
      overFY.hom.app z = 𝟙 z.base := strongTransOfFibredFunctorIso_base groupoid fFY overFY
  let q := stackActionQuotientProjection G D
  let m := stackActionQuotientTotalMap G f
  let fM := (P.2.val.functor ⋙ m) ⋙ Q.2.val.inverse
  let inverseOver : Q.2.val.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅ q :=
    isoWhiskerLeft Q.2.val.inverse (eqToIso Q.2.property.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight Q.2.val.counitIso q ≪≫
      Functor.leftUnitor q
  let overM : fM ⋙ Pseudofunctor.CoGrothendieck.forget Q.1 ≅
      Pseudofunctor.CoGrothendieck.forget P.1 :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (P.2.val.functor ⋙ m) inverseOver ≪≫
      eqToIso ((Functor.assoc _ _ _).trans
        ((congrArg (P.2.val.functor ⋙ ·) (stackActionQuotientTotalMap_comp_projection G f)).trans
          P.2.property))
  have hMSpec := Classical.choose_spec (strongTrans_of_fibredFunctor hQ.1 fM overM)
  let esMap : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f) ≅ fM :=
    Classical.choose hMSpec
  have hM : ∀ z, (Pseudofunctor.CoGrothendieck.forget Q.1).map (esMap.hom.app z) ≫
      overM.hom.app z = 𝟙 z.base := Classical.choose_spec hMSpec
  have hFX_inv : (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.inv.app x) =
      overFX.hom.app x := by
    have h1 : (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.inv.app x) ≫
        (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.hom.app x) = 𝟙 _ := by
      rw [← Functor.map_comp, esForgetX.inv_hom_id_app]
      exact CategoryTheory.Functor.map_id _ _
    have h2 : (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.inv.app x) ≫
        ((Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.hom.app x) ≫
          overFX.hom.app x) = overFX.hom.app x := by
      rw [← Category.assoc, h1, Category.id_comp]
    erw [hFX x, Category.comp_id] at h2
    exact h2
  have hFY_hom : (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetY.hom.app (fM.obj x)) =
      overFY.inv.app (fM.obj x) := by
    have h2 := congrArg (· ≫ overFY.inv.app (fM.obj x)) (hFY (fM.obj x))
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp] at h2
    exact h2
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.leftUnitor_hom_app, Functor.map_comp, Category.id_comp]
  change (Pseudofunctor.CoGrothendieck.forget Q.1).map (esMap.hom.app x) ≫
    (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetY.hom.app (fM.obj x)) ≫
    q.map (Q.2.val.counitIso.hom.app ((P.2.val.functor ⋙ m).obj x)) ≫
    (Pseudofunctor.CoGrothendieck.forget BGSlice).map (esForgetX.inv.app x) = 𝟙 x.base
  erw [hFY_hom, hFX_inv]
  have hOverM : overM.hom.app x =
      overFY.inv.app (fM.obj x) ≫
        q.map (Q.2.val.counitIso.hom.app ((P.2.val.functor ⋙ m).obj x)) ≫
        overFX.hom.app x := by
    simp only [overM, inverseOver, overFY, overFX, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc]
    rfl
  erw [← hOverM]
  exact hM x

section Generic

open Bicategory
open Pseudofunctor.CoGrothendieck (cartesianLift)

universe u₁ v₁ w z

variable {C : Type u₁} [Category.{v₁} C]

private abbrev qcgL {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {R S : C} (d : K.obj ⟨op S⟩)
    (b : R ⟶ S) :
    (Pseudofunctor.CoGrothendieck.ι K R).obj ((K.map b.op.toLoc).toFunctor.obj d) ⟶ (Pseudofunctor.CoGrothendieck.ι K S).obj d :=
  cartesianLift d b

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma qmap_cgL {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (ζ : P ⟶ Q) {R T : C}
    (a : P.obj ⟨op T⟩) (g : R ⟶ T) :
    (Pseudofunctor.CoGrothendieck.map ζ).map (qcgL a g) =
      (Pseudofunctor.CoGrothendieck.ι Q R).map ((ζ.naturality g.op.toLoc).hom.toNatTrans.app a) ≫
        qcgL ((ζ.app ⟨op T⟩).toFunctor.obj a) g := by
  erw [ι_map_comp_cartesianLift g ((ζ.naturality g.op.toLoc).hom.toNatTrans.app a)]
  ext
  · simp
  · simp

private lemma qcg_cancel {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hK : ∀ U : Cᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) {x y z : K.CoGrothendieck}
    (u v : x ⟶ y) (f : y ⟶ z) (hb : u.base = v.base) (h : u ≫ f = v ≫ f) : u = v := by
  obtain ⟨ub, uf⟩ := u
  obtain ⟨vb, vf⟩ := v
  dsimp only at hb
  subst hb
  have h2 := Pseudofunctor.CoGrothendieck.Hom.congr h
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl] at h2
  have hA : IsIso ((K.map ub.op.toLoc).toFunctor.map f.fiber) := by
    have := @IsGroupoid.all_isIso _ _ (hK (op y.base)) _ _ f.fiber
    infer_instance
  have h3 : uf ≫ ((K.map ub.op.toLoc).toFunctor.map f.fiber ≫
      (K.mapComp f.base.op.toLoc ub.op.toLoc).inv.toNatTrans.app z.fiber) =
      vf ≫ ((K.map ub.op.toLoc).toFunctor.map f.fiber ≫
      (K.mapComp f.base.op.toLoc ub.op.toLoc).inv.toNatTrans.app z.fiber) := by
    refine h2.trans ?_
    exact Category.comp_id _
  rw [cancel_mono] at h3
  subst h3
  rfl


section LiftHelpers

universe u₂ v₂ u₃ v₃ u₄ v₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] (p : 𝒳 ⥤ C)

private lemma qlift_trans {F₁ F₂ F₃ : D ⥤ 𝒳} (e₁ : F₁ ≅ F₂) (e₂ : F₂ ≅ F₃) (x : D) {T : C}
    (h₁ : p.IsHomLift (𝟙 T) (e₁.hom.app x)) (h₂ : p.IsHomLift (𝟙 T) (e₂.hom.app x)) :
    p.IsHomLift (𝟙 T) ((e₁ ≪≫ e₂).hom.app x) := by
  rw [Iso.trans_hom, NatTrans.comp_app]
  infer_instance

private lemma qlift_id {a : 𝒳} {T : C} (h : p.obj a = T) : p.IsHomLift (𝟙 T) (𝟙 a) :=
  IsHomLift.id h

private lemma qlift_map_eqToHom (G : D ⥤ 𝒳) {a b : D} (h : a = b) {T : C}
    (hT : p.obj (G.obj a) = T) : p.IsHomLift (𝟙 T) (G.map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, G.map_id]
  exact IsHomLift.id hT

end LiftHelpers

end Generic

section Slice

open Pseudofunctor.CoGrothendieck (cartesianLift)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u₁ v₁ w w'

variable {C : Type u₁} [Category.{v₁} C] {S : C}

set_option backward.isDefEq.respectTransparency false in
private lemma qcomp_ι_map (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) {T : C}
    {a b : (sliceExtension K).obj ⟨op T⟩} (m : a ⟶ b) :
    (sliceExtensionTotalComparison K).map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension K) T).map m) = m.1 := by
  have h := (sliceExtensionTotalComparison K).map_id ((Pseudofunctor.CoGrothendieck.ι _ T).obj b)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (m.1 ≫ ·) h).trans ?_
  exact Category.comp_id _


set_option backward.isDefEq.respectTransparency false in
private lemma qcomp_map_ι (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} (ζ : P ⟶ sliceExtension K) {T : C}
    {a a' : P.obj ⟨op T⟩} (m : a ⟶ a') :
    (Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K).map
      ((Pseudofunctor.CoGrothendieck.ι P T).map m) = ((ζ.app ⟨op T⟩).toFunctor.map m).1 := by
  rw [Functor.comp_map, cgMap_ι_map]
  exact qcomp_ι_map K _

set_option backward.isDefEq.respectTransparency false in
private lemma qlift_over {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {A B : K.CoGrothendieck}
    (φ : A ⟶ B) {Y : Over S} {T : C} (hT : Y.left = T)
    (hφ : (Pseudofunctor.CoGrothendieck.forget K).IsHomLift (𝟙 Y) φ) :
    (totalProj K).IsHomLift (𝟙 T) φ := by
  subst hT
  have hA := IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget K) (𝟙 Y) φ
  have hB := IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget K) (𝟙 Y) φ
  refine IsHomLift.of_fac (totalProj K) _ _ (congrArg Comma.left hA) (congrArg Comma.left hB) ?_
  have e := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget K) (𝟙 Y) φ
  change _ = _ ≫ ((Pseudofunctor.CoGrothendieck.forget K).map φ).left ≫ _
  rw [e]
  simp

set_option backward.isDefEq.respectTransparency false in
private lemma qfib_cancel {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (hK : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) {T : C}
    {a b : (sliceExtension K).obj ⟨op T⟩} (φ ψ : a ⟶ b) {c : K.CoGrothendieck}
    (f : b.1 ⟶ c) (h : φ.1 ≫ f = ψ.1 ≫ f) : φ = ψ := by
  apply Subtype.ext
  refine qcg_cancel (fun U => hK U) φ.1 ψ.1 f ?_ h
  apply Over.OverMorphism.ext
  have e1 := IsHomLift.fac' (totalProj K) (𝟙 T) φ.1
  have e2 := IsHomLift.fac' (totalProj K) (𝟙 T) ψ.1
  exact e1.trans e2.symm

set_option backward.isDefEq.respectTransparency false in
private lemma qcomp_map_cgL (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} (ζ : P ⟶ sliceExtension K)
    {R T : C} (a : P.obj ⟨op T⟩) (g : R ⟶ T) :
    (Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K).map (qcgL a g) =
      ((ζ.naturality g.op.toLoc).hom.toNatTrans.app a).1 ≫
        (sliceExtensionTotalComparison K).map (qcgL ((ζ.app ⟨op T⟩).toFunctor.obj a) g) := by
  rw [Functor.comp_map, qmap_cgL, Functor.map_comp, qcomp_ι_map]

set_option backward.isDefEq.respectTransparency false in
private lemma qcomp_cgN (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) {R T : C}
    {d d' : (sliceExtension K).obj ⟨op T⟩} (g : R ⟶ T) (n : d ⟶ d') :
    (((sliceExtension K).map g.op.toLoc).toFunctor.map n).1 ≫
        (sliceExtensionTotalComparison K).map (qcgL d' g) =
      (sliceExtensionTotalComparison K).map (qcgL d g) ≫ n.1 := by
  rw [← qcomp_ι_map K n, ← qcomp_ι_map K, ← Functor.map_comp, ← Functor.map_comp]
  erw [← cartesianLift_comp_ι_map _ n]

set_option backward.isDefEq.respectTransparency false in
private lemma qmod_step (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (hK : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} (ζ ζ' : P ⟶ sliceExtension K)
    (κ : Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K ⟶
      Pseudofunctor.CoGrothendieck.map ζ' ⋙ sliceExtensionTotalComparison K)
    {R T : C} (g : R ⟶ T) (a : P.obj ⟨op T⟩)
    (n : (ζ.app ⟨op T⟩).toFunctor.obj a ⟶ (ζ'.app ⟨op T⟩).toFunctor.obj a)
    (n' : (ζ.app ⟨op R⟩).toFunctor.obj ((P.map g.op.toLoc).toFunctor.obj a) ⟶
      (ζ'.app ⟨op R⟩).toFunctor.obj ((P.map g.op.toLoc).toFunctor.obj a))
    (hn : n.1 = κ.app ⟨T, a⟩) (hn' : n'.1 = κ.app ⟨R, (P.map g.op.toLoc).toFunctor.obj a⟩) :
    n' ≫ (ζ'.naturality g.op.toLoc).hom.toNatTrans.app a =
      (ζ.naturality g.op.toLoc).hom.toNatTrans.app a ≫
        ((sliceExtension K).map g.op.toLoc).toFunctor.map n := by
  apply qfib_cancel hK _ _
    ((sliceExtensionTotalComparison K).map (qcgL ((ζ'.app ⟨op T⟩).toFunctor.obj a) g))
  have k1 := qcomp_map_cgL K ζ' a g
  have k2 := qcomp_map_cgL K ζ a g
  have k3 := qcomp_cgN K g n
  have k4 : (Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K).map
      (qcgL a g) ≫ κ.app ⟨T, a⟩ = κ.app ⟨R, (P.map g.op.toLoc).toFunctor.obj a⟩ ≫
      (Pseudofunctor.CoGrothendieck.map ζ' ⋙ sliceExtensionTotalComparison K).map (qcgL a g) :=
    κ.naturality (qcgL a g)
  calc _ = n'.1 ≫ (((ζ'.naturality g.op.toLoc).hom.toNatTrans.app a).1 ≫
          (sliceExtensionTotalComparison K).map
            (qcgL ((ζ'.app ⟨op T⟩).toFunctor.obj a) g)) := Category.assoc _ _ _
    _ = _ := by rw [hn', ← k1, ← k4, k2, Category.assoc, ← hn, ← k3]
    _ = _ := (Category.assoc _ _ _).symm

end Slice

set_option backward.isDefEq.respectTransparency false in
private theorem qcore {S : Scheme.{u}}
    {F K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (ζ ζ' : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor)
    (κ : Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K ≅
      Pseudofunctor.CoGrothendieck.map ζ' ⋙ sliceExtensionTotalComparison K)
    (hv : ∀ x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.CoGrothendieck,
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift
        (𝟙 x.base) (κ.hom.app x)) :
    ∃! θ : ζ ≅ ζ',
      ∀ x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.CoGrothendieck,
        (sliceExtensionTotalComparison K).map
          ((Pseudofunctor.CoGrothendieck.ι _ x.base).map
            ((θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) =
        κ.hom.app x := by
  let cx : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.obj b),
      (ζ.app b).toFunctor.obj a ⟶ (ζ'.app b).toFunctor.obj a :=
    fun b a => ⟨κ.hom.app ⟨b.as.unop, a⟩, hv ⟨b.as.unop, a⟩⟩
  have cx_nat : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {a a' : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.obj b} (m : a ⟶ a'),
      (ζ.app b).toFunctor.map m ≫ cx b a' =
        cx b a ≫ (ζ'.app b).toFunctor.map m := by
    intro b a a' m
    apply Subtype.ext
    have h := κ.hom.naturality ((Pseudofunctor.CoGrothendieck.ι _ b.as.unop).map m)
    have e1 : (Pseudofunctor.CoGrothendieck.map ζ ⋙ sliceExtensionTotalComparison K).map
        ((Pseudofunctor.CoGrothendieck.ι _ b.as.unop).map m) =
        ((ζ.app b).toFunctor.map m).1 :=
      qcomp_map_ι K ζ m
    have e2 : (Pseudofunctor.CoGrothendieck.map ζ' ⋙ sliceExtensionTotalComparison K).map
        ((Pseudofunctor.CoGrothendieck.ι _ b.as.unop).map m) =
        ((ζ'.app b).toFunctor.map m).1 :=
      qcomp_map_ι K ζ' m
    exact (congrArg (· ≫ κ.hom.app ⟨b.as.unop, a'⟩) e1).symm.trans
      (h.trans (congrArg (κ.hom.app ⟨b.as.unop, a⟩ ≫ ·) e2))
  have hQG : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      IsGroupoid ((StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor.obj b) :=
    fun b => sliceExtension_isGroupoid hKG b.as.unop
  let θapp : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, ζ.app b ≅ ζ'.app b := fun b =>
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun a => @asIso _ _ _ _ (cx b a) ((hQG b).all_isIso _)) (fun m => cx_nat b m))
  have hθapp : ∀ b a, (θapp b).hom.toNatTrans.app a = cx b a := fun _ _ => rfl
  let θ : ζ ≅ ζ' := Pseudofunctor.StrongTrans.isoMk θapp (fun {b b'} f => by
    rcases b with ⟨⟨T⟩⟩
    rcases b' with ⟨⟨R⟩⟩
    rcases f with ⟨⟨g⟩⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext a
    rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      hθapp, hθapp]
    have key := qmod_step K hKG ζ ζ' κ.hom g a (cx ⟨op T⟩ a)
      (cx ⟨op R⟩ (((StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.map ⟨op g⟩).toFunctor.obj a))
      rfl rfl
    exact key)
  refine ⟨θ, fun x => qcomp_ι_map K _, fun θ' hθ' => ?_⟩
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext a
  apply Subtype.ext
  exact (qcomp_ι_map K _).symm.trans (hθ' ⟨b.as.unop, a⟩)

/-- Given groupoid-valued fppf slice stacks `F, H, K` over `S` and strong transformations
`α : F ⟶ H`, `β : H ⟶ K`, `δ : F ⟶ K` equipped with a vertical total-category isomorphism
`eSlice : map α ⋙ map β ≅ map δ`, there is a unique invertible modification between the
composite of the extended morphisms for `α` and `β` and the extended morphism for `δ` whose
image under `sliceExtensionTotalComparison K` agrees with the induced total-category comparison. -/
@[blueprint "stack_action_quotient_map_forget"]
theorem StackOver.ofSlice_map_comp_exists {S : Scheme.{u}}
    {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (hKS : K.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (β : H ⟶ K) (δ : F ⟶ K)
    (eSlice : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map δ)
    (heSlice : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget K).map (eSlice.hom.app x) = 𝟙 x.base) :
    let hα := StackOver.ofSlice_map_exists hFG hHG hFS hHS α
    let hδ := StackOver.ofSlice_map_exists hFG hKG hFS hKS δ
    let hβ := StackOver.ofSlice_map_exists hHG hKG hHS hKS β
    let uL : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor := (Classical.choose hα).left
    let qXL : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor := (Classical.choose hδ).left
    let qYL : (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice K hKG hKS).X.toSchPseudofunctor := (Classical.choose hβ).left
    let eu : Pseudofunctor.CoGrothendieck.map uL ⋙ sliceExtensionTotalComparison H ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α :=
      Classical.choose (Classical.choose_spec hα)
    let eqX : Pseudofunctor.CoGrothendieck.map qXL ⋙ sliceExtensionTotalComparison K ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map δ :=
      Classical.choose (Classical.choose_spec hδ)
    let eqY : Pseudofunctor.CoGrothendieck.map qYL ⋙ sliceExtensionTotalComparison K ≅
        sliceExtensionTotalComparison H ⋙ Pseudofunctor.CoGrothendieck.map β :=
      Classical.choose (Classical.choose_spec hβ)
    let κ : Pseudofunctor.CoGrothendieck.map (uL ≫ qYL) ⋙ sliceExtensionTotalComparison K ≅
        Pseudofunctor.CoGrothendieck.map qXL ⋙ sliceExtensionTotalComparison K :=
      isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso uL qYL) _ ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map uL) eqY ≪≫
        (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight eu (Pseudofunctor.CoGrothendieck.map β) ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (sliceExtensionTotalComparison F) eSlice ≪≫
        eqX.symm
    ∃! θ : uL ≫ qYL ≅ qXL,
      ∀ x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.CoGrothendieck,
        (sliceExtensionTotalComparison K).map
          ((Pseudofunctor.CoGrothendieck.ι _ x.base).map
            ((θ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) =
        κ.hom.app x := by
  intro hα hδ hβ uL qXL qYL eu eqX eqY κ
  have hu := Classical.choose_spec (Classical.choose_spec hα)
  have hX := Classical.choose_spec (Classical.choose_spec hδ)
  have hY := Classical.choose_spec (Classical.choose_spec hβ)
  have hv : ∀ x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.CoGrothendieck,
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base) (κ.hom.app x) := by
    intro x
    have hT : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).obj x.fiber.1 = x.base := x.fiber.2
    have i1 : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base) ((sliceExtensionTotalComparison K).map
        ((Pseudofunctor.CoGrothendieck.mapCompIso uL qYL).hom.app x)) := by
      simp only [Pseudofunctor.CoGrothendieck.mapCompIso, NatIso.ofComponents_hom_app,
        eqToIso.hom]
      exact qlift_map_eqToHom _ (sliceExtensionTotalComparison K) _ ((Pseudofunctor.CoGrothendieck.map qYL).obj
        ((Pseudofunctor.CoGrothendieck.map uL).obj x)).fiber.2
    have i2 : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base)
        (eqY.hom.app ((Pseudofunctor.CoGrothendieck.map uL).obj x)) := by
      exact qlift_over _ ((Pseudofunctor.CoGrothendieck.map uL).obj x).fiber.2
        (hY ((Pseudofunctor.CoGrothendieck.map uL).obj x))
    have i3' : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj H).IsHomLift (𝟙 x.base) (eu.hom.app x) := by
      exact qlift_over _ hT (hu x)
    have i3 : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base)
        ((Pseudofunctor.CoGrothendieck.map β).map (eu.hom.app x)) :=
      IsHomLift.of_fac (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K) _ _
        (IsHomLift.domain_eq (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj H)
          (𝟙 x.base) (eu.hom.app x))
        (IsHomLift.codomain_eq (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj H)
          (𝟙 x.base) (eu.hom.app x))
        (IsHomLift.fac (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj H) (𝟙 x.base) (eu.hom.app x))
    have i4 : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base)
        (eSlice.hom.app ((sliceExtensionTotalComparison F).obj x)) := by
      refine IsHomLift.of_fac (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K) _ _ hT hT ?_
      change _ = _ ≫ ((Pseudofunctor.CoGrothendieck.forget K).map
        (eSlice.hom.app ((sliceExtensionTotalComparison F).obj x))).left ≫ _
      rw [heSlice]
      erw [Category.id_comp, eqToHom_trans, eqToHom_refl]
    have i5' : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base) (eqX.hom.app x) := by
      exact qlift_over _ hT (hX x)
    have i5 : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift (𝟙 x.base) (eqX.inv.app x) := by
      have i5'' : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift
          (𝟙 x.base) (eqX.app x).hom := i5'
      exact IsHomLift.lift_id_inv (p := HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K) x.base (eqX.app x)
    have ia : ∀ {a : K.CoGrothendieck},
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).obj a = x.base →
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj K).IsHomLift
          (𝟙 x.base) (𝟙 a) := fun h => qlift_id _ h
    exact qlift_trans _ _ _ x i1 (qlift_trans _ _ _ x
      (ia ((Pseudofunctor.CoGrothendieck.map qYL).obj
        ((Pseudofunctor.CoGrothendieck.map uL).obj x)).fiber.2) (qlift_trans _ _ _ x i2
      (qlift_trans _ _ _ x (ia ((Pseudofunctor.CoGrothendieck.map uL).obj x).fiber.2) (qlift_trans _ _ _ x i3 (qlift_trans _ _ _ x (by exact ia hT)
        (qlift_trans _ _ _ x i4 i5))))))
  exact qcore hFG hKG hFS hKS (uL ≫ qYL) qXL κ hv

/-- The extended morphism `StackOver.ofSliceMap α` is isomorphic to the morphism chosen by
`StackOver.ofSlice_map_exists` for the same slice transformation `α`. -/
@[blueprint "HodgeAtoms.Stack.StackOver.ofSliceMap_iso_ofSlice_map_exists"]
theorem StackOver.ofSliceMap_iso_ofSlice_map_exists {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice H hHG hHS).X.toSchPseudofunctor))
      (StackOver.ofSliceMap hFG hHG hFS hHS α).left
      ((Classical.choose (StackOver.ofSlice_map_exists hFG hHG hFS hHS α)).left)) := by
  classical
  let h := StackOver.ofSlice_map_exists hFG hHG hFS hHS α
  let f := Classical.choose h
  have hf : ∃ e : Pseudofunctor.CoGrothendieck.map f.left ⋙
        sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x) :=
    Classical.choose_spec h
  let e := Classical.choose hf
  have he := Classical.choose_spec hf
  let g := StackOver.ofSliceMap hFG hHG hFS hHS α
  let eg := StackOver.ofSliceMapComparison hFG hHG hFS hHS α
  have heg := StackOver.ofSliceMapComparison_vertical hFG hHG hFS hHS α
  let κ : Pseudofunctor.CoGrothendieck.map
        (StackOver.ofSliceMap hFG hHG hFS hHS α).left ⋙
        sliceExtensionTotalComparison H ≅
      Pseudofunctor.CoGrothendieck.map f.left ⋙
        sliceExtensionTotalComparison H :=
    eg ≪≫ e.symm
  have hv : ∀ x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.CoGrothendieck,
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj H).IsHomLift
        (𝟙 x.base) (κ.hom.app x) := by
    intro x
    have h1 : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (eg.hom.app x) := heg x
    have h2 : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x) := he x
    have h2inv : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.symm.hom.app x) := by
      let φ : (Pseudofunctor.CoGrothendieck.map f.left ⋙
            sliceExtensionTotalComparison H).obj x ≅
          (sliceExtensionTotalComparison F ⋙
            Pseudofunctor.CoGrothendieck.map α).obj x :=
        { hom := e.hom.app x
          inv := e.inv.app x
          hom_inv_id := e.hom_inv_id_app x
          inv_hom_id := e.inv_hom_id_app x }
      have hφ : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F).obj x).base) φ.hom := h2
      haveI := hφ
      have hi := IsHomLift.lift_id_inv
        (p := Pseudofunctor.CoGrothendieck.forget H)
        ((sliceExtensionTotalComparison F).obj x).base φ
      exact hi
    have hκ : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (κ.hom.app x) := by
      haveI : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (eg.hom.app x) := h1
      haveI : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.symm.hom.app x) := h2inv
      have hcomp := IsHomLift.comp_of_lift_id
        (p := Pseudofunctor.CoGrothendieck.forget H)
        ((sliceExtensionTotalComparison F).obj x).base
        (eg.hom.app x) (e.symm.hom.app x)
      change (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base)
        (eg.hom.app x ≫ e.symm.hom.app x)
      exact hcomp
    exact qlift_over (κ.hom.app x)
      (Y := ((sliceExtensionTotalComparison F).obj x).base) (T := x.base) x.fiber.2 hκ
  rcases qcore hFG hHG hFS hHS
    (StackOver.ofSliceMap hFG hHG hFS hHS α).left f.left κ hv with ⟨θ, -⟩
  exact ⟨θ⟩

end HodgeAtoms.Stack
