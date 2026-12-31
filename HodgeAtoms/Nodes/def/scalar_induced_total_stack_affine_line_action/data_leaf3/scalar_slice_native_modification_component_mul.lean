module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modifications_over
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

private theorem costructuredArrowOverMap_comp_obj_eq
    {A : Type*} [Category* A] {B : Type*} [Category* B]
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {pA : A ⥤ D} {pB : B ⥤ D} {pC : C ⥤ D}
    {F₁ : A ⥤ B} {h₁ : F₁ ⋙ pB = pA}
    {F₂ : B ⥤ C} {h₂ : F₂ ⋙ pC = pB}
    {q : D} {y : CostructuredArrow pA q} {z : CostructuredArrow pC q}
    (hleft : F₂.obj (F₁.obj y.left) = z.left)
    (hhom : HEq z.hom y.hom) :
    (costructuredArrowOverMap F₂ h₂ q).obj
      ((CostructuredArrow.map₂ (F := F₁) (G := 𝟭 D)
        (eqToHom (Eq.trans h₁ (Eq.symm (Functor.comp_id pA)))) (𝟙 q)).obj y) = z := by
  rw [costructuredArrowOverMap_def]
  subst h₂
  subst h₁
  cases y with
  | mk yleft yright yhom =>
    cases z with
    | mk zleft zright zhom =>
      cases hleft
      cases eq_of_heq hhom
      refine CostructuredArrow.obj_ext _ _ rfl ?_
      simp [CostructuredArrow.map₂_obj_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem costructuredArrowOverMap_map_left_heq
    {A : Type*} [Category* A] {B : Type*} [Category* B] {C : Type*} [Category* C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C)
    {x y : CostructuredArrow pA q} (φ : x ⟶ y) :
    HEq (((costructuredArrowOverMap F h q).map φ).left) (F.map φ.left) := by
  rw [costructuredArrowOverMap_def]
  exact heq_of_eq (CostructuredArrow.map₂_map_left _ _ _)

universe w vc uc

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

local notation "O" => (forget X).op ⋙ R
local notation "S" => scalarProdPseudofunctor O P

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "πD" => map prE ⋙ πE
local notation "πD₂" => map prD ⋙ πD

variable (q : X.CoGrothendieck)

local notation "res" q => (Over.forget q).op.toPseudofunctor
local notation "E_q" => CostructuredArrow πE q
local notation "D₂_q" => CostructuredArrow πD₂ q
local notation "P_q" => (res q).comp P
local notation "MarkedP" => CostructuredArrow (forget P) q
local notation "ιq" h => ι P_q (Over.mk h)

set_option hygiene false in
local notation "S₀γ" => scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L
local notation "γq" => costructuredArrowOverMap (map γ)
  (by simp only [← map_comp_eq]; rw [(nativeScalarAction_over L).1]) q
local notation "γs" => costructuredArrowOverMap (map S₀γ)
  (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q
local notation "γr" => map ((res q).whiskerLeft S₀γ)
local notation "cE" =>
  (costructuredArrowOverMap (totalStackComparison P) (totalStackComparison_over P) q :
      E_q ⥤ MarkedP)
local notation "cD" => costructuredArrowOverMap (scalarDomainComparison (R := R) (P := P))
  (scalarDomainComparison_over (R := R) (P := P)) q
local notation "jE" => (sliceTotalComparison P q : (P_q).CoGrothendieck ⥤ MarkedP)
local notation "jD" => sliceTotalComparison (S) q

local notation "fOne" => (𝟙 E : E ⟶ E)
local notation "gOne" => scalarSection true ≫ γ
local notation "fZero" => scalarSection false ≫ γ
local notation "gZero" => totalStackProj P ≫ scalarZeroSection L
local notation "fMul" => scalarMultiply ≫ γ
local notation "gMul" => scalarIterate γ ≫ γ

local notation "a₁" => (nativeScalarSliceEndpoints_over L).1
local notation "b₁" => (nativeScalarSliceEndpoints_over L).2.1
local notation "a₀" => (nativeScalarSliceEndpoints_over L).2.2.1
local notation "b₀" => (nativeScalarSliceEndpoints_over L).2.2.2.1
local notation "aₘ" => (nativeScalarSliceEndpoints_over L).2.2.2.2.1
local notation "bₘ" => (nativeScalarSliceEndpoints_over L).2.2.2.2.2
local notation "σ₁" => nativeScalarOne L
local notation "σ₀" => nativeScalarZero L
local notation "σₘ" => nativeScalarMul L

local notation "εq" => scalarSliceModification q σ₁ a₁ b₁
  (nativeScalarSliceModifications_over L q).1
local notation "ζq" => scalarSliceModification q σ₀ a₀ b₀
  (nativeScalarSliceModifications_over L q).2.1
local notation "μq" => scalarSliceModification q σₘ aₘ bₘ
  (nativeScalarSliceModifications_over L q).2.2


local notation "f₁q" => CostructuredArrow.map₂ (F := map fOne) (G := 𝟭 _)
  (eqToHom (Eq.trans a₁ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "g₁q" => CostructuredArrow.map₂ (F := map gOne) (G := 𝟭 _)
  (eqToHom (Eq.trans b₁ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "f₀q" => CostructuredArrow.map₂ (F := map fZero) (G := 𝟭 _)
  (eqToHom (Eq.trans a₀ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "g₀q" => CostructuredArrow.map₂ (F := map gZero) (G := 𝟭 _)
  (eqToHom (Eq.trans b₀ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "fₘq" => CostructuredArrow.map₂ (F := map fMul) (G := 𝟭 _)
  (eqToHom (Eq.trans aₘ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "gₘq" => CostructuredArrow.map₂ (F := map gMul) (G := 𝟭 _)
  (eqToHom (Eq.trans bₘ (Eq.symm (Functor.comp_id _)))) (𝟙 q)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarSliceModificationComponentMul_srcLeft (x : D₂_q) :
    (totalStackComparison P).obj ((map fMul).obj x.left) =
    ((jE).obj ((ιq x.hom).obj
      ((L.scalar ((πD₂).obj x.left)
        (x.left.fiber.fst.1.as * x.left.fiber.snd.fst.1.as)).obj
        x.left.fiber.snd.snd.fiber))).left := by
  apply Pseudofunctor.CoGrothendieck.ext
  · apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · rw [show ((totalStackComparison P).obj ((map fMul).obj x.left)).base.fiber =
            x.left.fiber.snd.snd.base from rfl]
      rfl
  · rw [show ((totalStackComparison P).obj ((map fMul).obj x.left)).fiber =
          (((fMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).fiber from rfl]
    rw [show (((fMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).fiber =
          (L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
            (x.left.fiber.fst.1.as * x.left.fiber.snd.fst.1.as)).obj
            x.left.fiber.snd.snd.fiber from rfl]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarSliceModificationComponentMul_tgtFiber (x : D₂_q) :
    (((gMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).fiber =
      (L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
        x.left.fiber.fst.1.as).obj
        ((L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
          x.left.fiber.snd.fst.1.as).obj x.left.fiber.snd.snd.fiber) := by
  have hsnd :
      (((scalarIterate γ).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).snd.fiber =
        (L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
          x.left.fiber.snd.fst.1.as).obj x.left.fiber.snd.snd.fiber := rfl
  change (L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
      x.left.fiber.fst.1.as).obj
      (((scalarIterate γ).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).snd.fiber = _
  rw [hsnd]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarSliceModificationComponentMul_tgtLeft (x : D₂_q) :
    (totalStackComparison P).obj ((map gMul).obj x.left) =
    ((jE).obj ((ιq x.hom).obj
      ((L.scalar ((πD₂).obj x.left) x.left.fiber.snd.fst.1.as ⋙
        L.scalar ((πD₂).obj x.left) x.left.fiber.fst.1.as).obj
        x.left.fiber.snd.snd.fiber))).left := by
  have hbase :
      (((gMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).base =
        x.left.fiber.snd.snd.base := by
    have hsndBase :
        (((scalarIterate γ).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).snd.base =
          x.left.fiber.snd.snd.base := rfl
    change (((scalarIterate γ).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).snd.base = _
    exact hsndBase
  apply Pseudofunctor.CoGrothendieck.ext
  · apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · rw [show ((totalStackComparison P).obj ((map gMul).obj x.left)).base.fiber =
            (((gMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).base from rfl,
          hbase]
      rfl
  · rw [show ((totalStackComparison P).obj ((map gMul).obj x.left)).fiber =
          (((gMul).app ⟨op x.left.base⟩).toFunctor.obj x.left.fiber).fiber from rfl]
    exact HEq.trans
      (heq_of_eq (nativeScalarSliceModificationComponentMul_tgtFiber L q x))
      (heq_of_eq (show
        (L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
          x.left.fiber.fst.1.as).obj
          ((L.scalar ((ι X x.left.base).obj x.left.fiber.snd.snd.base)
            x.left.fiber.snd.fst.1.as).obj x.left.fiber.snd.snd.fiber) =
          ((jE).obj ((ιq x.hom).obj
            ((L.scalar ((πD₂).obj x.left) x.left.fiber.snd.fst.1.as ⋙
              L.scalar ((πD₂).obj x.left) x.left.fiber.fst.1.as).obj
              x.left.fiber.snd.snd.fiber))).left.fiber from rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackComparison_nativeScalarMul_hom_app
    (T : C) (e : (D₂).obj ⟨op T⟩) :
    HEq ((totalStackComparison P).map ((ι E T).map (((σₘ).hom.as.app ⟨op T⟩).toNatTrans.app e)))
      ((ι P ((ι X T).obj e.snd.snd.base)).map
        ((L.scalarMul ((ι X T).obj e.snd.snd.base) e.fst.1.as e.snd.fst.1.as).hom.app
          e.snd.snd.fiber)) := by
  have h1 := totalStackComparison_ι P T (((σₘ).hom.as.app ⟨op T⟩).toNatTrans.app e)
  have h2 := congrArg (coGrothendieckPrecomp (ι X T) P).map (nativeScalarMul_hom_app L ⟨op T⟩ e)
  have h3 := coGrothendieckPrecomp_ι (ι X T) P e.snd.snd.base
    ((L.scalarMul ((ι X T).obj e.snd.snd.base) e.fst.1.as e.snd.fst.1.as).hom.app
      e.snd.snd.fiber)
  exact heq_of_eq (h1.trans (h2.trans h3))

private theorem nativeScalarSliceModificationComponentMul_sliceLeft (x : D₂_q) :
    (((jE).map ((ιq x.hom).map
      ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
        x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))).left) =
      (ι P ((Over.forget q).obj (Over.mk x.hom))).map
        ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
          x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber) :=
  (sliceTotalComparison_map_left P q ((ιq x.hom).map
    ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
      x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))).trans
    (coGrothendieckPrecomp_ι (Over.forget q) P (Over.mk x.hom)
      ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
        x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))

private theorem nativeScalarSliceModificationComponentMul_mapGen {x : D₂_q}
    {φ : (fₘq).obj x ⟶ (gₘq).obj x}
    (hφ : φ.left = (totalModificationComponent σₘ x.left).hom) :
    HEq ((totalStackComparison P).map φ.left)
      (((jE).map ((ιq x.hom).map
        ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
          x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))).left) := by
  rw [hφ]
  have ht2 := congrArg (totalStackComparison P).map
    (totalModificationComponent_hom (P := D₂) (Q := E) σₘ x.left)
  exact (heq_of_eq ht2).trans
    ((totalStackComparison_nativeScalarMul_hom_app L x.left.base x.left.fiber).trans
      (heq_of_eq (nativeScalarSliceModificationComponentMul_sliceLeft L q x).symm))

@[blueprint "scalar_slice_native_modification_component_mul"]
theorem nativeScalarSliceModificationComponentMul :
    ∀ x : D₂_q, HEq ((cE).map ((μq).hom.app x))
      ((jE).map ((ιq x.hom).map
        ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
          x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))) := by
  intro x
  apply costructuredArrow_hom_heq
  · apply costructuredArrowOverMap_comp_obj_eq
    · exact aₘ
    · exact nativeScalarSliceModificationComponentMul_srcLeft L q x
    · exact heq_of_eq (sliceTotalComparison_obj_hom P q _)
  · apply costructuredArrowOverMap_comp_obj_eq
    · exact bₘ
    · exact nativeScalarSliceModificationComponentMul_tgtLeft L q x
    · exact heq_of_eq (sliceTotalComparison_obj_hom P q _)
  · refine HEq.trans
      (costructuredArrowOverMap_map_left_heq (totalStackComparison P)
        (totalStackComparison_over P) q _) ?_
    with_reducible refine nativeScalarSliceModificationComponentMul_mapGen L q ?_
    with_reducible apply scalarSliceModification_hom_app_left

end HodgeAtoms.Stack
