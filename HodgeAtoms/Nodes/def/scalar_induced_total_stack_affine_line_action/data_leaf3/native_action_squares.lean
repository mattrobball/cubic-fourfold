module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_domain_over
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_over_base
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_app_lift
import TauCeti.CategoryTheory.EqToHom
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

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
set_option hygiene false in
local notation "S₀γ" => scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L
local notation "γq" => costructuredArrowOverMap (map γ)
  (by simp only [← map_comp_eq]; rw [(nativeScalarAction_over L).1]) q
local notation "γs" => costructuredArrowOverMap (map S₀γ)
  (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q
local notation "γr" => map ((res q).whiskerLeft S₀γ)
local notation "cE" => costructuredArrowOverMap (totalStackComparison P)
  (totalStackComparison_over P) q
local notation "cD" => costructuredArrowOverMap (scalarDomainComparison (R := R) (P := P))
  (scalarDomainComparison_over (R := R) (P := P)) q
local notation "jE" => sliceTotalComparison P q
local notation "jD" => sliceTotalComparison (S) q

set_option backward.isDefEq.respectTransparency false in
private theorem scalarDomainComparison_map_factor {a b : (D).CoGrothendieck} (m : a ⟶ b) :
    (scalarDomainComparison).map m =
      (coGrothendieckPrecomp (ι X a.base) S).map
          (scalarActionDomainMap a.base m.fiber) ≫
        cartesianLift (F := S) (scalarDomainComparisonObj b).fiber
          (cartesianLift (F := X) b.fiber.snd.base m.base) := by
  have hσfaith : ∀ a, ((scalarProdSnd O P).app a).toFunctor.Faithful := by
    intro a
    constructor
    intro x y f g h
    exact CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) h
  have hfaith : (map (scalarProdSnd O P)).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map
      (scalarProdSnd O P) hσfaith
  have hnatσ : ∀ {A B : X.CoGrothendieck} (f : A ⟶ B) (y : (S).obj ⟨op B⟩),
      ((scalarProdSnd O P).naturality f.op.toLoc).hom.toNatTrans.app y = 𝟙 _ := by
    intro A B f y; rfl
  have hnatPrE : ((prE).naturality m.base.op.toLoc).hom.toNatTrans.app b.fiber = 𝟙 _ := by
    rfl
  have hProjLHS : (map (scalarProdSnd O P)).map (scalarDomainComparison.map m) =
      (totalStackComparison P).map ((map prE).map m) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [Pseudofunctor.CoGrothendieck.map_map_fiber, hnatσ]
    rfl
  have hProjLift : ∀ {T' R' : X.CoGrothendieck} (z : (S).obj ⟨op T'⟩) (u : R' ⟶ T'),
      (map (scalarProdSnd O P)).map (cartesianLift (F := S) z u) =
        cartesianLift (F := P) z.2 u := by
    intro T' R' z u
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [hnatσ]
    rfl
  have hProjPrecomp : (map (scalarProdSnd O P)).map
        ((coGrothendieckPrecomp (ι X a.base) S).map
          (scalarActionDomainMap a.base m.fiber)) =
      (coGrothendieckPrecomp (ι X a.base) P).map m.fiber.snd := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [Pseudofunctor.CoGrothendieck.map_map_fiber, hnatσ,
      coGrothendieckPrecomp_map_fiber, scalarActionDomainMap]
    rfl
  have hFiberId : ((map prE).map m).fiber = m.fiber.snd := by
    rw [Pseudofunctor.CoGrothendieck.map_map_fiber, hnatPrE]
    erw [CategoryTheory.Category.comp_id]
    rfl
  apply (map (scalarProdSnd O P)).map_injective
  rw [hProjLHS, totalStackComparison_factor P ((map prE).map m),
    CategoryTheory.Functor.map_comp, hProjLift, hProjPrecomp, hFiberId]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarActionApp_map_precomp {T : C} {a b : (D).obj ⟨op T⟩} (u : a ⟶ b) :
    (coGrothendieckPrecomp (ι X T) P).map ((nativeScalarActionApp L T).map u) =
      (map S₀γ).map ((coGrothendieckPrecomp (ι X T) S).map
        (scalarActionDomainMap T u)) := by
  exact rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarAction_comp_totalStackComparison :
    (map γ) ⋙ totalStackComparison P = scalarDomainComparison ⋙ map S₀γ := by
  refine CategoryTheory.Functor.hext (fun a => rfl) ?_
  intro a b m
  refine heq_of_eq ?_
  show (totalStackComparison P).map ((map γ).map m) =
    (map S₀γ).map (scalarDomainComparison.map m)
  have hfiber : ((map γ).map m).fiber =
      (nativeScalarActionApp L a.base).map m.fiber ≫
        (nativeScalarRestrictionApp L m.base b.fiber).hom := rfl
  erw [totalStackComparison_factor, hfiber, CategoryTheory.Functor.map_comp,
    CategoryTheory.Category.assoc, nativeScalarRestrictionApp_lift,
    nativeScalarActionApp_map_precomp, ← CategoryTheory.Functor.map_comp]
  congr 1
  exact (scalarDomainComparison_map_factor m).symm

set_option backward.isDefEq.respectTransparency false in
private theorem slice_map_whiskerLeft {x y : ((res q).comp S).CoGrothendieck} (f : x ⟶ y) :
    (coGrothendieckPrecomp (Over.forget q) P).map ((map ((res q).whiskerLeft S₀γ)).map f) =
      (map S₀γ).map ((coGrothendieckPrecomp (Over.forget q) S).map f) := by
  exact rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarActionMarkedSquare : γq ⋙ cE = cD ⋙ γs := by
  have h_obj : ∀ x, (γq ⋙ cE).obj x = (cD ⋙ γs).obj x := by
    intro x
    have hl : ((γq ⋙ cE).obj x).left = ((cD ⋙ γs).obj x).left := by
      simp only [costructuredArrowOverMap_def, CategoryTheory.Functor.comp_obj, CategoryTheory.CostructuredArrow.map₂_obj_left]
      rfl
    refine CostructuredArrow.obj_ext _ _ hl ?_
    have ebase : ∀ {u v : P.CoGrothendieck} (h : u = v),
        (eqToHom h : u ⟶ v).base =
          eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
      intro u v h; cases h; rfl
    simp only [Pseudofunctor.CoGrothendieck.forget_map, ebase,
      costructuredArrowOverMap_obj_hom, CategoryTheory.Functor.comp_obj, CategoryTheory.eqToHom_app,
      CategoryTheory.Functor.id_map, CategoryTheory.NatTrans.id_app,
      CategoryTheory.eqToHom_trans, CategoryTheory.Category.assoc]
    simp only [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans_assoc]
  refine CategoryTheory.Functor.hext h_obj ?_
  intro x y f
  apply costructuredArrow_hom_heq (h_obj x) (h_obj y)
  have hγ : (map γ) ⋙ πE = πD := by
    simp only [← map_comp_eq]; rw [(nativeScalarAction_over L).1]
  have h1 := (costructuredArrowOverMap_map_left (totalStackComparison P)
      (totalStackComparison_over P) q ((γq).map f)).trans
    ((totalStackComparison P).map_heq
      (costructuredArrowOverMap_obj_left (map γ) hγ q x)
      (costructuredArrowOverMap_obj_left (map γ) hγ q y)
      (costructuredArrowOverMap_map_left (map γ) hγ q f))
  have h2 := (costructuredArrowOverMap_map_left (map S₀γ)
      (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q ((cD).map f)).trans
    ((map S₀γ).map_heq
      (costructuredArrowOverMap_obj_left scalarDomainComparison
        (scalarDomainComparison_over (R := R) (P := P)) q x)
      (costructuredArrowOverMap_obj_left scalarDomainComparison
        (scalarDomainComparison_over (R := R) (P := P)) q y)
      (costructuredArrowOverMap_map_left scalarDomainComparison
        (scalarDomainComparison_over (R := R) (P := P)) q f))
  have hA : (totalStackComparison P).map ((map γ).map f.left) =
      (map S₀γ).map (scalarDomainComparison.map f.left) := by
    have hc := CategoryTheory.Functor.congr_hom
      (nativeScalarAction_comp_totalStackComparison L) f.left
    have hx : CategoryTheory.Functor.congr_obj
        (nativeScalarAction_comp_totalStackComparison L) x.left = rfl :=
      Subsingleton.elim _ _
    have hy : CategoryTheory.Functor.congr_obj
        (nativeScalarAction_comp_totalStackComparison L) y.left = rfl :=
      Subsingleton.elim _ _
    rw [hx, hy] at hc
    simpa using hc
  exact h1.trans ((heq_of_eq hA).trans h2.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem scalarRestrictedSliceActionSquare : γr ⋙ jE = jD ⋙ γs := by
  have h_obj : ∀ x, (γr ⋙ jE).obj x = (jD ⋙ γs).obj x := by
    intro x
    have hl : ((γr ⋙ jE).obj x).left = ((jD ⋙ γs).obj x).left := by
      simp only [costructuredArrowOverMap_def, CategoryTheory.Functor.comp_obj, CategoryTheory.CostructuredArrow.map₂_obj_left]
      rfl
    refine CostructuredArrow.obj_ext _ _ hl ?_
    have ebase : ∀ {u v : P.CoGrothendieck} (h : u = v),
        (eqToHom h : u ⟶ v).base =
          eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
      intro u v h; cases h; rfl
    simp only [Pseudofunctor.CoGrothendieck.forget_map, ebase,
      costructuredArrowOverMap_obj_hom, CategoryTheory.Functor.comp_obj, CategoryTheory.eqToHom_app,
      CategoryTheory.Functor.id_map, CategoryTheory.NatTrans.id_app,
      CategoryTheory.eqToHom_trans, CategoryTheory.Category.assoc,
      sliceTotalComparison_obj_hom, Pseudofunctor.CoGrothendieck.map_obj_base]
    simp only [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans_assoc]
    erw [CategoryTheory.Category.comp_id]
    have hhom : ((map ((res q).whiskerLeft S₀γ)).obj x).base.hom = x.base.hom := by
      have hbase := Pseudofunctor.CoGrothendieck.map_obj_base
        ((res q).whiskerLeft S₀γ) x
      cases hbase
      rfl
    erw [hhom, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp]
  refine CategoryTheory.Functor.hext h_obj ?_
  intro x y f
  apply costructuredArrow_hom_heq (h_obj x) (h_obj y)
  have hx : ((jD).obj x).left = (coGrothendieckPrecomp (Over.forget q) S).obj x := rfl
  have hy : ((jD).obj y).left = (coGrothendieckPrecomp (Over.forget q) S).obj y := rfl
  have h1 := sliceTotalComparison_map_left P q ((γr).map f)
  have h2 := (costructuredArrowOverMap_map_left (map S₀γ)
      (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q ((jD).map f)).trans
    ((map S₀γ).map_heq hx hy (heq_of_eq (sliceTotalComparison_map_left S q f)))
  have hcore : (coGrothendieckPrecomp (Over.forget q) P).map ((γr).map f) =
      (map S₀γ).map ((coGrothendieckPrecomp (Over.forget q) S).map f) :=
    slice_map_whiskerLeft L q f
  exact (heq_of_eq h1).trans ((heq_of_eq hcore).trans h2.symm)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_action_squares"]
theorem nativeScalarSliceAction_squares :
    γq ⋙ cE = cD ⋙ γs ∧ γr ⋙ jE = jD ⋙ γs := by
  exact ⟨nativeScalarActionMarkedSquare L q, scalarRestrictedSliceActionSquare L q⟩

set_option backward.isDefEq.respectTransparency false in
/-- On arrows the native action becomes the site action after flattening the two
Grothendieck constructions. Both composites agree on objects by definition. -/
theorem normalNativeActionMap {a b : (D).CoGrothendieck} (f : a ⟶ b) :
    (totalStackComparison P).map ((map γ).map f) =
      (map S₀γ).map (scalarDomainComparison.map f) := by
  have aux : ∀ (U V : (D).CoGrothendieck ⥤ P.CoGrothendieck),
      U = V → HEq (U.map f) (V.map f) := by
    rintro U _ rfl
    rfl
  exact eq_of_heq (aux _ _ (nativeScalarAction_comp_totalStackComparison L))

end HodgeAtoms.Stack
