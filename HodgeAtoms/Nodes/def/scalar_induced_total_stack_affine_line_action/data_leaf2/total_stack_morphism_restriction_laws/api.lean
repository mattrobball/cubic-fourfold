module
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift

import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι cartesianLift map)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp ι_faithful)

namespace HodgeAtoms.Stack

universe vc uc v u

/-- The forward arrow of a modification in the Grothendieck construction. -/
theorem totalModificationComponent_hom {D : Type uc} [Category.{vc} D]
    {P Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{v, u}} {α β : P ⟶ Q} (σ : α ≅ β) (e : P.CoGrothendieck) :
    (totalModificationComponent σ e).hom =
      (ι Q e.base).map ((σ.hom.as.app ⟨op e.base⟩).toNatTrans.app e.fiber) := by
  simp only [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom,
    Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}

/-- The total projection takes the base arrow. -/
theorem totalStackProj_app_map (T : LocallyDiscrete Cᵒᵖ) {e e' : (totalStack P).obj T}
    (k : e ⟶ e') : ((totalStackProj P).app T).toFunctor.map k = k.base := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Including a vertical arrow at a test into the whole Grothendieck category
is the same as including it directly at the corresponding point. -/
theorem totalStackJHom_ι (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (T : C) (x : X.obj ⟨op T⟩) {p q : P.obj ⟨op ((ι X T).obj x)⟩} (k : p ⟶ q) :
    (forgetComp P (ι X T)).map ((ι ((ι X T).op.toPseudofunctor.comp P) x).map k) =
      (ι P ((ι X T).obj x)).map k := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_id x) ?_
  rw [totalStackJHom_fiber]
  dsimp only [Pseudofunctor.CoGrothendieck.ι]
  simp [Pseudofunctor.comp_mapId, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app, Category.assoc]
  rfl

variable (α : P ⟶ Q)

/-- Realization of the induced map on one test in the full Grothendieck category. -/
theorem totalStackMorphism_app_map (T : C) {e e' : (totalStack P).obj ⟨op T⟩}
    (k : e ⟶ e') :
    (forgetComp Q (ι X T)).map (((totalStackMorphism α).app ⟨op T⟩).toFunctor.map k) =
      (map α).map ((forgetComp P (ι X T)).map k) := by
  rfl

/-- The comparison followed by the cartesian lift is the image of the lift. -/
theorem totalStackMorphism_naturality_app {T U : C} (f : U ⟶ T) (e : (totalStack P).obj ⟨op T⟩) :
    (forgetComp Q (ι X U)).map (((totalStackMorphism α).naturality f.op.toLoc).hom.toNatTrans.app e) ≫
      cartesianLift (F := Q) ((((totalStackMorphism α).app ⟨op T⟩).toFunctor.obj e).fiber)
        (cartesianLift (F := X) e.base f) =
    (map α).map (cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base f)) :=
  totalStackMorphism_restriction_app_lift α f e

variable (β : Q ⟶ P)

set_option quotPrecheck false

local notation "A" => totalStackMorphism α
local notation "B" => totalStackMorphism β
local notation "i(" T ", " x ")" => ι ((ι X T).op.toPseudofunctor.comp P) x
local notation "c(" e ", " f ")" =>
  cartesianLift (F := P) (e).fiber (cartesianLift (F := X) (e).base f)

set_option backward.isDefEq.respectTransparency false in
/-- A modification from the identity to a composite induces one between
the corresponding total transformations, with vertical components. -/
theorem totalStackMorphism_isoFromId (σ : 𝟙 P ≅ α ≫ β) :
    ∃ τ : 𝟙 (totalStack P) ≅ A ≫ B,
      ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
        (τ.hom.as.app T).toNatTrans.app e =
          i(T.as.unop, e.base).map
            ((σ.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans.app e.fiber) ∧
        (τ.inv.as.app T).toNatTrans.app e =
          i(T.as.unop, e.base).map
            ((σ.inv.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans.app e.fiber) := by
  have nat {a b : P.CoGrothendieck} (k : a ⟶ b) :
      k ≫ (ι P b.base).map ((σ.hom.as.app ⟨op b.base⟩).toNatTrans.app b.fiber) =
        (ι P a.base).map ((σ.hom.as.app ⟨op a.base⟩).toNatTrans.app a.fiber) ≫
          (map β).map ((map α).map k) := by
    have h := totalModificationComponent_naturality σ k
    rw [totalModificationComponent_hom, totalModificationComponent_hom,
      Pseudofunctor.CoGrothendieck.map_id_map,
      Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq α β) k] at h
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp, Functor.comp_map] using h
  let v (T : C) (e : (totalStack P).obj ⟨op T⟩) :
      e ≅ ((A ≫ B).app ⟨op T⟩).toFunctor.obj e :=
    i(T, e.base).mapIso ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp σ ⟨op ((ι X T).obj e.base)⟩)).app e.fiber)
  have hv (T : C) (e : (totalStack P).obj ⟨op T⟩) :
      (v T e).hom = i(T, e.base).map
        ((σ.hom.as.app ⟨op ((ι X T).obj e.base)⟩).toNatTrans.app e.fiber) ∧
      (v T e).inv = i(T, e.base).map
        ((σ.inv.as.app ⟨op ((ι X T).obj e.base)⟩).toNatTrans.app e.fiber) := by
    simp only [v, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, and_self]
  have jv (T : C) (e : (totalStack P).obj ⟨op T⟩) :
      (forgetComp P (ι X T)).map (v T e).hom =
        (ι P ((ι X T).obj e.base)).map
          ((σ.hom.as.app ⟨op ((ι X T).obj e.base)⟩).toNatTrans.app e.fiber) := by
    rw [(hv T e).1]
    exact totalStackJHom_ι P T e.base ((σ.hom.as.app ⟨op ((ι X T).obj e.base)⟩).toNatTrans.app e.fiber)
  have nv (T : C) {e e' : (totalStack P).obj ⟨op T⟩} (k : e ⟶ e') :
      k ≫ (v T e').hom = (v T e).hom ≫
        ((B).app ⟨op T⟩).toFunctor.map (((A).app ⟨op T⟩).toFunctor.map k) := by
    let _ := ι_faithful (F := X) T
    apply (forgetComp P (ι X T)).map_injective
    erw [(forgetComp P (ι X T)).map_comp, (forgetComp P (ι X T)).map_comp, jv, jv,
      totalStackMorphism_app_map, totalStackMorphism_app_map]
    exact nat ((forgetComp P (ι X T)).map k)
  let app (T : LocallyDiscrete Cᵒᵖ) : (𝟙 (totalStack P) : totalStack P ⟶ totalStack P).app T ≅
      (A ≫ B).app T :=
    Cat.Hom.isoMk (NatIso.ofComponents (v T.as.unop) (fun k => nv T.as.unop k))
  refine ⟨Pseudofunctor.StrongTrans.isoMk app ?_, fun T e => hv T.as.unop e⟩
  intro T U f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext e
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.id_naturality_hom_app, Category.id_comp,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  let g := f.as.unop
  have r : ((totalStack P).map f).toFunctor.map (v T.as.unop e).hom =
      totalStackMapHom P g (v T.as.unop e).hom := by
    exact (Functor.congr_hom (congrArg Cat.Hom.toFunctor
      (totalStack_map_eq_restriction P g)) (v T.as.unop e).hom).trans (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact totalStackMap_map P g _)
  change (v U.as.unop (((totalStack P).map f).toFunctor.obj e)).hom ≫
      ((B).app U).toFunctor.map (((A).naturality f).hom.toNatTrans.app e) ≫
        ((B).naturality f).hom.toNatTrans.app (((A).app T).toFunctor.obj e) =
      ((totalStack P).map f).toFunctor.map (v T.as.unop e).hom
  rw [r]
  apply totalStackJHom_cancel g (((A ≫ B).app T).toFunctor.obj e)
  erw [totalStackJHom_mapHom, (forgetComp P (ι X U.as.unop)).map_comp,
    (forgetComp P (ι X U.as.unop)).map_comp,
    Category.assoc, Category.assoc, totalStackMorphism_naturality_app,
    totalStackMorphism_app_map, ← Functor.map_comp, totalStackMorphism_naturality_app,
    jv]
  erw [jv]
  exact (nat c(e, g)).symm

end HodgeAtoms.Stack
