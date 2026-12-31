module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.composite_cells
public import HodgeAtoms.Nodes.Concepts.good_pair_torsor_classification_cone
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map mapCompIso)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Use the given marked comparison and classifying cone to identify the torsor on the mixed stage. -/
theorem mixedTorsorConeOfMarking {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    {Q Z : SchPseudofunctor.{u}} {B : Over S}
    (q : Q ⟶ sliceExtension H) (b : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension H)
    (c : Z ⟶ Q) (rB : Z ⟶ (schemeStack B.left).toSchPseudofunctor)
    (cell : c ≫ q ≅ rB ≫ b)
    (R : Q.CoGrothendieck ⥤ H.CoGrothendieck) (t : H.obj ⟨op B⟩) :
    let J := sliceExtensionTotalComparison H
    let U : H.CoGrothendieck := ⟨B,t⟩
    ∀ (i : map q ⋙ J ≅ R)
      (_ : ∀ x, ∃ h, (totalProj H).map (i.hom.app x) = eqToHom h)
      (d : map b ⋙ J ⟶ (Functor.const _).obj U)
      (_ : ∀ y, (d.app y).base.left = eqToHom ((map b).obj y).fiber.2 ≫ y.fiber.down.as),
    ∃ ρ : map c ⋙ R ⟶ (Functor.const _).obj U, (∀ x,
      (totalProj H).IsHomLift (show x.base ⟶ B.left from ((map rB).obj x).fiber.down.as) (ρ.app x)) ∧
      ∀ x, ρ.app x = i.inv.app ((map c).obj x) ≫ J.map (totalModificationComponent cell x).hom ≫
        d.app ((map rB).obj x) := by
  intro J U i hi d hd
  let j := NatIso.ofComponents (totalModificationComponent cell)
    (fun f => totalModificationComponent_naturality cell f)
  let θ := (mapCompIso c q).symm ≪≫ j ≪≫ mapCompIso rB b
  let e := Functor.isoWhiskerLeft (map c) i.symm ≪≫ Functor.isoWhiskerRight θ J
  let ρ := e.hom ≫ Functor.whiskerLeft (map rB) d
  refine ⟨ρ, ?_, ?_⟩
  · intro x
    let y := (map c).obj x
    let z := (map rB).obj x
    have hleft : (totalProj H).IsHomLift (𝟙 x.base) (i.app y).hom := by
      apply IsHomLift.of_fac' (totalProj H) _ _ ((map q).obj y).fiber.2 (by obtain ⟨h, _⟩ := hi y; exact h.symm.trans ((map q).obj y).fiber.2)
      obtain ⟨h, hh⟩ := hi y
      have aux {A B C : Scheme.{u}} (g : A = B) (k : A = C) (l : C = B) :
          eqToHom g = eqToHom k ≫ 𝟙 C ≫ eqToHom l := by simp
      exact hh.trans (aux h ((map q).obj y).fiber.2 _)
    have left : (totalProj H).IsHomLift (𝟙 x.base) (i.inv.app y) := IsHomLift.lift_id_inv (totalProj H) x.base (i.app y)
    let a := θ.hom.app x
    have base : a.base = 𝟙 x.base := by
      change 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
      simp
    have hfiber : (totalProj H).IsHomLift (𝟙 x.base) a.fiber.1 := a.fiber.2
    have right : (totalProj H).IsHomLift (𝟙 x.base) (J.map a) := by
      rw [← base]
      exact IsHomLift.comp_lift_id_left (totalProj H) a.base _ a.fiber.1
    have hc : (totalProj H).IsHomLift z.fiber.down.as (d.app z) := by
      apply IsHomLift.of_fac' (totalProj H) _ _ ((map b).obj z).fiber.2 rfl
      change (d.app z).base.left = _
      rw [hd]
      simp
    have he : (totalProj H).IsHomLift (𝟙 x.base) (e.hom.app x) := IsHomLift.comp_of_lift_id (totalProj H) x.base (i.inv.app y) (J.map a)
    have hez : (totalProj H).IsHomLift (𝟙 (unop (op z.base))) (e.hom.app x) := he
    exact IsHomLift.comp_lift_id_left (totalProj H) z.fiber.down.as (d.app z) (e.hom.app x)
  · intro x
    have hθ : θ.hom.app x = (totalModificationComponent cell x).hom := by
      simp only [θ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        coGrothendieck_mapCompIso_hom_app, coGrothendieck_mapCompIso_inv_app]
      exact (Category.id_comp _).trans (Category.comp_id (j.hom.app x))
    change (i.inv.app ((map c).obj x) ≫ J.map (θ.hom.app x)) ≫ d.app ((map rB).obj x) = _
    rw [hθ, Category.assoc]
end HodgeAtoms.Stack
