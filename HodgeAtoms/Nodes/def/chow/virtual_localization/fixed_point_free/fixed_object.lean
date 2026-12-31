module

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.fixed_labels_def.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import TauCeti.CategoryTheory.Grothendieck.Basic

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms.HomotopyFixedFiber

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- A family over the test object with a compatible action by labelled automorphisms
gives a homotopy fixed object with the value of the family at the test object. The two
projection conditions are checked separately on restrictions and on vertical labels. -/
theorem exists_evaluate_of_slice_labelled_aut (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) (U : C)
    (B : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action =
      ((Over.forget U).op ⋙ H).singleObjSection.toFunctor ⋙ fixedLabelsToAction ρ U)
    (σ : ∀ d, ((Over.forget U).op ⋙ H).obj d →* Aut (B.obj d))
    (hσ : ∀ {d e} (f : d ⟶ e) (g : ((Over.forget U).op ⋙ H).obj d),
      (σ d g).asIso.hom ≫ B.map f = B.map f ≫ (σ e (((Over.forget U).op ⋙ H).map f g)).asIso.hom)
    (hlabel : ∀ d (g : ((Over.forget U).op ⋙ H).obj d),
      (Pseudofunctor.Grothendieck.forget A.action).map (σ d g).asIso.hom =
        eqToHom (Functor.congr_obj hB d) ≫ (fixedLabelsToAction ρ U).map
          ((Grothendieck.ι ((Over.forget U).op ⋙ deloopedPresheaf H) d).map
            (X := SingleObj.star (((Over.forget U).op ⋙ H).obj d)) (Y := SingleObj.star (((Over.forget U).op ⋙ H).obj d)) g) ≫
          eqToHom (Functor.congr_obj hB d).symm) :
    ∃ y : HomotopyFixedFiber ρ A U,
      (evaluate ρ A U).obj y = B.obj (op (Over.mk (𝟙 U))) := by
  let L : FixedLabels H U ⥤ A.action.Grothendieck :=
    ((Over.forget U).op ⋙ H).singleObjRepresentation B σ hσ
  suffices hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U by
    refine ⟨mk ρ A U L hL, ?_⟩
    rw [evaluate_eq_inclusion_comp]
    change ((inclusion ρ A U).obj (mk ρ A U L hL)).obj (fixedLabelIdentity H U) = _
    rw [inclusion_obj_mk, fixedLabelIdentity_def]
  refine CategoryTheory.Functor.ext (fun x : FixedLabels H U => Functor.congr_obj hB x.base) ?_
  intro x y f
  let t := ((Over.forget U).op ⋙ H).singleObjFiber f
  let i := (Grothendieck.ι ((Over.forget U).op ⋙ deloopedPresheaf H) y.base).map
    (X := SingleObj.star (((Over.forget U).op ⋙ H).obj y.base)) (Y := SingleObj.star (((Over.forget U).op ⋙ H).obj y.base)) t
  have fac : ((Over.forget U).op ⋙ H).singleObjSection.toFunctor.map f.base ≫ i = f := by
    dsimp only [i, t]
    rw [Functor.singleObjFiber_def]
    exact Grothendieck.ιNatTrans_app_comp_ι_map f
  let P := Pseudofunctor.Grothendieck.forget A.action
  change P.map (B.map f.base ≫ (σ y.base t).asIso.hom) = _
  have hb := Functor.congr_hom hB f.base
  simp only [Functor.comp_map] at hb
  rw [P.map_comp, hb, hlabel]
  let J := fixedLabelsToAction ρ U
  have hf : J.map f =
      J.map (((Over.forget U).op ⋙ H).singleObjSection.toFunctor.map f.base) ≫ J.map i :=
    (congrArg (fun a : x ⟶ y => J.map a) fac.symm).trans (J.map_comp _ _)
  rw [hf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (fun k => eqToHom (Functor.congr_obj hB x.base) ≫ k)
    (Category.assoc (J.map (((Over.forget U).op ⋙ H).singleObjSection.toFunctor.map f.base))
      (J.map i) (eqToHom (Functor.congr_obj hB y.base).symm)).symm

/-- A family over the test object with a compatible action by labelled automorphisms
gives a homotopy fixed object. The two projection conditions are checked separately
on restrictions and on vertical labels. -/
theorem nonempty_of_labelled_aut (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) (U : C)
    (B : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action =
      ((Over.forget U).op ⋙ H).singleObjSection.toFunctor ⋙ fixedLabelsToAction ρ U)
    (σ : ∀ d, ((Over.forget U).op ⋙ H).obj d →* Aut (B.obj d))
    (hσ : ∀ {d e} (f : d ⟶ e) (g : ((Over.forget U).op ⋙ H).obj d),
      (σ d g).asIso.hom ≫ B.map f = B.map f ≫ (σ e (((Over.forget U).op ⋙ H).map f g)).asIso.hom)
    (hlabel : ∀ d (g : ((Over.forget U).op ⋙ H).obj d),
      (Pseudofunctor.Grothendieck.forget A.action).map (σ d g).asIso.hom =
        eqToHom (Functor.congr_obj hB d) ≫ (fixedLabelsToAction ρ U).map
          ((Grothendieck.ι ((Over.forget U).op ⋙ deloopedPresheaf H) d).map
            (X := SingleObj.star (((Over.forget U).op ⋙ H).obj d)) (Y := SingleObj.star (((Over.forget U).op ⋙ H).obj d)) g) ≫
          eqToHom (Functor.congr_obj hB d).symm) :
    Nonempty (HomotopyFixedFiber ρ A U) :=
  let ⟨y, _⟩ := exists_evaluate_of_slice_labelled_aut ρ A U B hB σ hσ hlabel
  ⟨y⟩

end HodgeAtoms.HomotopyFixedFiber
