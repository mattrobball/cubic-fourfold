module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)

set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

set_option backward.isDefEq.respectTransparency false in
theorem normalPostFibreSquare {Base : Scheme.{0}}
    {A B C D E : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D)
    (e : b ≫ a ≅ d ≫ c) (j : E ⟶ B) (j' : E ⟶ D) (l : j ≫ a ≅ j')
    (S : B ⟶ A) (P : B ⟶ E) (z : B.CoGrothendieck)
    {f : (b.app ⟨op z.base⟩).toFunctor.obj ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶ (j.app ⟨op z.base⟩).toFunctor.obj ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber)}
    {g : ((d ≫ c).app ⟨op z.base⟩).toFunctor.obj ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶ (j'.app ⟨op z.base⟩).toFunctor.obj ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber)}
    {F : (map b).obj ((map S).obj z) ⟶ (map j).obj ((map P).obj z)}
    {G : (map (d ≫ c)).obj ((map S).obj z) ⟶ (map j').obj ((map P).obj z)}
    (sq : (a.app ⟨op z.base⟩).toFunctor.map f ≫ (l.hom.as.app ⟨op z.base⟩).toNatTrans.app ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber) =
      (e.hom.as.app ⟨op z.base⟩).toNatTrans.app ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≫ g)
    (hf : F = (ι B z.base).map f) (hg : G = (ι D z.base).map g) :
    (map a).map F ≫ (coGrothendieckMapIso l).hom.app ((map P).obj z) =
      (coGrothendieckMapIso e).hom.app ((map S).obj z) ≫ G := by
  rw [hf, hg, cgMap_ι_map, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  have q := (ι D z.base).congr_map sq
  simp only [Functor.map_comp] at q
  exact q

theorem totalInclusion_map_heq {Base : Scheme.{0}}
    (D : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}) (U : Over Base)
    {x x' y y' : D.obj ⟨op U⟩} (hx : x = x') (hy : y = y')
    {g : x ⟶ y} {g' : x' ⟶ y'} (hg : g ≍ g') : (ι D U).map g ≍ (ι D U).map g' := by
  subst hx hy
  obtain rfl := eq_of_heq hg
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem mapSquareZero_fibre {Base : Scheme.{0}}
    {A B C D E : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D) {e e' : b ≫ a ≅ d ≫ c}
    {α : map b ⋙ map a ≅ map d ⋙ map c}
    (hα : α = eqToIso (map_comp_eq b a).symm ≪≫ coGrothendieckMapIso e ≪≫
      eqToIso (map_comp_eq d c))
    (he : e = e') {j : E ⟶ B} {j' : E ⟶ D} {l l' : j ≫ a ≅ j'}
    {γ : map j ⋙ map a ≅ map j'}
    (hγ : γ = eqToIso (map_comp_eq j a).symm ≪≫ coGrothendieckMapIso l)
    (hl : l = l') (S : B ⟶ A) (P : B ⟶ E)
    {P' : D.CoGrothendieck ⥤ E.CoGrothendieck} (ho : map a ⋙ P' = map P)
    {ϖ : map P ≅ map a ⋙ P'} (hϖ : ϖ = eqToIso ho.symm)
    {z : B.CoGrothendieck} {s' : C.CoGrothendieck}
    (h : (map d).obj ((map S).obj z) = s')
    {f : (map b).obj ((map S).obj z) ⟶ (map j).obj ((map P).obj z)}
    {t : (map c).obj s' ⟶ (map j').obj (P'.obj ((map a).obj z))}
    {f₀ : (b.app ⟨op z.base⟩).toFunctor.obj ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶
      (j.app ⟨op z.base⟩).toFunctor.obj ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber)}
    {g₀ : ((d ≫ c).app ⟨op z.base⟩).toFunctor.obj ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶
      (j'.app ⟨op z.base⟩).toFunctor.obj ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber)}
    (sq : (a.app ⟨op z.base⟩).toFunctor.map f₀ ≫
        (l'.hom.as.app ⟨op z.base⟩).toNatTrans.app ((P.app ⟨op z.base⟩).toFunctor.obj z.fiber) =
      (e'.hom.as.app ⟨op z.base⟩).toNatTrans.app
        ((S.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≫ g₀)
    (hf : f = (ι B z.base).map f₀) (ht : (ι D z.base).map g₀ ≍ t) :
    (map a).map f ≫ γ.hom.app ((map P).obj z) ≫ (map j').map (ϖ.hom.app z) =
      α.hom.app ((map S).obj z) ≫ (map c).map (eqToIso h).hom ≫ t :=
  mapSquareZero_eq b a d c hα he hγ hl ho hϖ h (t₀ := (ι D z.base).map g₀) ht
    (normalPostFibreSquare b a d c e' j j' l' S P z sq hf rfl)

end HodgeAtoms.Stack
