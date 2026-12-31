module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_beta.api

/-! Pasting identities at one object, for arbitrary functors and arbitrary squares of
pseudofunctor maps. A concrete use is one application. -/

public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)

section ids
universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄
variable {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    {F : Type u₃} [Category.{v₃} F] {F' : Type u₄} [Category.{v₄} F']
    {q : E' ⥤ E} {T : E ⥤ F} {S : E' ⥤ F'} {q' : F' ⥤ F}

theorem squareIdentity_eq (τ : q ⋙ T ≅ S ⋙ q') {s : E'} {z : E} {s' : F'} (h : S.obj s = s')
    {f : z ⟶ q.obj s} {e : T.obj z ⟶ q'.obj s'} (hz : z = q.obj s) (hf : f ≍ 𝟙 z)
    (hg : τ.hom.app s ≍ 𝟙 (T.obj (q.obj s))) (he : e ≍ 𝟙 (T.obj z)) :
    T.map f ≫ τ.hom.app s ≫ q'.map (eqToIso h).hom = e := by
  subst h hz
  obtain rfl := eq_of_heq hf
  have r := eq_of_heq (hg.trans he.symm)
  simpa using r
end ids

section mapSquare
variable {X : Type*} [Category* X]
    {A B C D E : Pseudofunctor (LocallyDiscrete Xᵒᵖ) Cat.{1, 2}}
    (b : A ⟶ B) (a : B ⟶ D) (d : A ⟶ C) (c : C ⟶ D) {e e' : b ≫ a ≅ d ≫ c}

theorem mapSquareUnit_eq {α : map b ⋙ map a ≅ map d ⋙ map c}
    (hα : α = eqToIso (map_comp_eq b a).symm ≪≫ coGrothendieckMapIso e ≪≫
      eqToIso (map_comp_eq d c))
    (he : e = e') {s : A.CoGrothendieck} {z : B.CoGrothendieck}
    {s' : C.CoGrothendieck} (h : (map d).obj s = s') {f : z ⟶ (map b).obj s}
    {t : (map a).obj z ⟶ (map c).obj s'}
    (p : (map a).map f ≫ (coGrothendieckMapIso e').hom.app s ≍ t) :
    (map a).map f ≫ α.hom.app s ≫ (map c).map (eqToIso h).hom = t := by
  subst h hα
  rw [normalPostMapIsoApp b a d c e e' he, eqToIso_refl, Iso.refl_hom]
  exact (congrArg (fun x => (map a).map f ≫ (coGrothendieckMapIso e').hom.app s ≫ x)
    ((map c).map_id _)).trans
    ((congrArg (fun x => (map a).map f ≫ x) (Category.comp_id _)).trans (eq_of_heq p))

theorem mapPrefix_app (j : E ⟶ B) (j' : E ⟶ D) {l l' : j ≫ a ≅ j'} (hl : l = l')
    (r : E.CoGrothendieck) :
    (eqToIso (map_comp_eq j a).symm ≪≫ coGrothendieckMapIso l).hom.app r =
      (coGrothendieckMapIso l').hom.app r := by
  subst hl
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [eqToHom_refl, Category.id_comp]

theorem mapSquareZero_eq {α : map b ⋙ map a ≅ map d ⋙ map c}
    (hα : α = eqToIso (map_comp_eq b a).symm ≪≫ coGrothendieckMapIso e ≪≫
      eqToIso (map_comp_eq d c))
    (he : e = e') {j : E ⟶ B} {j' : E ⟶ D} {l l' : j ≫ a ≅ j'}
    {γ : map j ⋙ map a ≅ map j'}
    (hγ : γ = eqToIso (map_comp_eq j a).symm ≪≫ coGrothendieckMapIso l)
    (hl : l = l') {P : B.CoGrothendieck ⥤ E.CoGrothendieck}
    {P' : D.CoGrothendieck ⥤ E.CoGrothendieck} (ho : map a ⋙ P' = P)
    {ϖ : P ≅ map a ⋙ P'} (hϖ : ϖ = eqToIso ho.symm)
    {s : A.CoGrothendieck} {z : B.CoGrothendieck}
    {s' : C.CoGrothendieck} (h : (map d).obj s = s')
    {f : (map b).obj s ⟶ (map j).obj (P.obj z)}
    {t : (map c).obj s' ⟶ (map j').obj (P'.obj ((map a).obj z))}
    {t₀ : (map c).obj ((map d).obj s) ⟶ (map j').obj (P.obj z)} (ht : t₀ ≍ t)
    (p : (map a).map f ≫ (coGrothendieckMapIso l').hom.app (P.obj z) =
      (coGrothendieckMapIso e').hom.app s ≫ t₀) :
    (map a).map f ≫ γ.hom.app (P.obj z) ≫ (map j').map (ϖ.hom.app z) =
      α.hom.app s ≫ (map c).map (eqToIso h).hom ≫ t := by
  subst h ho hα hγ hϖ
  obtain rfl := eq_of_heq ht
  rw [normalPostMapIsoApp b a d c e e' he, mapPrefix_app a j j' hl, eqToIso_refl, eqToIso_refl,
    Iso.refl_hom, Iso.refl_hom]
  refine Eq.trans ?_ (p.trans ?_)
  · exact congrArg (fun x => (map a).map f ≫ x) ((congrArg
      (fun x => (coGrothendieckMapIso l').hom.app _ ≫ x)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  · exact congrArg (fun x => (coGrothendieckMapIso e').hom.app s ≫ x)
      ((congrArg (fun x => x ≫ t₀) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.id_comp _)).symm
end mapSquare

end HodgeAtoms.Stack
