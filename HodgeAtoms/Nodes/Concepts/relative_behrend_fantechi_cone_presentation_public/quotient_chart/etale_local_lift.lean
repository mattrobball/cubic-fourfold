module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts

/-! # Lifts over affine schemes glue to a lift over an étale cover -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : W ⟶ Z` be a map of stacks and `a : h_U ⟶ Z` a point. If the pullbacks of `a` to affine
schemes lift to `W` up to isomorphism, then the pullback of `a` to some étale cover of `U` does. -/
theorem exists_etale_lift_of_affine_lifts {W Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom W Z) (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) Z)
    (hloc : ∀ (V : Scheme.{u}) (j : V ⟶ U), IsAffine V →
      ∃ σ : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor,
        Nonempty ((Pseudofunctor.CoGrothendieck.map f).obj σ ≅
          (Pseudofunctor.CoGrothendieck.map a).obj
            ⟨V, show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨j⟩⟩⟩)) :
    ∃ (U' : Scheme.{u}) (e : U' ⟶ U) (σ : W.toSchPseudofunctor.obj ⟨op U'⟩),
      Etale e ∧ Surjective e ∧ Nonempty ((f.app ⟨op U'⟩).toFunctor.obj σ ≅
        (a.app ⟨op U'⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨e⟩⟩)) := by
  let 𝒰 := U.affineCover
  have hfib : ∀ i : 𝒰.I₀, ∃ s : W.toSchPseudofunctor.obj ⟨op (𝒰.X i)⟩,
      Nonempty ((f.app ⟨op (𝒰.X i)⟩).toFunctor.obj s ≅ (a.app ⟨op (𝒰.X i)⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (𝒰.X i ⟶ U)) from ⟨⟨𝒰.f i⟩⟩)) := by
    intro i
    obtain ⟨σ, ⟨θ⟩⟩ := hloc (𝒰.X i) (𝒰.f i) inferInstance
    let t : σ.base ≅ 𝒰.X i := (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).mapIso θ
    let σ₂ : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor :=
      ⟨𝒰.X i, (W.toSchPseudofunctor.map t.inv.op.toLoc).toFunctor.obj σ.fiber⟩
    let m : σ₂ ⟶ σ := ⟨t.inv, 𝟙 _⟩
    exact ⟨σ₂.fiber, totalCategory_nonempty_iso_of_base_eq_id (fun S => Z.isGroupoid S.unop)
      ((Pseudofunctor.CoGrothendieck.map f).map m ≫ θ.hom) t.inv_hom_id⟩
  choose s hs using hfib
  let PS : StackInGroupoids.{u} := twoFibreProductStack f a
  let x (i : 𝒰.I₀) : PS.toSchPseudofunctor.obj ⟨op (𝒰.X i)⟩ :=
    show CategoricalPullback (f.app ⟨op (𝒰.X i)⟩).toFunctor (a.app ⟨op (𝒰.X i)⟩).toFunctor from
      ⟨s i, show ULift.{u + 1} (Discrete (𝒰.X i ⟶ U)) from ⟨⟨𝒰.f i⟩⟩, (hs i).some⟩
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack PS 𝒰.X x
  let U' : Scheme.{u} := ∐ 𝒰.X
  let c₀ : CategoricalPullback (f.app ⟨op U'⟩).toFunctor (a.app ⟨op U'⟩).toFunctor := x₀
  let e : U' ⟶ U := pt (yoneda.obj U) (T := U') c₀.snd
  have he : ∀ i, Sigma.ι 𝒰.X i ≫ e = 𝒰.f i := by
    intro i
    obtain ⟨φ⟩ := hx₀ i
    let c₁ : CategoricalPullback (f.app ⟨op (𝒰.X i)⟩).toFunctor (a.app ⟨op (𝒰.X i)⟩).toFunctor :=
      (PS.toSchPseudofunctor.map (Sigma.ι 𝒰.X i).op.toLoc).toFunctor.obj x₀
    let c₂ : CategoricalPullback (f.app ⟨op (𝒰.X i)⟩).toFunctor (a.app ⟨op (𝒰.X i)⟩).toFunctor :=
      x i
    let ψ : c₁ ⟶ c₂ := φ.hom
    exact hom_eq (yoneda.obj U) ψ.snd
  have hdesc : e = Sigma.desc 𝒰.f := Sigma.hom_ext _ _ fun i => by rw [he, Sigma.ι_comp_desc]
  refine ⟨U', e, c₀.fst, ?_, ⟨fun u => ?_⟩, ⟨c₀.iso⟩⟩
  · rw [hdesc]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i => inferInstance
  · obtain ⟨v, hv⟩ := 𝒰.covers u
    refine ⟨(Sigma.ι 𝒰.X (𝒰.idx u)) v, ?_⟩
    rw [← Scheme.Hom.comp_apply, he]
    exact hv

end HodgeAtoms.Stack
