module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism into a scheme stack from a family of points constant on arrows and natural
under restriction. -/
def schemeStackHomOfPoints {K : StackInGroupoids.{u}} {S : Scheme.{u}}
    (point : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ), K.toSchPseudofunctor.obj V → (V.as.unop ⟶ S))
    (map_eq : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : K.toSchPseudofunctor.obj V},
      (x ⟶ y) → point V x = point V y)
    (pull_eq : ∀ {V W : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : V ⟶ W) (x : K.toSchPseudofunctor.obj V),
      point W ((K.toSchPseudofunctor.map v).toFunctor.obj x) = v.as.unop ≫ point V x) :
    StackInGroupoids.Hom K (schemeStack S) where
  app V := CategoryTheory.Functor.toCatHom
    { obj := fun x => ⟨⟨point V x⟩⟩
      map := fun k => Discrete.eqToHom (map_eq V k)
      map_id := fun _ => Discrete.hom_eq
      map_comp := fun _ _ => Discrete.hom_eq }
  naturality v := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => eqToIso (ULift.ext (Discrete.ext (pull_eq v x))))
    (fun _ => Discrete.hom_eq))
  naturality_naturality e := by
    apply Cat.Hom₂.ext
    ext x
    exact Discrete.hom_eq
  naturality_id V := cat_strongTrans_nat_id_ext _ _ _ (fun _ => Discrete.hom_eq)
  naturality_comp v w := cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun _ => Discrete.hom_eq)








end HodgeAtoms
