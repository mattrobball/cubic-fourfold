module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_part_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.rigidity

/-!
# Rigidity of maps to a deformation space

Two maps from a stack to a deformation space with the same flat parameter are isomorphic if their
projections are isomorphic.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Let `D` be a deformation space of a map to `Z` whose projection to `Z` is representable and
separated. Two maps `l` and `l'` from `X` to `D` with the same flat parameter are isomorphic if
their composites with the projection to `Z` are isomorphic. -/
theorem StackDeformationSpace.nonempty_iso_of_projection {k : Type u} [Field k]
    {W Z X : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    (hD : IsAlgebraicStack D.total.X)
    (hr : IsRepresentableWith IsSeparatedHom D.projection.left)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) A.map) (l l' : StackOver.Hom X D.total)
    (hflat : IsFlatMorphismDMStacks (l.left.vcomp D.parameter))
    (hpar : l.left.vcomp D.parameter = l'.left.vcomp D.parameter)
    (hproj : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor))
      (l.left.vcomp D.projection.left) (l'.left.vcomp D.projection.left))) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := D.total.X.toSchPseudofunctor)) l.left l'.left) := by
  obtain ⟨σ⟩ := hproj
  refine nonempty_iso_of_flat_parameter A hA hD D.projection.left hr (l.left.vcomp D.parameter)
    hflat l l' σ fun T x g hg => ?_
  have h : ((D.parameter.app ⟨op T⟩).toFunctor.obj
      ((l.left.app ⟨op T⟩).toFunctor.obj x)).down.as = g ≫ _ :=
    congrArg (fun a : ULift.{u + 1} (Discrete (T ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)))) =>
      a.down.as) hg
  have h' : ((D.parameter.app ⟨op T⟩).toFunctor.obj
      ((l'.left.app ⟨op T⟩).toFunctor.obj x)).down.as = g ≫ _ :=
    (congrArg (fun m : StackInGroupoids.Hom X.X
      (schemeStack 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))) =>
        ((m.app ⟨op T⟩).toFunctor.obj x).down.as) hpar.symm).trans h
  exact D.exists_map_projection_eq hZ _ _ g h h' _

end HodgeAtoms.Stack
