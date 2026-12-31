module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_exists_pair_of_point
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_exists_point_of_pair
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_isomSpace_iso_spaceRestriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_space_isProper_algebraicSpaceMap_iff_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_relVert_isom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The structure morphism of the restriction `toAlgebraicStack B S hS 𝒳` is separated in the
sense of StacksFrontier exactly when, for every object `U` of the big fppf site of `S`, every two
objects `a`, `b` of `𝒳` over the scheme of `U` lying over the structure map `U ⟶ S`, and every
algebraic space `R` representing `h_U ×_{a, 𝒳, b} h_U` whose Isom space restricts to an
algebraic space on the big fppf site of `U`, the structure map of that restriction to `U`, read
over `S`, is proper in the sense of StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points"]
theorem isSeparated_toAlgebraicStack_iff_isProper_isomRestriction
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) ↔
      ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
        (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X),
        𝒳.str ((a.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) =
          U.hom.hom →
        𝒳.str ((b.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) =
          U.hom.hom →
        ∀ (R : SpaceRep a b)
          (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor),
          Stacks.AlgebraicGeometry.Space.IsProper B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
              ⟨_, hG⟩)).hom := by
  rw [toAlgebraicStack_eq]
  constructor
  · intro hsep U a b ha hb R hG
    obtain ⟨y, hy, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ :=
      exists_point_of_pair_twoFibreProduct.{u, w} B S hS 𝒳 h𝒳 hA U a b ha hb
    obtain ⟨iA⟩ := isomSpace_iso_spaceRestriction_isomSpace B S hS 𝒳 U
      (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₁' y) (h1' hy))
      (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₂' y) (h2' hy))
      a b ha hb e₁ e₂ he₁ he₂ R
    obtain ⟨F, hFalg, ⟨iI⟩, hE⟩ := exists_isomSpace_iso_and_equivalenceOver_of_point.{u, w} B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism.{u, w} B S hS
        ⟨toCatFiberedInGroupoids B S hS 𝒳,
          isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩)
      (inferInstanceAs (CategoryTheory.Over.forget (Over.mk (𝟙 (B.obj hS)))).Faithful :
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
          (Over.mk (𝟙 (B.obj hS)))).val.val.p.Faithful)
      U y hy
    have hIalg := Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B U.left.obj U.left.property iI.symm hFalg
    have hproper := hsep U y hy F hFalg hE
    have h1 := (space_isProper_algebraicSpaceMap_iff_of_iso B S hS U hFalg hIalg iI).mp hproper
    exact (space_isProper_algebraicSpaceMap_iff_of_iso B S hS U hIalg hG iA).mp h1
  · intro hRHS U y hy F hF hE
    obtain ⟨a, b, ha, hb, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ :=
      exists_pair_of_point_twoFibreProduct.{u, w} B S hS 𝒳 h𝒳 hA U y hy
    obtain ⟨R₀, -⟩ := (h𝒳.diagonal U.left.obj a).2.2 U.left.obj b
    obtain ⟨iA⟩ := isomSpace_iso_spaceRestriction_isomSpace B S hS 𝒳 U
      (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₁' y) (h1' hy))
      (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₂' y) (h2' hy))
      a b ha hb e₁ e₂ he₁ he₂ R₀
    obtain ⟨iI⟩ := iso_isomSpace_of_equivalenceOver_point.{u, w} B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism.{u, w} B S hS
        ⟨toCatFiberedInGroupoids B S hS 𝒳,
          isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩)
      (inferInstanceAs (CategoryTheory.Over.forget (Over.mk (𝟙 (B.obj hS)))).Faithful :
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
          (Over.mk (𝟙 (B.obj hS)))).val.val.p.Faithful)
      U y hy F hF hE
    have hIalg := Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B U.left.obj U.left.property iI.symm hF
    have hG₀ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property R₀.isomSpace R₀.isomToBase).toFunctor :=
      Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B U.left.obj U.left.property iA.symm hIalg
    have hproperR := hRHS U a b ha hb R₀ hG₀
    have h1 := (space_isProper_algebraicSpaceMap_iff_of_iso B S hS U hG₀ hIalg iA.symm).mp
      hproperR
    exact (space_isProper_algebraicSpaceMap_iff_of_iso B S hS U hF hIalg iI).mpr h1

end HodgeAtoms.Stack.StacksBridge
