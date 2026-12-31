module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The zero section of a rank-`r` total space with zero section over a separated finite-type
Deligne–Mumford base over `Spec ℂ` is a closed immersion of stacks. -/
@[blueprint "bundle_zero_section_closed_immersion"]
theorem bundleZeroSection_closedImmersion (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsClosedImmersion bundle.zero := by
  refine ⟨X.X.isGroupoid, bundle.total.isGroupoid, fun T t => ?_⟩
  obtain ⟨Z, j, hjCI, R, hSpace, hBase⟩ :=
    bundle_zero_spaceRep bundle.toBundleTotalGeography T t
  refine ⟨R, ?_⟩
  have hYon : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map j) :=
    MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hjCI
  have hBase' : R.toBase = eqToHom hSpace ≫ yoneda.map j := by
    erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hTransport : ∀ {F G : Schemeᵒᵖ ⥤ Type _} (h : F = G) (f : G ⟶ yoneda.obj T),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f →
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom h ≫ f) := by
    rintro F _ rfl f hf
    simpa using hf
  rw [hBase']
  exact hTransport hSpace (yoneda.map j) hYon

end HodgeAtoms.Stack
