module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The projection of a rank-`r` total space with zero section over a separated finite-type
Deligne–Mumford base over `Spec ℂ` is representable by algebraic spaces with affine projections
to the test scheme. -/
@[blueprint "bundle_projection_representable_affine"]
theorem bundleProjection_representableAffine (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsAffineHom q) bundle.proj := by
  refine ⟨bundle.total.isGroupoid, X.X.isGroupoid, fun T t => ?_⟩
  let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ T).obj
    ((totalSpaceScheme T).obj (E.pullback x))
  obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography T t
  refine ⟨R, ?_⟩
  have hAff : IsAffineHom YObj.hom := ((totalSpaceScheme T).obj (E.pullback x)).prop
  have hYon : MorphismProperty.presheaf @IsAffineHom (yoneda.map YObj.hom) :=
    MorphismProperty.relative_map (P := @IsAffineHom) (F := yoneda) hAff
  have hBase' : R.toBase = eqToHom hSpace ≫ yoneda.map YObj.hom := by
    erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hTransport : ∀ {F G : Schemeᵒᵖ ⥤ Type _} (h : F = G) (f : G ⟶ yoneda.obj T),
      MorphismProperty.presheaf @IsAffineHom f →
      MorphismProperty.presheaf @IsAffineHom (eqToHom h ≫ f) := by
    rintro F _ rfl f hf
    simpa using hf
  rw [hBase']
  exact hTransport hSpace (yoneda.map YObj.hom) hYon

end HodgeAtoms.Stack
