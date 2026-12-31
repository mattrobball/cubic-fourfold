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
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The projection of a rank-`r` total space with zero section over a separated finite-type
Deligne–Mumford base over `Spec ℂ` is representable by algebraic spaces with smoothness
read on some étale presentation (HoldsViaSome of the smooth morphisms of schemes). -/
@[blueprint "bundle_projection_smooth"]
theorem bundleProjection_smooth (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsRepresentableWith (HoldsViaSome @Smooth) bundle.proj := by
  refine ⟨bundle.total.isGroupoid, X.X.isGroupoid, fun T t => ?_⟩
  let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ T).obj
    ((totalSpaceScheme T).obj (E.pullback x))
  obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography T t
  let π : EtalePresentation R.space :=
    { U := YObj.left
      a := eqToHom hSpace.symm
      isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom hSpace.symm) }
  refine ⟨R, π, ?_⟩
  have hpre : yoneda.preimage (π.a ≫ R.toBase) = YObj.hom := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    exact hBase
  rw [hpre]
  have hSm : SmoothOfRelativeDimension r YObj.hom :=
    totalSpaceScheme_smoothOfRelativeDimension (E.pullback x) (bundle.rank_eq x)
  exact SmoothOfRelativeDimension.smooth r YObj.hom

end HodgeAtoms.Stack
