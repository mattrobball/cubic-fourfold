module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The projection of a rank-`r` total space with zero section over a Deligne–Mumford
stack on schemes of universe `u` is representable by algebraic spaces with surjectivity
read on some étale presentation (HoldsViaSome of the surjective morphisms of schemes). -/
@[blueprint "bundle_projection_surjective"]
theorem bundleProjection_surjective (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    IsRepresentableWith (HoldsViaSome @Surjective) bundle.proj := by
  refine ⟨bundle.total.isGroupoid, X.isGroupoid, fun T t => ?_⟩
  let x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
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
  let z : T ⟶ YObj.left := (AddMonObj.zero (X := YObj)).left
  have hz : z ≫ YObj.hom = 𝟙 T := Over.w _
  refine ⟨fun s => ⟨z s, ?_⟩⟩
  rw [← Scheme.Hom.comp_apply, hz]
  rfl

end HodgeAtoms.Stack
