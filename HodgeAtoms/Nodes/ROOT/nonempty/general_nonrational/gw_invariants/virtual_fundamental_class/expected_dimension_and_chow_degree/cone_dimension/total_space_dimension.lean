module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.Topology.KrullDimension.Local
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension

/-! # Dimension of the total space of a finite locally free sheaf over a field

Over the spectrum of a field, the total space of a finite locally free sheaf is smooth of
relative dimension equal to the rank of the sheaf, so its local dimension at every point is
that rank. -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over the spectrum of a field, the total space of a finite locally free sheaf `E` has local
Krull dimension equal to the rank of `E` at every point. -/
theorem topologicalKrullDimAt_totalSpaceScheme_spec_field {K : Type u} [Field K]
    (E : FiniteLocallyFreeSheaf (Spec (CommRingCat.of K)))
    (z : ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left) :
    TauCeti.topologicalKrullDimAt ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left z =
      ((E.rank (IsLocalRing.closedPoint K) : ℕ) : WithBot ℕ∞) := by
  classical
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hconst : ∀ t : Spec (CommRingCat.of K),
      E.rank t = E.rank (IsLocalRing.closedPoint K) := fun t =>
    congrArg E.rank (Subsingleton.elim t _)
  have hsm : SmoothOfRelativeDimension (E.rank (IsLocalRing.closedPoint K))
      ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).hom :=
    totalSpaceScheme_smoothOfRelativeDimension E hconst
  haveI := hsm
  have hp : PureRelativeDimension (E.rank (IsLocalRing.closedPoint K))
      ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm).2
  have hpure : TauCeti.IsPureDimensional (E.rank (IsLocalRing.closedPoint K))
      ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left :=
    ((pureRelativeDimension_iff_of_field _).mp hp).2
  letI : ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left.Over
      (Spec (CommRingCat.of K)) :=
    OverClass.ofHom ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).hom
  have hsm' : Smooth ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).hom :=
    SmoothOfRelativeDimension.smooth (E.rank (IsLocalRing.closedPoint K)) _
  haveI : LocallyOfFiniteType
      (((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left ↘
        Spec (CommRingCat.of K)) := by
    change LocallyOfFiniteType ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).hom
    infer_instance
  exact TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional K hpure z

/-- The functor of points of the total space of a finite locally free sheaf over the spectrum of
a field has space dimension equal to the rank of the sheaf at any field-valued point. -/
theorem hasSpaceDimensionAt_totalSpaceScheme_spec_field {K : Type u} [Field K]
    (E : FiniteLocallyFreeSheaf (Spec (CommRingCat.of K)))
    (x : Spec (CommRingCat.of K) ⟶ ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left) :
    HasSpaceDimensionAt (yoneda.obj ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E).left)
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), x⟩)
      (E.rank (IsLocalRing.closedPoint K)) :=
  hasSpaceDimensionAt_yoneda x (topologicalKrullDimAt_totalSpaceScheme_spec_field E _)

end HodgeAtoms.Stack
