module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.AlgebraicGeometry.Spaces.InfiniteFibreContractedPiece

/-!
# Finitely many rational points over an algebraically closed field

Pure scheme step for `dm_from_finite_stabilizers`: a scheme locally of finite
type over an algebraically closed field with only finitely many rational
points has only finitely many points, and its structure morphism is locally
quasi-finite. Closed points are rational, the scheme is Jacobson so closed
points are dense, and a finite set of closed points is closed.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Over an algebraically closed field `k`, a scheme `X` locally of finite type
over `k` whose `k`-rational points (sections of the structure morphism) are
finite has finitely many underlying points, and the structure morphism is
locally quasi-finite. No quasi-compactness is assumed. -/
@[blueprint "def.stack_layer.users.dm_realization.finite_points_of_finite_rational_points"]
theorem finite_and_locallyQuasiFinite_of_finite_rationalPoints
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (hfin : Finite { s : Spec (CommRingCat.of k) ⟶ X // s ≫ f = 𝟙 _ }) :
    Finite X ∧ LocallyQuasiFinite f := by
  have := hfin
  let ptK : Spec (CommRingCat.of k) := PrimeSpectrum.mk ⊥ inferInstance
  let toSec : (closedPoints X) →
      { s : Spec (CommRingCat.of k) ⟶ X // s ≫ f = 𝟙 _ } := fun x =>
    ⟨Stacks.AlgebraicGeometry.ptOfIsRationalPoint f x.1
      (Stacks.AlgebraicGeometry.isRationalPoint_of_isClosed k f x.1 (mem_closedPoints_iff.mp x.2)),
    Stacks.AlgebraicGeometry.ptOfIsRationalPoint_comp f x.1 _⟩
  have hinj : Function.Injective toSec := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h2 : (toSec ⟨x, hx⟩).1.base ptK = (toSec ⟨y, hy⟩).1.base ptK :=
      congrArg (fun s => s.1.base ptK) h
    simp only [toSec, Stacks.AlgebraicGeometry.ptOfIsRationalPoint_apply] at h2
    exact Subtype.ext h2
  have : Finite (closedPoints X) := Finite.of_injective toSec hinj
  have hcp : (closedPoints X).Finite := Set.toFinite _
  have : JacobsonSpace X := Stacks.AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType_over_field f
  have hEq : closedPoints X = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints,
      closure_subset_iff_isClosed, ← (closedPoints X).biUnion_of_singleton]
    exact hcp.isClosed_biUnion fun _ ↦ id
  have hfinX : Finite X := Set.finite_univ_iff.mp (hEq ▸ hcp)
  refine ⟨hfinX, ?_⟩
  have := hfinX
  exact LocallyQuasiFinite.of_finite_preimage_singleton f fun _ => Set.toFinite _

/-- A group scheme over an algebraically closed field of characteristic zero,
locally of finite type, with finitely many rational points is étale (and
finite and locally quasi-finite as a scheme). Smoothness is Cartier's theorem;
a smooth locally quasi-finite morphism has relative dimension zero. -/
theorem etale_of_groupScheme_of_charZero_of_finite_rationalPoints
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] [LocallyOfFiniteType f]
    (hfin : Finite { s : Spec (CommRingCat.of k) ⟶ G // s ≫ f = 𝟙 _ }) :
    Etale f ∧ Finite G ∧ LocallyQuasiFinite f := by
  obtain ⟨hfinG, hqf⟩ := finite_and_locallyQuasiFinite_of_finite_rationalPoints f hfin
  have := hfinG
  have := hqf
  have : Smooth f := Stacks.AlgebraicGeometry.smooth_of_groupScheme_of_charZero k G f
  have h0 : SmoothOfRelativeDimension 0 f :=
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 0 fun x => by
      have : DiscreteTopology (f.fiber (f x)) := IsLocallyArtinian.discreteTopology
      exact Stacks.topologicalKrullDimAt_eq_zero_of_isIsolatedPoint _ (isOpen_discrete _)
  exact ⟨(Etale.iff_smoothOfRelativeDimension_zero f).mpr h0, hfinG, hqf⟩

end HodgeAtoms.Stack
