module


public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Sheaves.Abelian
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Oka.AlgebraicGeometry.Modules.CoherentPushforward
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

-- Finding the sheafification instances behind `IsCoherent` over `Proj` takes longer than the
-- default limit.
set_option synthInstance.maxHeartbeats 200000 in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence"]
theorem closed_immersion_pushforward_preserves_coherence
    (k : Type u) [Field k] (n : ℕ) (X : Scheme.{u})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion i] (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    (SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj F)) := by
  let Y : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
  have hY : IsLocallyNoetherian Y := projective_space_locally_noetherian k n
  have hPush :=
    @AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion X Y i F
      ‹IsClosedImmersion i› hY hF
  exact hPush

end HodgeAtoms
