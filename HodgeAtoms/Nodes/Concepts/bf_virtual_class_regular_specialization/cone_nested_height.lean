module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_pure_dimension

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_dimension
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import TauCeti.Topology.KrullDimension.Basic

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_rees_pure
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open LaurentPolynomial TauCeti


/-- At a generic fibre lift, codimension in the double deformation and
dimension in the stack add to the expected dimension plus two. -/
theorem coneSpecialization_nestedHeight {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    {U V : Scheme.{0}} [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (q : V ⟶ U) [q.IsOver (Spec (.of K))] (r : ℕ) [PureRelativeDimension r q]
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (I J : Ideal R) (d : ℕ) (hR : TauCeti.IsPureDimensional (d + r) (PrimeSpectrum R))
    {T : Scheme.{0}} (i : T ⟶ V) [AlgebraicGeometry.IsClosedImmersion i] :
    let Y := Spec (.of ((nestedIdeal I J).extendedReesAlgebra))
    ∀ (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
      (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (z : T),
      q.asFiber (i z) ∈ genericPoints (q.fiber (q (i z))) →
      coheight (l z) + @height _ (specializationPreorder (StackPoints X.X))
        (StackPoints.ofScheme t (q (i z))) = (d : ℕ∞) + 2 := by
  intro Y p hp l hl z hz
  have hq := HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K q r (i z)
    (fun y he hy => (Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_iff q (i z)).mp hz y hy he)
  obtain ⟨hft, h₁⟩ := coneSpecialization_reesPure (k := K) I hR
  let : Algebra K I.extendedReesAlgebra :=
    ((algebraMap R I.extendedReesAlgebra).comp (algebraMap K R)).toAlgebra
  have : IsScalarTower K R I.extendedReesAlgebra := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType K I.extendedReesAlgebra :=
    Algebra.FiniteType.trans (S := R) (inferInstance : Algebra.FiniteType K R) hft
  have h₂ := (coneSpecialization_reesPure (k := K) (nestedIdeal I J) h₁).2
  let : Y.Over (Spec (.of K)) := ⟨p⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := hp
  have H : (coheight (l z) : WithBot ℕ∞) + height (l z) =
      ((d + r + 2 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K (l z)).trans
      (isPureDimensional_iff_topologicalKrullDim_eq.mp h₂)
  have he : height (l z) = height (q (i z)) + r :=
    (l.isClosedEmbedding.height_apply_eq_height z).trans
      ((i.isClosedEmbedding.height_apply_eq_height z).symm.trans hq)
  rw [he, ← WithBot.coe_add] at H
  have H₀ : coheight (l z) + (height (q (i z)) + r) = ((d + r + 2 : ℕ) : ℕ∞) :=
    WithBot.coe_injective H
  rw [← add_assoc, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, add_right_comm (d : ℕ∞)] at H₀
  rw [regularSpecialization_chartHeight X hX t ht (U ↘ Spec (.of K))]
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top r) H₀

end HodgeAtoms.Stack
