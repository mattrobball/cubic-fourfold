module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_height
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_dimension
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack

/-- At a generic fibre lift, codimension in the double deformation and
dimension in the stack add to the expected dimension plus two. -/
theorem regularSpecialization_productHeight {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    {U V : Scheme.{0}} [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (q : V ⟶ U) [q.IsOver (Spec (.of K))] (r : ℕ) [PureRelativeDimension r q]
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (I J : Ideal R) (d : ℕ) (hR : TauCeti.IsPureDimensional (d + r) (PrimeSpectrum R))
    {T : Scheme.{0}} (i : T ⟶ V) [AlgebraicGeometry.IsClosedImmersion i] :
    let Y := Spec (.of (doubleExtRees I J))
    ∀ (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
      (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (z : T),
      q.asFiber (i z) ∈ genericPoints (q.fiber (q (i z))) →
      coheight (l z) + @height _ (specializationPreorder (StackPoints X.X))
        (StackPoints.ofScheme t (q (i z))) = (d : ℕ∞) + 2 := by
  intro Y p hp l hl z hz
  have hq := HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K q r (i z)
    (fun y he hy => (Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_iff q (i z)).mp hz y hy he)
  have H := regularSpecialization_reesDimension K I J (d + r) hR p (l z)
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
