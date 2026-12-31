module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

universe u

namespace HodgeAtoms

/-- Numerical equivalence of invertible sheaves on a proper scheme `Y` over a field `k`:
two invertible sheaves `L, L'` are numerically equivalent if their one-cycle degree pairings
agree on every 1-cycle `z ∈ Z₁(Y)`. -/
noncomputable def numericalDivisorSetoid
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :
    Setoid (TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :=
  Setoid.ker (fun L z => oneCyclePairing f L z)

/-- The set `N¹(Y)` of numerical divisor classes on a proper scheme `Y` over a field `k`,
defined as the quotient of invertible sheaves on `Y` by numerical equivalence. -/
@[expose]
noncomputable def NumericalDivisorClass
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :=
  Quotient (numericalDivisorSetoid f)

/-- The descent to `N¹(Y)` of a function on invertible sheaves that takes equal values
on numerically equivalent sheaves (equal one-cycle degrees). Its value at the class of
`L` is the original value at `L`; see `NumericalDivisorClass.lift_mk`. This is the sole
public descent construction for `NumericalDivisorClass f`. -/
noncomputable def NumericalDivisorClass.lift
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f]
    {β : Sort*} (g : TauCeti.AlgebraicGeometry.InvertibleSheaf Y → β)
    (hg : ∀ L L', (∀ z, oneCyclePairing f L z = oneCyclePairing f L' z) → g L = g L') :
    NumericalDivisorClass f → β :=
  Quotient.lift g (fun L L' h => hg L L' (congrFun h))

/-- The numerical curve pairing `α ↦ ω · α : N₁(Y) →+ ℤ` of a numerical divisor class
`ω = [A] ∈ N¹(Y)`, induced by the additive degree homomorphism `degreeOnNumericalQuotient f A`. -/
noncomputable def NumericalDivisorClass.curvePairing
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f]
    (ω : NumericalDivisorClass f) :
    (oneCycleGroup Y ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        (oneCyclePairing f L).ker)) →+ ℤ :=
  NumericalDivisorClass.lift f (degreeOnNumericalQuotient f) (by
    intro A A' hAA'
    apply AddMonoidHom.ext
    intro α
    let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y, (oneCyclePairing f L).ker
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective K α
    change oneCyclePairing f A z = oneCyclePairing f A' z
    exact hAA' z) ω

/-- An ample numerical divisor class on a proper scheme `Y` over a field `k` is a numerical
divisor class `ω ∈ N¹(Y)` that admits an ample invertible sheaf representative `A` on `Y`.
Its numerical curve pairing `N₁(Y) →+ ℤ` is `NumericalDivisorClass.curvePairing f ω.1`. -/
@[blueprint "def.ample_numerical_divisor_class"]
noncomputable def AmpleNumericalDivisorClass
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :=
  { ω : NumericalDivisorClass f //
    ∃ A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
      HodgeAtoms.IsAmple Y A ∧ Quotient.mk (numericalDivisorSetoid f) A = ω }

/-- For an ample invertible sheaf `A` on `Y`, viewing the numerical curve pairing
`[A] · α ∈ ℤ` in `ℝ` agrees with the single-summand ample curve energy `e_A(α)`
(with coefficient `1`). -/
theorem NumericalDivisorClass.curvePairing_eq_ampleCurveEnergy
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hA : HodgeAtoms.IsAmple Y A)
    (α : oneCycleGroup Y ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        (oneCyclePairing f L).ker)) :
    ((NumericalDivisorClass.curvePairing f (Quotient.mk (numericalDivisorSetoid f) A) α : ℤ) : ℝ) =
      ampleCurveEnergy f
        { count := 1
          count_pos := Nat.one_pos
          lineBundle := fun _ => A
          lineBundle_ample := fun _ => hA
          coefficient := fun _ => 1
          coefficient_pos := fun _ => zero_lt_one } α := by
  simp [NumericalDivisorClass.curvePairing, NumericalDivisorClass.lift, ampleCurveEnergy]

end HodgeAtoms
