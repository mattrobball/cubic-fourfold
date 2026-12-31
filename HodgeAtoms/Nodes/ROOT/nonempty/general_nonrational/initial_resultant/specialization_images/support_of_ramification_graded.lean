module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.support_of_ramification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree

public section

open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- A homogeneous coordinate class of even degree in the cone-bulk completion, mapped into
a Novikov image, has only Laurent exponents divisible by `N / (r - 1)`. -/
theorem support_of_ramification_of_mem_grading
    {r : ℕ} (hr : 2 ≤ r) {N : ℕ} (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ)
    (hlc_zero : ∀ (w k : ℤ) (y : S₀),
      y ∈ GS w → w ≠ k * (if Even (r : ℤ) then (-2 : ℤ) else -1) → lc k y = 0)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb}
    {degQ : QW →+ ℤ} {wt : QW →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degQ wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    {e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    {grading : ℤ × ZMod 2 → Submodule ℂ A} {𝒜 : ZMod 2 → Submodule ℂ A}
    {F : ℕ → Ideal A}
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    {MY : Type} [AddCommMonoid MY] (emb : MY →+ Amb) (energy : MY →+ ℝ)
    {σt : Type} (hb : σt → {a : ℕ // 0 < a}) (heven : ∀ H, Even (db (hb H)))
    (x : A) (w : ℤ)
    (hx_mem : x ∈ (⨆ p : ZMod 2, grading (w, p)))
    (hw_even : Even w) (hdegQ_even : ∀ c : QW, Even (degQ c))
    (s : MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hs : IsNovikovImage data lc
      (N / ramificationIndex (r : ℤ) (by exact_mod_cast hr)) emb energy hb heven (e x) s) :
    ∀ (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
      ((MvPowerSeries.coeff J s).coeff β).coeff t = 0 := by
  intro J β t ht
  have hx : ∀ u : ℤ, u ≠ w →
      degreewiseCompletionComponent data.quotData (e x) u = 0 := by
    intro u hu
    exact component_eq_zero_of_mem_grading (data := data) (e := e) hstruct
      (w := w) (x := x) hx_mem u hu
  exact support_of_ramification (r := r) hr hN hdiv lc hlc_zero data emb energy hb heven
    (e x) w hx hw_even hdegQ_even s hs J β t ht

end HodgeAtoms
