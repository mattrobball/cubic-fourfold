module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.substitution_weight_change

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- Substitution in a homogeneous loop series with different source and target
bulk weights, as for the change from blowup coordinates to block coordinates. -/
theorem loopBulkSubstitution_weight_change
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (du wz : ℤ) (src tgt : D × (K →₀ ℕ) →+ ℤ)
    (hq : ∀ d, src (d,0) = tgt (d,0))
    (V : K → 𝓡[p,e,LaurentSeries ℂ,D]) (hV : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hv : ∀ i d m k, (((V i).coeff d).coeff m).coeff k ≠ 0 →
      tgt (d,m) + du * k = src (0,Finsupp.single i 1))
    (x y : 𝓡[p,e,LaurentSeries (LaurentPolynomial ℂ),D])
    (hs : IsLoopBulkSubstitution p e V x y) (δ : ℤ)
    (hx : ∀ d m k z, (((x.coeff d).coeff m).coeff k).coeff z ≠ 0 →
      src (d,m) + du * k + wz * z = δ) :
    ∀ d m k z, (((y.coeff d).coeff m).coeff k).coeff z ≠ 0 →
      tgt (d,m) + du * k + wz * z = δ := by
  intro d m k z hn
  obtain ⟨a, b, hcoeff, hsub⟩ := (isLoopBulkSubstitution_iff p e V x y).mp hs z
  rw [← (hcoeff d m k).2, novikovSuperSubstitution_coeff_eq_sum hsub d m
    (novikovSuper_monomials_finite hp hfin V hV d m).toFinset
      (fun _ ht => (Set.Finite.mem_toFinset _).mpr ht), HahnSeries.coeff_sum] at hn
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [HahnSeries.coeff_mul] at ht
  obtain ⟨r, hr, hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have ha := left_ne_zero_of_mul hr'
  rw [(hcoeff t.1 t.2 r.1).1] at ha
  have h1 := hx t.1 t.2 r.1 z ha
  have h2 := novikovSuper_monomial_weight_change p e du src tgt hq V hv t d m r.2
    (right_ne_zero_of_mul hr')
  rw [← (Finset.mem_antidiagonal.mp hr).2.2, mul_add]
  rw [add_comm (du * r.1) (du * r.2), ← add_assoc (tgt (d,m)), h2]
  exact h1

end HodgeAtoms
