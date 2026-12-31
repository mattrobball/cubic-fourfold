module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A parity-preserving bulk change with zero origin acts on the loop ring by a ring
homomorphism. Extend the coefficients of each substituted monomial before taking row sums. -/
theorem loopBulkSubstitution_ringHom
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) :
    ∃ σ : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) →+*
        𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)),
      ∀ a, IsLoopBulkSubstitution p e u a (σ a) := by
  classical
  let L := LaurentSeries ℂ
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let ι : L →+* A := HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  obtain ⟨φ, hc, hsingle⟩ := novikovSuper_coeff_map p e ι
  let V := fun i => φ (u i)
  have hV : ∀ i, ((V i).coeff 0).coeff 0 = 0 := fun i =>
    (hc (u i) 0 0).trans (by rw [hu, map_zero])
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hp hfin h2 hpar
  have hs' : ∀ i j, V i * V j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (V j * V i) := by
    intro i j
    have h := congrArg φ (hs i j)
    split_ifs at h ⊢ <;> simpa only [V, Units.neg_smul, one_smul, map_neg, map_mul] using h
  have hq' : ∀ i, p i = 1 → V i * V i = 0 := by
    intro i hi
    simp only [V, ← map_mul, hq i hi, map_zero]
  obtain ⟨σ, hσ, -⟩ := novikovSuperSubstitution_ringHom hp hfin V hV hs' hq'
  refine ⟨σ, fun a => (loopBulkSubstitution_iff_rowSum p e hp hfin u hu a (σ a)).mpr ?_⟩
  intro d m
  have hw (t : D × (K →₀ ℕ)) :
      ((NovikovSeries.single t.1 1 *
        (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m =
      ι (((NovikovSeries.single t.1 1 *
        (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) := by
    rw [← hc, map_mul, hsingle, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_pow, V]
  rw [novikovSuperSubstitution_coeff_eq_sum (hσ a) d m
    (novikovSuper_monomials_finite hp hfin u hu d m).toFinset (by
      intro t ht
      apply (Set.Finite.mem_toFinset _).mpr
      intro h
      exact ht ((hw t).trans ((congrArg ι h).trans (map_zero ι))))]
  exact Finset.sum_congr rfl fun t _ => by rw [hw, mul_comm]

end HodgeAtoms
