module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.family_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ruling_graph_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ruling_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.family_product_finite

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.graph_point_family_value
public noncomputable section

open scoped Topology
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

open scoped Classical in
/-- Read the coefficients of a specified Hessian sum as the family value.
The point and factors are both fixed before evaluating the sum. -/
theorem hessianPoint_familyValue
    {Lt J D S H A : Type} [AddCommGroup Lt] [LinearOrder J] [AddCommMonoid D] [AddCommGroup S]
    [Ring H] [Module ℂ H]
    [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A]
    (θ : J → ℤ) (K : AddSubmonoid (Lt × (J →₀ ℕ)))
    (hK : ∀ x ∈ K, {fs : List (Lt × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ K ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (Ψ : A →ₐ[ℂ] TwistSeries (familyTwist θ K hK))
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : A), (Ψ x).coeff s = 0)
    (ex : D → Lt) (χ : D → ℂ) (hex0 : ex 0 = 0) (hχ0 : χ 0 = 1)
    (hexK : ∀ a, (ex a, 0) ∈ K) (hfib : ∀ l, {a | ex a = l}.Finite)
    (cf : D → S →+ ℂ) (ext : S →+ A)
    (hext : ∀ x s, (Ψ (ext x)).coeff s = ∑ᶠ a, cf a x * (novikovSeries θ K hK ex χ a).coeff s)
    {L : ℕ} (degree : Fin L → ℕ) (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → S)
    (b : Module.Basis (Fin L) ℂ H) (Sol : Fin L → D × (Fin L →₀ ℕ) → ℕ → H)
    (hS0 : ∀ t a P c, b.repr (Sol t (a, P) 0) c = if a = 0 ∧ P = 0 ∧ t = c then 1 else 0)
    (hS : ∀ t a P k c, b.repr (Sol t (a, P) (k + 1)) c =
      ∑ c', dual (Pi.single c' 1) c * (-1 : ℂ) ^ (k + degree c') *
        coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
          (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
            (toLex (k, c')) fun m => cf a (F m)) (P.mapDomain fun i => toLex (0, i)))
    (τ : Lt × (J →₀ ℕ) → H) (v : Lt × (J →₀ ℕ) → Polynomial H) (hτ0 : τ 0 = 0)
    (τ' : Fin L → A) (v' : ℕ → Fin L → A)
    (hτΨ : ∀ i, Ψ (τ' i) = TwistSeries.ofFun (familyTwist θ K hK) fun g => b.repr (τ g) i)
    (hvΨ : ∀ k t, Ψ (v' k t) =
      TwistSeries.ofFun (familyTwist θ K hK) fun g => b.repr ((v g).coeff k) t)
    (pt : ℤ → Fin L → A)
    (hs :
    let θ : ℕ ×ₗ Fin L → ℤ := fun j => (degree (ofLex j).2 : ℤ)
    let hess (t c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ) : A :=
      coordinateLeftDerivative θ (toLex (0, t)) (coordinateLeftDerivative θ (toLex (k, c)) (fun m => ext (F m)))
        (P.mapDomain fun i => toLex (0, i))
    (∀ t c k, Summable fun P => hess t c k P * superMonomial τ' P) ∧
      ∀ n a, HasSum
        (fun l : ℕ × Fin L => v' l.1 l.2 *
          (if n ≤ (l.1 : ℤ) then
            ∑ c, algebraMap ℂ A (dual (Pi.single c 1) a) *
              (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
              ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ' P
          else 0))
        (pt n a - (if 1 ≤ n then v' (n - 1).toNat a else 0))) :
      ∀ n a s, (Ψ (pt n a)).coeff s =
        b.repr (familyValue (familyTwist θ K hK) (novikovSeries θ K hK ex χ) Sol b τ v s (n - 1))
          a := by
  classical
  obtain ⟨hsum,h5⟩ := hs
  intro n a s
  have hof : ∀ G : Lt × (J →₀ ℕ) → ℂ,
      TwistSeries.ofFun (familyTwist θ K hK) G = familySeries θ K hK G := fun G =>
    TwistSeries.ext_of_mem fun s _ _ => by rw [TwistSeries.ofFun_coeff, familySeries_coeff]
  have hE0 : novikovSeries θ K hK ex χ 0 = 1 := by
    rw [novikovSeries_def, hex0, hχ0, ← familySeries_one θ K hK]
    rfl
  have hEfin : ∀ s, {a | (novikovSeries θ K hK ex χ a).coeff s ≠ 0}.Finite := fun s =>
    (hfib s.1).subset fun a ha => (congrArg Prod.fst (novikovSeries_coeff_ne_zero θ K hK ex χ a s ha)).symm
  have hfin := familySeries_product_finite θ K hK ex χ hexK hfib
    (fun i g => b.repr (τ g) i) (fun i => by rw [hτ0, map_zero, Finsupp.zero_apply])
    (fun k t g => b.repr ((v g).coeff k) t)
    (fun s => ⟨(v s).natDegree + 1, fun k hk t => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), map_zero,
        Finsupp.zero_apply]⟩)
  have hcomp : ∀ (t c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ),
      coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
        (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
          (toLex (k, c)) fun m => ext (F m)) (P.mapDomain fun i => toLex (0, i)) =
      ext (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
        (toLex (0, t)) (coordinateLeftDerivative
          (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (k, c)) F)
            (P.mapDomain fun i => toLex (0, i))) := by
    intro t c k P
    rw [coordinateLeftDerivative_map _ _ ext, coordinateLeftDerivative_map _ _ ext]
  have h6 := hessianPoint_coeff_eq_twistValue Ψ hΨ degree b (novikovSeries θ K hK ex χ) hE0
    (fun a f => novikovSeries_mul_comm θ K hK ex χ a f) Sol (fun c a => dual (Pi.single c 1) a)
    (fun t c k P a => coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
      (toLex (0, t)) (coordinateLeftDerivative
        (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (k, c)) fun m => cf a (F m))
          (P.mapDomain fun i => toLex (0, i)))
    hS0 hS _ (fun t c k P s => by
      rw [hcomp t c k P, hext]
      refine finsum_congr fun a => ?_
      rw [coordinateLeftDerivative_map _ _ (cf a), coordinateLeftDerivative_map _ _ (cf a)])
    τ' v' hsum hEfin (fun s => by
      simp only [hτΨ, hvΨ, hof]
      exact hfin s) n a (pt n a) (h5 n a) s
  rw [h6, familyValue_def]
  simp only [hτΨ, hvΨ]

end HodgeAtoms
