module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Topology.Algebra.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twist_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_family_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_coefficient_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twisted_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.graph_point_family_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_homogeneous_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_family_element
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import Mathlib.Topology.Algebra.InfiniteSum.Group

public noncomputable section
open Filter TauCeti
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped TensorProduct DirectSum Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))


variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
    {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra tgt e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading tgt e bound hb0 hsup


local notation "J" => Lex (Fin N × ℕ)
local notation "bulk[" m "]" =>
  ((Finset.sort (Finsupp.support m) (· ≤ ·)).map fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
local notation "raw[" k "," q "," m "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk[m])


open scoped Classical in
/-- The point of the ordinary cone of the center over the stationary chart ring. The chart ring is
an admissible coefficient ring, the Novikov ring of the center extends to it by
`Q ^ a ↦ exp (h * k a) Q ^ (q a) t ^ (k a)`, and the primary family `τ`, the unit family `v` and the
values `cz` of the fundamental solution are the coefficients of a point of the ruling. Each
element is given as the convergent sum of its coefficients times the sorted monomials. -/
theorem exists_chart_center_point
    (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q) (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    (hdegC : ∀ q, Even (degC q))
    (θ : J → ℤ) (hθ : ∀ j, θ j = 2 - (d (e j) : ℤ))
    (A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)))
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hA : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    {D : Type} [AddCommMonoid D] {E : D →+ ℝ}
    (S : Subalgebra ℂ (NovikovSeries ℂ D E)) (deg : D → ℤ)
    (hs : ∀ x : S, (deg '' Function.support x.val.coeff).Finite)
    (q : D →+ ↥QW) (k : D →+ ℤ) (h : ℂ)
    (hdeg : ∀ a, degC (q a) - 2 * k a = deg a)
    (hpole : ∀ a, -(bound (q a).val 0 : ℤ) ≤ k a)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite)
    [gS : SupercommutativeRing S] [IsUniformAddGroup S] [IsTopologicalRing S] [T2Space S]
    (hgS : ∀ (w : ℤ × ZMod 2) (x : S), x ∈ gS.grading w ↔
      ∀ a, x.val.coeff a ≠ 0 → (deg a, (0 : ZMod 2)) = w)
    {L : ℕ} (u : Fin L) (degree : Fin L → ℕ) (dim : ℕ) (dual : (Fin L → ℂ) ≃ₗ[ℂ] (Fin L → ℂ))
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → S)
    (hrul : OrdinaryRulingOnFormalGerm u degree dim dual F)
    {H : Type} [Ring H] [Module ℂ H]
    (b : Module.Basis (Fin L) ℂ H) (hbu : b u = 1) (hdu : degree u = 0)
    (Sol : Fin L → D × (Fin L →₀ ℕ) → ℕ → H)
    (hS0 : ∀ t a P c, b.repr (Sol t (a, P) 0) c = if a = 0 ∧ P = 0 ∧ t = c then 1 else 0)
    (hS : ∀ t a P n c, b.repr (Sol t (a, P) (n + 1)) c =
      ∑ c', dual (Pi.single c' 1) c * (-1 : ℂ) ^ (n + degree c') *
        coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ)) (toLex (0, t))
          (coordinateLeftDerivative (fun j : ℕ ×ₗ Fin L => (degree (ofLex j).2 : ℤ))
            (toLex (n, c')) fun m => (F m).val.coeff a) (P.mapDomain fun i => toLex (0, i)))
    (τ : (Λ × ℤ) × (J →₀ ℕ) → H) (v : (Λ × ℤ) × (J →₀ ℕ) → Polynomial H)
    (hτA : ∀ s, s ∉ A → τ s = 0) (hvA : ∀ s, s ∉ A → v s = 0) (hτ0 : τ 0 = 0) (hv0 : v 0 = 1)
    (hτdeg : ∀ (a : ℤ × ↥QW × (J →₀ ℕ)) c, b.repr (τ ((a.2.1.val, a.1), a.2.2)) c ≠ 0 →
      degC a.2.1 - 2 * a.1 + (a.2.2.sum fun j n => (n : ℤ) * θ j) = 2 - (degree c : ℤ))
    (hvdeg : ∀ (a : ℤ × ↥QW × (J →₀ ℕ)) (n : ℕ) c,
      b.repr ((v ((a.2.1.val, a.1), a.2.2)).coeff n) c ≠ 0 →
      degC a.2.1 - 2 * a.1 + (a.2.2.sum fun j n => (n : ℤ) * θ j) =
        -(degree c : ℤ) - 2 * (n : ℤ))
    (cz : (Λ × ℤ) × (J →₀ ℕ) → ℤ → H)
    (hcz : ∀ s z, cz s z = familyValue (familyTwist θ A hA)
      (novikovSeries θ A hA (fun a => ((q a).val, k a)) fun a => Complex.exp (h * (k a : ℂ)))
      Sol b τ v s z) :
    ∃ (_ : UniformSpace Chart) (_ : IsUniformAddGroup Chart) (_ : IsTopologicalRing Chart)
      (_ : T2Space Chart) (ext : S →A[ℂ] Chart) (τ' : Fin L → Chart) (v' : ℕ → Fin L → Chart)
      (pt : ℤ → Fin L → Chart) (I : ℕ → Ideal Chart),
      ((∀ V ∈ 𝓝 (0 : Chart), ∃ Q : Ideal Chart, Q.IsTwoSided ∧ Q.IsHomogeneous Gr ∧
        IsOpen (Q : Set Chart) ∧ (Q : Set Chart) ⊆ V) ∧
      (∀ w, IsComplete (Gr w : Set Chart)) ∧
      (∀ V ∈ 𝓝 (0 : Chart), ∃ n, (I n : Set Chart) ⊆ V) ∧
      (∀ w n, @Continuous Chart _ _ ⊥ (fun x : Chart =>
        (tgt.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent tgt.quotData
            (chartAlgEquiv tgt (x : ↥tgt.algebra)) w)))) ∧
      ((∀ w (x : S), x ∈ gS.grading w → ext x ∈ Gr w) ∧
      (∀ w (x : S), (∀ a, x.val.coeff a ≠ 0 → deg a = w) → ext x ∈ Gr (w, 0)) ∧
      (∀ x : S, ∃ f : D → Chart, (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        (Complex.exp (h * (k a : ℂ)) * x.val.coeff a) •
          degreewiseCompletionCanonicalMap tgt.quotData raw[k a,q a,(0 : J →₀ ℕ)]) ∧
        HasSum f (ext x))) ∧
      ((∀ c, ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart, (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        b.repr (τ ((a.2.1.val, a.1), a.2.2)) c •
          degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
        HasSum f (τ' c)) ∧
      (∀ n c, ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart, (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        b.repr ((v ((a.2.1.val, a.1), a.2.2)).coeff n) c •
          degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
        HasSum f (v' n c)) ∧
      (∀ n c, ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart, (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        b.repr (cz ((a.2.1.val, a.1), a.2.2) (n - 1)) c •
          degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
        HasSum f (pt n c))) ∧
      ((∀ c, IsTopologicallyNilpotent (τ' c)) ∧
      (∀ n c, IsTopologicallyNilpotent (v' n c - (if n = 0 ∧ c = u then 1 else 0))) ∧
      (∀ c, τ' c ∈ Gr (2 - (degree c : ℤ), -(degree c : ZMod 2))) ∧
      (∀ (n : ℕ) c, v' n c ∈ Gr (-(degree c : ℤ) - 2 * (n : ℤ), -(degree c : ZMod 2))) ∧
      (∀ n c, pt n c ∈ Gr (2 - (degree c : ℤ) - 2 * n, -(degree c : ZMod 2)))) ∧
      ((∀ U ∈ 𝓝 (0 : Chart),
        {j : ℤ × Fin L | (if 0 ≤ j.1 then v' j.1.toNat j.2 else 0) ∉ U}.Finite) ∧
      (∀ U ∈ 𝓝 (0 : Chart), {j : ℤ × Fin L | pt j.1 j.2 ∉ U}.Finite)) ∧
      OrdinaryRulingAtCoefficients u degree dim dual (fun m => ext (F m)) ∧
      pt ∈ formalGermGraph degree u (fun a b => dual (Pi.single a 1) b) (fun m => ext (F m)) ∧
      (fun (n : ℕ) a => pt (n : ℤ) a - (if n = 1 ∧ a = u then 1 else 0)) ∈
        germDisplacements (A := Chart) (fun i => (degree i : ℤ)) := by
  have hθodd : ∀ j, Odd (θ j) ↔ Odd (d (e j)) := by
    intro j
    have h1 : ¬ Odd (2 : ℤ) := by decide
    rw [hθ, Int.odd_sub, Int.even_natCast, ← Nat.not_odd_iff_even]
    simp [h1]
  obtain ⟨U, hUA, hUR, hT2, hcomp, hnb, hnil, hcont, hloop, δ, I, ext, m, hδ, hI, hfin, hB, hm,
    hsum, hextG, -⟩ := exists_chart_twisted_extension tgt e bound hb0 hsup hwtpos hwtfin S deg hs q k
      h hdeg hpole hfib
  obtain ⟨Ψ, ε, hε, hcoef, hmono⟩ := exists_chart_twistHom tgt e bound hb0 hsup θ hθodd A hAmem hA
  have hΨ := chart_twistHom_eventually_zero tgt e bound hb0 hsup θ hθodd A hAmem hA Ψ ε hε hcoef
    δ hδ I hI hB
  have hexA : ∀ a, (((q a).val, k a), (0 : J →₀ ℕ)) ∈ A := fun a =>
    (hAmem _).mpr ⟨(q a).2, hpole a⟩
  have hnil0 : ∀ x : Chart, (Ψ x).coeff 0 = 0 → IsTopologicallyNilpotent x := by
    intro x hx
    refine hnil x ?_
    have h1 := hcoef x 0 rfl fun _ => Nat.zero_le _
    have h2 : chartBulkToM (d := d) e (0 : CIdx[↥QW,d]).2 = 0 := chartBulkToM_zero e
    rw [h2] at h1
    rw [h1]
    exact mul_eq_zero_of_right _ hx
  have hp2 : ∀ c : ℕ, ((2 - (c : ℤ) : ℤ) : ZMod 2) = -(c : ZMod 2) := by
    intro c
    have h1 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [Int.cast_sub, h1, zero_sub, Int.cast_natCast]
  have hp0 : ∀ c n : ℕ, ((-(c : ℤ) - 2 * (n : ℤ) : ℤ) : ZMod 2) = -(c : ZMod 2) := by
    intro c n
    have h1 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [Int.cast_sub, Int.cast_mul, h1, zero_mul, sub_zero, Int.cast_neg, Int.cast_natCast]
  choose τ' hτG hτΨ hτf using fun c => exists_chart_element_of_family tgt e bound hb0 hsup θ A hA Ψ
    hAmem hθ hdegC hmono hΨ δ hδ I hI hB hfin (2 - (degree c : ℤ)) (fun _ => hcomp _)
    (fun s => b.repr (τ s) c) (fun s hs => by rw [hτA s hs, map_zero, Finsupp.zero_apply])
    (fun a ha => hτdeg a c ha)
  choose v' hvG hvΨ hvf using fun (n : ℕ) c => exists_chart_element_of_family tgt e bound hb0 hsup θ
    A hA Ψ hAmem hθ hdegC hmono hΨ δ hδ I hI hB hfin (-(degree c : ℤ) - 2 * (n : ℤ))
    (fun _ => hcomp _) (fun s => b.repr ((v s).coeff n) c)
    (fun s hs => by rw [hvA s hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
    (fun a ha => hvdeg a n c ha)
  simp only [hp2] at hτG
  simp only [hp0] at hvG
  have hzero : (0 : (Λ × ℤ) × (J →₀ ℕ)) ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good 0 :=
    ⟨(familyTwist θ A hA).K.zero_mem, (familyTwist θ A hA).good_zero⟩
  have hτn : ∀ c, IsTopologicallyNilpotent (τ' c) := fun c => hnil0 _ (by
    rw [hτΨ c, TwistSeries.ofFun_coeff, ite_eq_left hzero, hτ0, map_zero, Finsupp.zero_apply])
  have hvn : ∀ n c, IsTopologicallyNilpotent (v' n c - (if n = 0 ∧ c = u then 1 else 0)) := by
    intro n c
    refine hnil0 _ ?_
    have h1 : ∀ x y : Chart, (Ψ (x - y)).coeff 0 = (Ψ x).coeff 0 - (Ψ y).coeff 0 := by
      intro x y
      rw [map_sub, sub_eq_add_neg, TwistSeries.coeff_add, TwistSeries.coeff_neg, sub_eq_add_neg]
    rw [h1, hvΨ n c, TwistSeries.ofFun_coeff, ite_eq_left hzero, hv0, Polynomial.coeff_one, ← hbu]
    by_cases hn : n = 0
    · by_cases hc : c = u
      · rw [ite_eq_left hn, ite_eq_left ⟨hn, hc⟩, map_one, TwistSeries.coeff_one,
          ite_eq_left rfl, hc, Module.Basis.repr_self, Finsupp.single_eq_same, sub_self]
      · rw [ite_eq_left hn, ite_eq_right fun h => hc h.2, map_zero, TwistSeries.coeff_zero,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hc, sub_zero]
    · rw [ite_eq_right hn, ite_eq_right fun h => hn h.1, map_zero, Finsupp.zero_apply, map_zero,
        TwistSeries.coeff_zero, sub_zero]
  have hvloop : ∀ V ∈ 𝓝 (0 : Chart),
      {j : ℤ × Fin L | (if 0 ≤ j.1 then v' j.1.toNat j.2 else 0) ∉ V}.Finite := by
    refine hloop (fun c => (degree c : ℤ)) 0 (fun _ c => -(degree c : ZMod 2))
      (fun l c => if 0 ≤ l then v' l.toNat c else 0) fun l c => ?_
    by_cases hl : 0 ≤ l
    · have h1 := hvG l.toNat c
      rw [Int.toNat_of_nonneg hl] at h1
      simp only [ite_eq_left hl, zero_sub]
      exact h1
    · simp only [ite_eq_right hl]
      exact AddSubgroup.zero_mem _
  have hvfin : ∀ V ∈ 𝓝 (0 : Chart), {j : ℕ × Fin L | v' j.1 j.2 ∉ V}.Finite := by
    intro V hV
    refine ((hvloop V hV).preimage (f := fun j : ℕ × Fin L => ((j.1 : ℤ), j.2)) ?_).subset ?_
    · intro x _ y _ hxy
      have h1 : ((x.1 : ℤ), x.2) = ((y.1 : ℤ), y.2) := hxy
      exact Prod.ext (Int.ofNat_inj.mp (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
    · intro j hj
      simpa using hj
  have hextgr : ∀ w (x : S), x ∈ gS.grading w → ext x ∈ Gr w := by
    rintro ⟨w, p⟩ x hx
    have h1 := (hgS (w, p) x).mp hx
    by_cases hp : p = 0
    · subst hp
      exact hextG w x fun a ha => congrArg Prod.fst (h1 a ha)
    · have h2 : x = 0 := by
        apply Subtype.ext
        ext a
        by_contra ha
        exact hp (congrArg Prod.snd (h1 a ha)).symm
      rw [h2, map_zero]
      exact AddSubgroup.zero_mem _
  have hrul' : OrdinaryRulingAtCoefficients u degree dim dual fun m => ext (F m) := by
    refine ((ordinaryRulingOnFormalGerm_iff u degree dim dual F).mp hrul).2 Chart ?_ ext hextgr
    refine ⟨hnb, hcomp, fun c => ?_, fun w x hx => ?_⟩
    · have h1 : (1 : Chart) ∈ Gr ((0, 0) : ℤ × ZMod 2) :=
        (chartSubalgebraGradedRing (tgt := tgt) (degC := degC) e bound hb0 hsup).one_mem
      rw [Algebra.algebraMap_eq_smul_one]
      refine (mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mpr ?_
      exact Submodule.smul_mem _ c ((mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp h1)
    · exact Subtype.ext (chart_odd_square_zero tgt e bound hb0 hsup w x hx)
  let cf : D → S →+ ℂ := fun a =>
    { toFun := fun x => x.val.coeff a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨pt, h1, h2, h3, h4, h5⟩ := exists_graphPoint_familyValue θ A hA Ψ hΨ
    (fun a => ((q a).val, k a)) (fun a => Complex.exp (h * (k a : ℂ)))
    (by simp) (by simp) hexA hfib cf (ext : S →+ Chart)
    (fun x s => chart_twistHom_extension tgt e bound hb0 hsup θ A hA Ψ hmono hΨ q k _
      (fun a => Complex.exp_ne_zero _) hexA hfib m hm (fun a => x.val.coeff a) (hsum x) s)
    u degree dim dual F hrul' b Sol hS0 hS τ v hτ0 τ' v' hτΨ hvΨ hτG hτn hvG hvn hvfin
  refine ⟨U, hUA, hUR, hT2, ext, τ', v', pt, I, ⟨hnb, hcomp, fun V hV => ?_, hcont⟩,
    ⟨hextgr, hextG, fun x => ⟨fun a => x.val.coeff a • m a, fun a => ?_, hsum x⟩⟩,
    ⟨hτf, hvf, fun n c => ?_⟩, ⟨hτn, hvn, hτG, hvG, h3⟩, ⟨hvloop, h4⟩, hrul', h1, h2⟩
  · obtain ⟨n, -, hn⟩ := hB.mem_iff.mp hV
    exact ⟨n, hn⟩
  · have h6 : ((x.val.coeff a • m a : Chart) : ↥tgt.algebra) =
        x.val.coeff a • (m a : ↥tgt.algebra) := rfl
    rw [h6, map_smul, hm a, smul_smul, mul_comm]
    simp
  · obtain ⟨f, hf, hfs⟩ := chart_homogeneous_eq_sum tgt e bound hb0 hsup θ hθodd A hAmem hA Ψ ε hε
      hcoef hmono δ hδ I hI hB hfin _ _ (hcomp _) (pt n c) (h3 n c)
    refine ⟨f, fun a => ?_, hfs⟩
    rw [hf a, h5, hcz]

end HodgeAtoms
