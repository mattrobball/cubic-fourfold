module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series
public import HodgeAtoms.Nodes.change.direct_sum_series_is_unit
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport

/-!
# The inverse Todd operation of `gw_nodal_grr.grr_regular_embedding`

Work in progress toward the conjunct `∃! T, inverse T` of
`HodgeAtoms.Stack.grrRegularEmbedding`: for a graded endomorphism operation `td` of the total
rational Chow group of a separated finite-type Deligne-Mumford stack whose degree-zero part is
the identity, there is exactly one two-sided inverse for graded composition.

The proof identifies the graded operators with a power series of endomorphisms of the direct
sum (`grrPhi`), where the product is power-series multiplication (`grrPhi_product`) and the
identity is `1` (`grrPhi_unit`); the inverse exists by
`HodgeAtoms.directSum_series_isUnit_of_zero_eq_id` and is unique. `grrHomog_inv` shows that the
inverse of a homogeneous series with identity constant term is again homogeneous, which is what
lets the inverse be read back as a graded operator (`grrPhi_psi`).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators IsMulCommutative

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

/-- Graded endomorphisms of the total rational Chow group. -/
abbrev GrrOps (X : StackOver (Spec (CommRingCat.of k))) : Type (u + 1) :=
  ∀ (j : ℕ) (m : ℤ), rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup X.X (m - (j : ℤ))

/-- Graded composition with the degree transports. -/
def grrProduct {X : StackOver (Spec (CommRingCat.of k))} (A B : GrrOps X) (d : ℕ) (m : ℤ) :
    rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup X.X (m - (d : ℤ)) :=
  ∑ j : Fin (d + 1), (rationalChowReindex (X := X.X)
    (show m - (j.val : ℤ) - ((d - j.val : ℕ) : ℤ) = m - (d : ℤ) by omega)).comp
    ((A (d - j.val) (m - (j.val : ℤ))).comp (B j.val m))

/-- The identity for graded composition. -/
def grrUnit {X : StackOver (Spec (CommRingCat.of k))} (d : ℕ) (m : ℤ) :
    rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup X.X (m - (d : ℤ)) :=
  if hd : d = 0 then rationalChowReindex (X := X.X) (show m = m - (d : ℤ) by omega) else 0

/-- A two-sided inverse of `td` for graded composition. -/
def grrInverse {X : StackOver (Spec (CommRingCat.of k))} (td T : GrrOps X) : Prop :=
  ∀ d m x, grrProduct T td d m x = grrUnit d m x ∧
    grrProduct td T d m x = grrUnit d m x

/-- The graded operators as a power series of endomorphisms of the direct sum. -/
def grrPhi {X : StackOver (Spec (CommRingCat.of k))} (A : GrrOps X) :
    PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))) :=
  PowerSeries.mk fun j => DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (j : ℤ))).comp (A j m)

/-- The inverse of `grrPhi` on homogeneous series, read componentwise. -/
def grrPsi {X : StackOver (Spec (CommRingCat.of k))}
    (S : PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) : GrrOps X :=
  fun j m => (DirectSum.component ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (j : ℤ))).comp
    ((PowerSeries.coeff j S).comp (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m))

/-- The one-index degree of a homogeneous endomorphism. -/
def GrrHomogEnd {X : StackOver (Spec (CommRingCat.of k))} (j : ℕ)
    (f : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))) : Prop :=
  ∀ (m : ℤ) (x : rationalChowGroup X.X m), ∃ y : rationalChowGroup X.X (m - (j : ℤ)),
    f (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (j : ℤ)) y

/-- A power series all of whose coefficients are homogeneous. -/
def GrrHomog {X : StackOver (Spec (CommRingCat.of k))}
    (S : PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) : Prop :=
  ∀ j, GrrHomogEnd j (PowerSeries.coeff j S)

namespace GrrHomogEnd

variable {X : StackOver (Spec (CommRingCat.of k))}

theorem lof_cast {a b : ℤ} (h : a = b) (z : rationalChowGroup X.X a) :
    DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) a z =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) b
        (cast (congrArg (rationalChowGroup X.X) h) z) := by
  cases h
  rfl

theorem zero (j : ℕ) : GrrHomogEnd (X := X) j
    (0 : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))) := by
  intro m x
  exact ⟨0, by simp⟩

theorem one : GrrHomogEnd (X := X) 0
    (1 : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))) := by
  intro m x
  have h : m = m - ((0 : ℕ) : ℤ) := by omega
  exact ⟨cast (congrArg (rationalChowGroup X.X) h) x, by
    rw [show (1 : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x from rfl]
    exact lof_cast h x⟩

theorem add {j : ℕ} {f g : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))}
    (hf : GrrHomogEnd j f) (hg : GrrHomogEnd j g) : GrrHomogEnd j (f + g) := by
  intro m x
  obtain ⟨y, hy⟩ := hf m x
  obtain ⟨z, hz⟩ := hg m x
  exact ⟨y + z, by rw [LinearMap.add_apply, hy, hz, map_add]⟩

theorem neg {j : ℕ} {f : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))}
    (hf : GrrHomogEnd j f) : GrrHomogEnd j (-f) := by
  intro m x
  obtain ⟨y, hy⟩ := hf m x
  exact ⟨-y, by rw [LinearMap.neg_apply, hy, map_neg]⟩

theorem sum {ι : Type*} (s : Finset ι)
    (F : ι → Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))
    {j : ℕ} (h : ∀ i ∈ s, GrrHomogEnd j (F i)) : GrrHomogEnd j (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (X := X) j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_add_eq_zero {j : ℕ} {f g : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))}
    (h : f + g = 0) (hg : GrrHomogEnd j g) : GrrHomogEnd j f := by
  intro m x
  obtain ⟨y, hy⟩ := hg m x
  refine ⟨-y, ?_⟩
  have h' := congrArg (fun e : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)) =>
    e (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x)) h
  rw [LinearMap.add_apply, hy, LinearMap.zero_apply] at h'
  rw [eq_neg_of_add_eq_zero_left h', map_neg]

theorem mul {a b : ℕ} {f g : Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))}
    (hf : GrrHomogEnd a f) (hg : GrrHomogEnd b g) : GrrHomogEnd (a + b) (f * g) := by
  intro m x
  obtain ⟨y, hy⟩ := hg m x
  obtain ⟨z, hz⟩ := hf (m - (b : ℤ)) y
  have h : (m - (b : ℤ)) - (a : ℤ) = m - ((a + b : ℕ) : ℤ) := by omega
  exact ⟨cast (congrArg (rationalChowGroup X.X) h) z, by
    rw [mul_apply_eq_comp, hy, hz]
    exact lof_cast h z⟩

end GrrHomogEnd

theorem grrPhi_coeff_lof {X : StackOver (Spec (CommRingCat.of k))} (A : GrrOps X) (j : ℕ) (m : ℤ)
    (x : rationalChowGroup X.X m) :
    PowerSeries.coeff j (grrPhi A)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (j : ℤ)) (A j m x) := by
  simp only [grrPhi, PowerSeries.coeff_mk, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The antidiagonal sum in the order used by graded composition. -/
theorem sum_antidiagonal_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) (d : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p =
      ∑ j : Fin (d + 1), f (d - j.val, j.val) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f (a, b))]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (d - i, i)) (d + 1)]
  rw [← Finset.sum_range_reflect (fun i => f (d - i, i)) (d + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ d := by simpa using hj
  rw [show d + 1 - 1 - j = d - j by omega, show d - (d - j) = j by omega]


/-- Evaluation of the graded-composition unit on an element. -/
theorem grrUnit_apply {X : StackOver (Spec (CommRingCat.of k))} (d : ℕ) (m : ℤ)
    (x : rationalChowGroup X.X m) :
    grrUnit (X := X) d m x =
      if hd : d = 0 then
        rationalChowReindex (X := X.X) (show m = m - (d : ℤ) by omega) x else 0 := by
  rw [grrUnit]
  split_ifs with hd
  · rfl
  · rfl

theorem grrProduct_apply {X : StackOver (Spec (CommRingCat.of k))} (A B : GrrOps X) (d : ℕ)
    (m : ℤ) (x : rationalChowGroup X.X m) :
    grrProduct A B d m x =
      ∑ j : Fin (d + 1), rationalChowReindex (X := X.X)
        (show m - (j.val : ℤ) - ((d - j.val : ℕ) : ℤ) = m - (d : ℤ) by omega)
        (A (d - j.val) (m - (j.val : ℤ)) (B j.val m x)) := by
  rw [grrProduct, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

theorem grrPhi_product {X : StackOver (Spec (CommRingCat.of k))} (A B : GrrOps X) :
    grrPhi (grrProduct A B) = grrPhi A * grrPhi B := by
  apply PowerSeries.ext
  intro d
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  rw [grrPhi_coeff_lof, PowerSeries.coeff_mul]
  rw [LinearMap.sum_apply]
  have hsum := sum_antidiagonal_eq_sum_fin
    (fun p : ℕ × ℕ => (PowerSeries.coeff p.1 (grrPhi A) * PowerSeries.coeff p.2 (grrPhi B))
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x)) d
  rw [hsum]
  rw [grrProduct_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_apply_eq_comp, grrPhi_coeff_lof, grrPhi_coeff_lof, ← cast_eq_rationalChowReindex]
  exact (GrrHomogEnd.lof_cast
    (show m - (j.val : ℤ) - ((d - j.val : ℕ) : ℤ) = m - (d : ℤ) by omega)
    (A (d - j.val) (m - (j.val : ℤ)) (B j.val m x))).symm

theorem grrPhi_unit {X : StackOver (Spec (CommRingCat.of k))} :
    grrPhi (grrUnit (X := X)) = 1 := by
  apply PowerSeries.ext
  intro d
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  rw [grrPhi_coeff_lof]
  cases d with
  | zero =>
    have h0 : grrUnit (X := X) 0 m = rationalChowReindex (X := X.X)
        (show m = m - ((0 : ℕ) : ℤ) by omega) := by
      rw [grrUnit]
      exact dif_pos rfl
    rw [h0, PowerSeries.coeff_one, if_pos rfl]
    change DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - ((0 : ℕ) : ℤ))
        (rationalChowReindex (X := X.X) (show m = m - ((0 : ℕ) : ℤ) by omega) x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x
    rw [← cast_eq_rationalChowReindex]
    exact (GrrHomogEnd.lof_cast (show m = m - ((0 : ℕ) : ℤ) by simp) x).symm
  | succ d =>
    rw [grrUnit]
    simp only [Nat.succ_ne_zero, dif_neg, not_false_eq_true]
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d)]
    simp

theorem grrPhi_injective {X : StackOver (Spec (CommRingCat.of k))} :
    Function.Injective (grrPhi (X := X)) := by
  intro A B h
  funext j m
  apply LinearMap.ext
  intro x
  have h2 := congrArg (fun S : PowerSeries
      (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))) =>
    PowerSeries.coeff j S (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x)) h
  simp only [grrPhi_coeff_lof] at h2
  have h3 := congrArg (DirectSum.component ℚ ℤ (fun d => rationalChowGroup X.X d)
    (m - (j : ℤ))) h2
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self] at h3
  exact h3

theorem grrPsi_phi {X : StackOver (Spec (CommRingCat.of k))} (A : GrrOps X) :
    grrPsi (grrPhi A) = A := by
  funext j m
  apply LinearMap.ext
  intro x
  simp only [grrPsi, LinearMap.comp_apply, grrPhi_coeff_lof, DirectSum.component.lof_self]

theorem grrEq_of_phi_eq {X : StackOver (Spec (CommRingCat.of k))} {A B : GrrOps X}
    (h : grrPhi A = grrPhi B) : A = B := by
  have h' := congrArg grrPsi h
  rwa [grrPsi_phi, grrPsi_phi] at h'

theorem grrHomog_phi {X : StackOver (Spec (CommRingCat.of k))} (A : GrrOps X) :
    GrrHomog (grrPhi A) := by
  intro j m x
  exact ⟨A j m x, grrPhi_coeff_lof A j m x⟩

theorem grrPhi_psi {X : StackOver (Spec (CommRingCat.of k))}
    {S : PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))}
    (hS : GrrHomog S) : grrPhi (grrPsi S) = S := by
  apply PowerSeries.ext
  intro j
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  rw [grrPhi_coeff_lof]
  obtain ⟨y, hy⟩ := hS j m x
  have hy' : y = DirectSum.component ℚ ℤ (fun d => rationalChowGroup X.X d) (m - (j : ℤ))
      (PowerSeries.coeff j S (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x)) := by
    rw [hy, DirectSum.component.lof_self]
  rw [show grrPsi S j m x = y by
    rw [grrPsi]
    simp only [LinearMap.comp_apply]
    rw [hy']]
  exact hy.symm

theorem grrHomog_inv {X : StackOver (Spec (CommRingCat.of k))}
    {u v : PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))}
    (hu : GrrHomog u) (h0 : PowerSeries.coeff 0 u = 1) (h : u * v = 1) : GrrHomog v := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      have hv0 : PowerSeries.coeff 0 v = 1 := by
        have hc := congrArg (PowerSeries.coeff 0) h
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0,
          PowerSeries.coeff_one, if_pos rfl] at hc
        simpa using hc
      rw [hv0]
      exact GrrHomogEnd.one
    | succ d =>
      have hc := congrArg (PowerSeries.coeff (d + 1)) h
      rw [PowerSeries.coeff_mul] at hc
      have hsplit : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
            (fun q => PowerSeries.coeff q.1 u * PowerSeries.coeff q.2 v) p) =
          PowerSeries.coeff 0 u * PowerSeries.coeff (d + 1) v +
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
              PowerSeries.coeff (p.1 + 1) u * PowerSeries.coeff p.2 v := by
        rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
        congr 1
      rw [hsplit, h0, one_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d)] at hc
      have hle : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, p.2 ≤ d := by
        intro p hp
        have := (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).1 hp
        omega
      have hsum : GrrHomogEnd (d + 1)
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff (p.1 + 1) u * PowerSeries.coeff p.2 v) := by
        apply GrrHomogEnd.sum
        intro p hp
        have h1 : GrrHomogEnd (p.1 + 1) (PowerSeries.coeff (p.1 + 1) u) := hu (p.1 + 1)
        have hp' : p.1 + p.2 = d :=
          (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).1 hp
        have h2 : GrrHomogEnd p.2 (PowerSeries.coeff p.2 v) := ih p.2 (by omega)
        have hmul := GrrHomogEnd.mul h1 h2
        rwa [show p.1 + 1 + p.2 = d + 1 by omega] at hmul
      exact GrrHomogEnd.of_add_eq_zero hc hsum


/-- Value-level characterization of a two-sided inverse for graded composition. -/
theorem grrInverse_iff_apply {X : StackOver (Spec (CommRingCat.of k))} (td T : GrrOps X) :
    grrInverse td T ↔
      ∀ (d : ℕ) (m : ℤ) (x : rationalChowGroup X.X m),
        (∑ j : Fin (d + 1), rationalChowReindex (X := X.X)
            (show m - (j.val : ℤ) - ((d - j.val : ℕ) : ℤ) = m - (d : ℤ) by omega)
            (T (d - j.val) (m - (j.val : ℤ)) (td j.val m x))) =
          (if hd : d = 0 then
            rationalChowReindex (X := X.X) (show m = m - (d : ℤ) by omega) x else 0) ∧
        (∑ j : Fin (d + 1), rationalChowReindex (X := X.X)
            (show m - (j.val : ℤ) - ((d - j.val : ℕ) : ℤ) = m - (d : ℤ) by omega)
            (td (d - j.val) (m - (j.val : ℤ)) (T j.val m x))) =
          (if hd : d = 0 then
            rationalChowReindex (X := X.X) (show m = m - (d : ℤ) by omega) x else 0) := by
  constructor <;> intro h d m x
  · have h' := h d m x
    constructor
    · have hh := h'.1
      rw [grrProduct_apply, grrUnit_apply] at hh
      exact hh
    · have hh := h'.2
      rw [grrProduct_apply, grrUnit_apply] at hh
      exact hh
  · have h' := h d m x
    constructor
    · rw [grrProduct_apply, grrUnit_apply]
      exact h'.1
    · rw [grrProduct_apply, grrUnit_apply]
      exact h'.2

theorem grrInverse_existsUnique {X : StackOver (Spec (CommRingCat.of k))} (td : GrrOps X)
    (hzero : ∀ d, td 0 d = (by simp : d = d - ((0 : ℕ) : ℤ)) ▸
      (LinearMap.id : rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup X.X d)) :
    ∃! T, grrInverse td T := by
  have hid : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a)) :
        rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X b) x =
        cast (congrArg (rationalChowGroup X.X) h) x := by
    intro a b h x
    cases h
    rfl
  have h0 : PowerSeries.coeff 0 (grrPhi td) = 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    rw [grrPhi, PowerSeries.coeff_mk]
    rw [DirectSum.toModule_lof]
    change DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - ((0 : ℕ) : ℤ)) (td 0 m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x
    rw [hzero m, hid]
    exact (GrrHomogEnd.lof_cast (show m = m - ((0 : ℕ) : ℤ) by simp) x).symm
  have hunit : IsUnit (grrPhi td) :=
    HodgeAtoms.directSum_series_isUnit_of_zero_eq_id
      (fun m => rationalChowGroup X.X m) td hzero
  obtain ⟨u, hu⟩ := hunit
  have hu' : (u : PowerSeries (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) =
      grrPhi td := hu
  have h0u : PowerSeries.coeff 0 (↑u : PowerSeries
      (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) = 1 := by
    rw [hu']
    exact h0
  have huHom : GrrHomog (↑u : PowerSeries
      (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) := by
    rw [hu']
    exact grrHomog_phi td
  have hv : GrrHomog (↑u⁻¹ : PowerSeries
      (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m)))) :=
    grrHomog_inv huHom h0u (Units.mul_inv u)
  refine ⟨grrPsi ↑u⁻¹, ?_, ?_⟩
  · have h1 : grrProduct (grrPsi ↑u⁻¹) td = grrUnit := by
      apply grrEq_of_phi_eq
      rw [grrPhi_product, grrPhi_psi hv, grrPhi_unit, ← hu']
      exact Units.inv_mul u
    have h2 : grrProduct td (grrPsi ↑u⁻¹) = grrUnit := by
      apply grrEq_of_phi_eq
      rw [grrPhi_product, grrPhi_psi hv, grrPhi_unit, ← hu']
      exact Units.mul_inv u
    intro d m x
    exact ⟨congrArg (fun A : GrrOps X => A d m x) h1,
      congrArg (fun A : GrrOps X => A d m x) h2⟩
  · intro T hT
    apply grrEq_of_phi_eq
    rw [grrPhi_psi hv]
    have hTT : grrProduct td T = grrUnit := by
      funext d m
      apply LinearMap.ext
      intro x
      exact (hT d m x).2
    have h2 : grrPhi td * grrPhi T = 1 := by
      rw [← grrPhi_product, hTT, grrPhi_unit]
    have h3 : (((u⁻¹ : _ˣ) : PowerSeries
        (Module.End ℚ (DirectSum ℤ (fun m => rationalChowGroup X.X m))))) *
        (grrPhi td * grrPhi T) = ↑u⁻¹ := by
      rw [h2, mul_one]
    rw [← mul_assoc, ← hu', Units.inv_mul, one_mul] at h3
    exact h3

/-- The zeroth Todd operation of a constant-rank finite locally free module is the identity
on every degree of the rational Chow group. -/
theorem grrTodd_zero_eq_id {X : StackOver (Spec (CommRingCat.of k))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (N : StackFiniteLocallyFreeModule X.X) (r : ℕ)
    (hN : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (N.pullback x).rank t = r) :
    ∀ d, (dmStackChernCharacter X hX).2.1 N r hN 0 d =
      (by simp : d = d - ((0 : ℕ) : ℤ)) ▸
        (LinearMap.id : rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup X.X d) := by
  intro d
  apply LinearMap.ext
  intro γ
  have hid : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a)) :
        rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X b) x =
        cast (congrArg (rationalChowGroup X.X) h) x := by
    intro a b h x
    cases h
    rfl
  rw [hid]
  rw [(dmStackChernCharacter_def X hX).2.1 N r hN 0 d]
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun i : Fin r =>
      chernOperationTotal X hX N r hN (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute X hX N N r r hN hN (a + 1) (b + 1)
  rw [chernPolynomialOperation_apply]
  have hP : (bernoulli'PowerSeries ℚ).multiplicativeSequence r 0 = MvPolynomial.C 1 := by
    rw [PowerSeries.multiplicativeSequence_zero_right,
      TauCeti.constantCoeff_bernoulli'PowerSeries, one_pow]
  rw [hP, MvPolynomial.aeval_C, map_one]
  simp
  have hcomp : ∀ {a b : ℤ} (h : b = a) (x : rationalChowGroup X.X b),
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup X.X d) a
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) b x) =
        cast (congrArg (rationalChowGroup X.X) h) x := by
    intro a b h x
    cases h
    simpa using DirectSum.component.lof_self ℚ a x
  exact hcomp (by simp) γ


end HodgeAtoms.Stack
