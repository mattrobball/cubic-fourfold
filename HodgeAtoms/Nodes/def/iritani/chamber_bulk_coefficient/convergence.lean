module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convolution
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.filtration
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Filter Topology
namespace HodgeAtoms.BlowupCoefficientRings

local notation "PosIdx" => {a : ℕ // 0 < a}
variable {J : Type} [LinearOrder J] (e : J ≃ PosIdx) (d : J → ℕ)
local notation "D" => (d ∘ e.symm)
variable {M : Type} [AddCommMonoid M] {deg : M →+ ℤ} {wt : M →+ ℝ}
  (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) M deg wt (d ∘ e.symm))
variable {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
  (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)

include hG in
theorem chamberBulk_finite_level_test (hfin : ∀ B : ℝ, {c | wt c < B}.Finite) (n : ℕ) :
    ∃ U : Set (M × (J →₀ ℕ)), U.Finite ∧
      ∀ x : (coneBulkCompletedAlgebra data), (∀ p ∈ U, chamberBulkCoefficient e d data x p.1 p.2 = 0) → x ∈ F n := by
  obtain ⟨V,hV,htest⟩ := coneBulk_finite_level_test data hfin n
  let E := fun ν : ({a : PosIdx // Even (D a)} →₀ ℕ) × Finset {a : PosIdx // Odd (D a)} =>
    ν.1.sum (fun i k => Finsupp.single (e.symm i.val) k) +
      ∑ i ∈ ν.2, Finsupp.single (e.symm i.val) 1
  refine ⟨_,hV.image (fun p => (p.1,E p.2)),?_⟩
  intro x hx
  apply (isActualConeBulkStructure_filtration_iff data _ G P F hG n x).mpr
  apply htest x
  intro p hp
  have hh : chamberBulkCoefficient e d data x p.1 (E p.2) = 0 :=
    hx _ ⟨p,hp,rfl⟩
  rw [chamberBulkCoefficient_enumerated] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by simp [bulkKoszulSign_pow_eq])

include hG in
theorem chamberBulkCoefficient_tsum [TopologicalSpace (coneBulkCompletedAlgebra data)] [IsTopologicalAddGroup (coneBulkCompletedAlgebra data)]
    (hopen : ∀ n, IsOpen (F n : Set (coneBulkCompletedAlgebra data))) {ι : Type*} {f : ι → (coneBulkCompletedAlgebra data)} (hf : Summable f)
    (c : M) (m : J →₀ ℕ) :
    (Function.support fun i => chamberBulkCoefficient e d data (f i) c m).Finite ∧
    chamberBulkCoefficient e d data (∑' i, f i) c m =
      ∑ᶠ i, chamberBulkCoefficient e d data (f i) c m := by
  let g : (coneBulkCompletedAlgebra data) →+ ℂ :=
    { toFun := fun x => chamberBulkCoefficient e d data x c m
      map_zero' := by rw [chamberBulkCoefficient_def]; split <;> simp
      map_add' := by
        intro x y
        simp only [chamberBulkCoefficient_def, map_add, mul_add]
        split <;> simp }
  refine finite_support_and_finsum_of_open_kernel g ?_ hf
  let ν := ((Finsupp.domCongr e m).subtypeDomain (fun a => Even (D a)),
    (Finsupp.domCongr e m).support.subtype (fun a => Odd (D a)))
  let n := coneBulkCoefficientLevel wt c ν
  refine mem_of_superset ((hopen n).mem_nhds (F n).zero_mem) fun x hx => ?_
  change chamberBulkCoefficient e d data x c m = 0
  rw [chamberBulkCoefficient_def]
  split
  · rfl
  · have hh : coneBulkCoefficient data c ν x = 0 :=
      coneBulkCoefficient_eq_zero_of_mem_filtration data AlgEquiv.refl G P F hG c ν x hx
    rw [hh, mul_zero]

theorem chamber_topologicallyNilpotent {L : Type} [AddCommGroup L]
    (C : AddSubmonoid L) {degC : C →+ ℤ} {wtC : C →+ ℝ}
    (hpos : ∀ c, c ≠ 0 → 0 < wtC c) (hfin : ∀ B : ℝ, {c | wtC c < B}.Finite)
    (A : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C degC wtC D)
    [TopologicalSpace (coneBulkCompletedAlgebra A)]
    {gr : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra A)}
    {par : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra A)}
    {I : ℕ → Ideal (coneBulkCompletedAlgebra A)}
    (h : IsActualConeBulkStructure A AlgEquiv.refl gr par I)
    (hI : ∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra A), ∃ n, (I n : Set _) ⊆ U)
    (x : coneBulkCompletedAlgebra A) (hx : chamberBulkCoefficient e d A x 0 0 = 0) :
    IsTopologicallyNilpotent x := by
  let := (nonempty_hasAntidiagonal_of_weight wtC hpos hfin).some
  have hA := finite_decompositions_prod C (⊤ : AddSubmonoid (J →₀ ℕ))
    (finite_decompositions_of_energy C wtC hpos hfin) (fun m _ => finite_decompositions_finsupp m)
  obtain ⟨φ,_,hφ⟩ := exists_chamberSeries e d C hA A
  have hc : ∀ (y : coneBulkCompletedAlgebra A) (c : C) m,
      (φ y).coeff (c.val,m) = chamberBulkCoefficient e d A y c m := by
    intro y c m
    exact hφ y c m
  have hz : (φ x).coeff 0 = 0 := (hc x 0 0).trans hx
  have hev : ∀ (c : C) m, ∀ᶠ k : ℕ in atTop, chamberBulkCoefficient e d A (x^k) c m = 0 := by
    intro c m
    have hT := TwistSeries.eventually_coeff_pow_zero
      (T := familyTwist (fun j => 2 - (d j : ℤ)) (C.prod ⊤) hA)
      (fun s hs => by
        simp only [familyTwist_mem_K] at hs ⊢
        exact hA s hs) (φ x) hz (c.val,m)
    exact hT.mono fun k hk => by rw [← hc, map_pow]; exact hk
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨n,hn⟩ := hI U hU
  obtain ⟨V,hV,htest⟩ := chamberBulk_finite_level_test e d A h hfin n
  have hall : ∀ᶠ k : ℕ in atTop, ∀ p ∈ V, chamberBulkCoefficient e d A (x^k) p.1 p.2 = 0 :=
    hV.eventually_all.mpr fun p _ => hev p.1 p.2
  exact hall.mono fun k hk => hn (htest _ hk)

end HodgeAtoms.BlowupCoefficientRings
