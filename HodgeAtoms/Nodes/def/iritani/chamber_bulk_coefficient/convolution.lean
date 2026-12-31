module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.bounded_prodlist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Tactic

public noncomputable section
open scoped Classical
namespace HodgeAtoms.BlowupCoefficientRings

local notation "PosIdx" => {a : ℕ // 0 < a}
variable {J : Type} [LinearOrder J] (e : J ≃ PosIdx) (d : J → ℕ)
local notation "D" => (d ∘ e.symm)
local notation "Idx" => (({a : PosIdx // Even (D a)} →₀ ℕ) × Finset {a : PosIdx // Odd (D a)})
local notation "E" => (fun ν : Idx => (Finsupp.sum (Prod.fst ν) (fun n k => Finsupp.single (e.symm (Subtype.val n)) k) +
  ∑ n ∈ Prod.snd ν, Finsupp.single (e.symm (Subtype.val n)) 1 : J →₀ ℕ))
local notation "θ" => (fun j : J => 2 - (d j : ℤ))
local notation "σ" => (fun ν : Idx => bulkKoszulSign θ
  (List.get (List.map (fun n => e.symm (Subtype.val n)) (Finset.sort (Prod.snd ν) (· ≤ ·)))))

omit [LinearOrder J] in
theorem chamberExponent_range (m : J →₀ ℕ) :
    m ∈ Set.range E ↔ ∀ j, Odd (θ j) → m j ≤ 1 := by
  rw [mem_range_enumerationExponent_iff]
  have hp : ∀ j, Odd (θ j) ↔ Odd (d j) := by
    intro j
    simp [Int.odd_sub, show ¬ Odd (2 : ℤ) by decide, Int.even_natCast]
  constructor
  · intro h j hj
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      h (e j) (by simpa using (hp j).mp hj)
  · exact fun h a ha => h _ ((hp _).mpr ha)

theorem chamberBulkCoefficient_enumerated {M : Type} [AddCommMonoid M]
    {deg : M →+ ℤ} {wt : M →+ ℝ}
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) M deg wt D)
    (x : coneBulkCompletedAlgebra data) (c : M) (ν : Idx) :
    chamberBulkCoefficient e d data x c (E ν) =
      (σ ν : ℂ) * coneBulkCoefficient data c ν x := by
  have hgood := (mem_range_enumerationExponent_iff D e.symm (E ν)).mp ⟨ν, rfl⟩
  have hn : ¬ ∃ a, Odd (d a) ∧ 1 < E ν a := by
    rintro ⟨a, ha, h⟩
    obtain ⟨b, rfl⟩ := e.symm.surjective a
    exact (hgood b ha).not_gt h
  have hi : ((Finsupp.domCongr e (E ν)).subtypeDomain (fun a => Even (D a)),
      (Finsupp.domCongr e (E ν)).support.subtype (fun a => Odd (D a))) = ν := by
    apply Prod.ext
    · apply Finsupp.ext
      intro a
      simp only [Finsupp.subtypeDomain_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      exact enumerationExponent_apply_even D e.symm ν a
    · apply Finset.ext
      intro a
      simp only [Finset.mem_subtype, Finsupp.mem_support_iff, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply]
      rw [enumerationExponent_apply_odd D e.symm ν a]
      simp
  rw [chamberBulkCoefficient_def, ite_eq_right hn, hi]
  exact congrArg (fun k : ℤ => (k : ℂ) * coneBulkCoefficient data c ν x)
    (bulkKoszulSign_enum_eq D e θ (fun j => by simp) ν)

variable {L : Type} [AddCommGroup L] (C : AddSubmonoid L)
    (hA : ∀ x ∈ C.prod ⊤, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ C.prod ⊤ ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
local notation "T" => (familyTwist θ (C.prod ⊤) hA)

theorem chamber_sum_anti [Finset.HasAntidiagonal C] (c : C) (ν : Idx)
    (f : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) → ℂ) :
    ∑ p ∈ (T).anti (c.val, E ν), f p =
      ∑ b ∈ Finset.antidiagonal c, ∑ q ∈ Finset.antidiagonal ν.1, ∑ s ∈ ν.2.powerset,
        f ((b.1.val, E (q.1, s)), (b.2.val, E (q.2, ν.2 \ s))) := by
  let S := Finset.antidiagonal c ×ˢ (Finset.antidiagonal ν.1 ×ˢ ν.2.powerset)
  let g := fun p : (C × C) × ((({a : PosIdx // Even (D a)} →₀ ℕ) ×
      ({a : PosIdx // Even (D a)} →₀ ℕ)) × Finset {a : PosIdx // Odd (D a)}) =>
    ((p.1.1.val, E (p.2.1.1, p.2.2)), (p.1.2.val, E (p.2.1.2, ν.2 \ p.2.2)))
  suffices ∑ p ∈ S, f (g p) = ∑ p ∈ (T).anti (c.val, E ν), f p by
    simpa only [S, g, Finset.sum_product] using this.symm
  refine Finset.sum_bij (fun p _ => g p) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨a,b⟩, ⟨u,v⟩, s⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_powerset] at hp
    rw [(T).mem_anti, familyTwist_mem_K, familyTwist_mem_K]
    exact ⟨AddSubmonoid.mem_prod.mpr ⟨a.property, trivial⟩,
      AddSubmonoid.mem_prod.mpr ⟨b.property, trivial⟩, Prod.ext (congrArg Subtype.val hp.1)
        ((enumerationExponent_add_eq_iff D e.symm ν (u,s) (v,ν.2 \ s)).mpr
          ⟨hp.2.1, hp.2.2, rfl⟩)⟩
  · rintro ⟨⟨a,b⟩, ⟨u,v⟩, s⟩ _ ⟨⟨a',b'⟩, ⟨u',v'⟩, s'⟩ _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hu : (u,s) = (u',s') := enumerationExponent_injective D e.symm (congrArg Prod.snd h₁)
    have hv : (v,ν.2 \ s) = (v',ν.2 \ s') :=
      enumerationExponent_injective D e.symm (congrArg Prod.snd h₂)
    have ha : a = a' := Subtype.ext (congrArg Prod.fst h₁)
    have hb : b = b' := Subtype.ext (congrArg Prod.fst h₂)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    have hv' : v = v' := (Prod.mk.inj hv).1
    rw [ha,hb,hv']
  · rintro ⟨⟨a,m⟩, b,n⟩ hp
    rw [(T).mem_anti, familyTwist_mem_K, familyTwist_mem_K] at hp
    have ha : a ∈ C := (AddSubmonoid.mem_prod.mp hp.1).1
    have hb : b ∈ C := (AddSubmonoid.mem_prod.mp hp.2.1).1
    have hab : a + b = c.val := congrArg Prod.fst hp.2.2
    have hmn : m + n = E ν := congrArg Prod.snd hp.2.2
    have hg := (chamberExponent_range e d (m+n)).mp ⟨ν,hmn.symm⟩
    obtain ⟨⟨u,s⟩,rfl⟩ := (chamberExponent_range e d m).mpr
      (fun j hj => le_trans (Nat.le_add_right _ _) (hg j hj))
    obtain ⟨⟨v,t⟩,rfl⟩ := (chamberExponent_range e d n).mpr
      (fun j hj => le_trans (Nat.le_add_left _ _) (hg j hj))
    obtain ⟨hu,hs,ht⟩ := (enumerationExponent_add_eq_iff D e.symm ν (u,s) (v,t)).mp hmn
    change t = ν.2 \ s at ht
    subst t
    exact ⟨((⟨a,ha⟩,⟨b,hb⟩),(u,v),s), Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr (Subtype.ext hab), Finset.mem_product.mpr
        ⟨Finset.mem_antidiagonal.mpr hu, Finset.mem_powerset.mpr hs⟩⟩, rfl⟩

variable {deg : C →+ ℤ} {wt : C →+ ℝ}
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg wt (d ∘ e.symm))

theorem chamber_signed_product (ν u v : Idx) (h : E u + E v = E ν) (a b : ℂ) :
    (σ ν : ℂ) * (oddMonomialSign D u.2 v.2 • (a * b)) =
      (-1 : ℂ) ^ bulkCrossExp θ (E u) (E v) * ((σ u : ℂ) * a) * ((σ v : ℂ) * b) := by
  have hp : ∀ a, Odd (θ (e.symm a)) ↔ Odd (D a) := by
    intro a
    simp [Int.odd_sub, show ¬ Odd (2 : ℤ) by decide, Int.even_natCast]
  have hsign := enumerationSign_mul D e.symm θ hp ν u v h
  rw [bulkKoszulSign_sort_append] at hsign
  have hh := congrArg (Int.cast : ℤ → ℂ) hsign
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hh
  rw [zsmul_eq_mul, ← mul_assoc]
  have hh' : (σ ν : ℂ) * (oddMonomialSign D u.2 v.2 : ℂ) =
      (σ u : ℂ) * (σ v : ℂ) * (-1 : ℂ) ^ bulkCrossExp θ (E u) (E v) := hh
  rw [hh']
  ring

theorem chamberSeries_mul [Finset.HasAntidiagonal C]
    (F : coneBulkCompletedAlgebra data → TwistSeries T)
    (hF : ∀ (x : coneBulkCompletedAlgebra data) (c : C) (ν : Idx), (F x).coeff (c.val, E ν) =
      (σ ν : ℂ) * coneBulkCoefficient data c ν x)
    (x y : coneBulkCompletedAlgebra data) : F (x * y) = F x * F y := by
  refine TwistSeries.ext_of_mem fun ⟨l,m⟩ hK hg => ?_
  rw [TwistSeries.coeff_mul (F x) (F y) (s := (l,m)) ⟨hK,hg⟩]
  rw [familyTwist_mem_K] at hK
  rw [familyTwist_good] at hg
  let c : C := ⟨l,(AddSubmonoid.mem_prod.mp hK).1⟩
  obtain ⟨ν,rfl⟩ := (chamberExponent_range e d m).mpr hg
  change (F (x * y)).coeff (c.val,E ν) = ∑ p ∈ (T).anti (c.val,E ν), (T).sgn p.1 p.2 * (F x).coeff p.1 * (F y).coeff p.2
  rw [hF (x*y) c ν, coneBulkCoefficient_mul data x y c ν, chamber_sum_anti e d C hA c ν]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro s hs
  have hsum := (enumerationExponent_add_eq_iff D e.symm ν (q.1,s) (q.2,ν.2 \ s)).mpr
    ⟨Finset.mem_antidiagonal.mp hq, Finset.mem_powerset.mp hs, rfl⟩
  rw [familyTwist_sgn, hF x b.1 (q.1,s), hF y b.2 (q.2,ν.2 \ s)]
  exact chamber_signed_product e d ν (q.1,s) (q.2,ν.2 \ s) hsum _ _

theorem exists_chamber_family (a : C → (J →₀ ℕ) → ℂ)
    (ha : ∀ (c : C) (m : J →₀ ℕ), (∃ j, Odd (d j) ∧ 1 < m j) → a c m = 0) :
    ∃ f : TwistSeries T, ∀ (c : C) (m : J →₀ ℕ), f.coeff (c.val,m) = a c m := by
  refine ⟨familySeries θ (C.prod ⊤) hA
    (fun p => if h : p.1 ∈ C then a ⟨p.1,h⟩ p.2 else 0), ?_⟩
  intro c m
  simp only [familySeries_coeff, familyTwist_mem_K, familyTwist_good,
    AddSubmonoid.mem_prod, AddSubmonoid.mem_top, c.property, true_and, dite_true]
  split
  · rfl
  · rename_i hm
    push Not at hm
    obtain ⟨j,hj,hgt⟩ := hm
    exact (ha c m ⟨j, by simpa [Int.odd_sub, show ¬ Odd (2 : ℤ) by decide,
      Int.even_natCast] using hj, hgt⟩).symm

theorem exists_chamberSeries [Finset.HasAntidiagonal C] :
    ∃ F : (coneBulkCompletedAlgebra data) →+* TwistSeries T,
      Function.Injective F ∧ ∀ (x : coneBulkCompletedAlgebra data) (c : C) (m : J →₀ ℕ),
        (F x).coeff (c.val,m) = chamberBulkCoefficient e d data x c m := by
  have hex : ∀ x : coneBulkCompletedAlgebra data, ∃ f : TwistSeries T,
      ∀ (c : C) m, f.coeff (c.val,m) = chamberBulkCoefficient e d data x c m := by
    intro x
    apply exists_chamber_family d C hA (chamberBulkCoefficient e d data x)
    intro c m hm
    rw [chamberBulkCoefficient_def, ite_eq_left hm]
  choose F hf using hex
  have hF : ∀ (x : coneBulkCompletedAlgebra data) (c : C) (ν : Idx), (F x).coeff (c.val, E ν) =
      (σ ν : ℂ) * coneBulkCoefficient data c ν x := by
    intro x c ν
    rw [hf, chamberBulkCoefficient_enumerated]
  have hext : ∀ {f g : TwistSeries T}, (∀ (c : C) ν,
      f.coeff (c.val, E ν) = g.coeff (c.val, E ν)) → f = g := by
    intro f g h
    refine TwistSeries.ext_of_mem fun ⟨l,m⟩ hK hg => ?_
    rw [familyTwist_mem_K] at hK
    rw [familyTwist_good] at hg
    obtain ⟨ν,rfl⟩ := (chamberExponent_range e d m).mpr hg
    exact h ⟨l,(AddSubmonoid.mem_prod.mp hK).1⟩ ν
  have h1 : F 1 = 1 := by
    refine hext fun c ν => ?_
    rw [hF 1 c ν, coneBulkCoefficient_one_eq_ite, TwistSeries.coeff_one]
    have hz : E (0,∅) = 0 := by simp
    by_cases h : c = 0 ∧ ν = (0,∅)
    · obtain ⟨rfl,rfl⟩ := h
      rw [ite_eq_left ⟨rfl,rfl⟩, hz]
      have hzero : ((0 : C).val, (0 : J →₀ ℕ)) = (0 : L × (J →₀ ℕ)) := rfl
      rw [ite_eq_left hzero, mul_one]
      simp [bulkKoszulSign_pow_eq]
    · rw [ite_eq_right h, mul_zero, ite_eq_right]
      intro he
      exact h ⟨Subtype.ext (congrArg Prod.fst he), enumerationExponent_injective D e.symm
        ((congrArg Prod.snd he : E ν = 0).trans hz.symm)⟩
  have hinj : Function.Injective F := by
    intro x y h
    apply sub_eq_zero.mp
    refine coneBulkCoefficient_separation data (x-y) fun c ν => ?_
    have he := congrArg (fun z : TwistSeries T => z.coeff (c.val,E ν)) h
    change (F x).coeff (c.val,E ν) = (F y).coeff (c.val,E ν) at he
    rw [hF x c ν,hF y c ν] at he
    have hn : (σ ν : ℂ) ≠ 0 := by
      simp [bulkKoszulSign_pow_eq]
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ hn he
  refine ⟨{ toFun := F, map_one' := h1, map_mul' := chamberSeries_mul e d C hA data F hF,
            map_zero' := ?_, map_add' := ?_ }, hinj, hf⟩
  · refine hext fun c ν => ?_
    rw [hF 0 c ν, map_zero, mul_zero, TwistSeries.coeff_zero]
  · intro x y
    refine hext fun c ν => ?_
    rw [TwistSeries.coeff_add, hF (x+y) c ν, hF x c ν, hF y c ν, map_add, mul_add]

end HodgeAtoms.BlowupCoefficientRings
