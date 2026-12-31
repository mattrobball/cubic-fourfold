module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import TauCeti.Algebra.BigOperators.Finprod

public section
namespace HodgeAtoms

local notation "Idx" => {n : ℕ // 0 < n}
local notation "Ev[" d "]" => {a : Idx // Even (d a)}
local notation "Od[" d "]" => {a : Idx // Odd (d a)}
local notation "BI[" d "]" => ((Ev[d] →₀ ℕ) × Finset Od[d])
local notation "Exp[" d "]" => (bulkIndexExponent (d := d))
local notation "Splits[" d ", " M "]" => (BI[d] × BI[d]) × (M × M)

variable {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
  {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
  (d : Idx → ℕ) (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
  (f g : M → BI[d] → L) (q : M) (m : BI[d])

attribute [local instance] Classical.propDecidable

/-- Write the pairing convolution as an unrestricted sum over ordered end data. -/
theorem bulkPairingConvolution_seidel_finsum :
    bulkPairingConvolution d Q par flip f g q m =
    ∑ᶠ t : Splits[d, M],
      if Exp[d] t.1.1 + Exp[d] t.1.2 = Exp[d] m ∧ t.2.1 + t.2.2 = q then
        (bulkKoszulSign (fun a => (d a : ℤ))
          ((Exp[d] t.1.1).toMultiset.sort (· ≤ ·) ++
            (Exp[d] t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
        Q ((par ^ t.1.2.2.card) (f t.2.1 t.1.1)) (flip (g t.2.2 t.1.2))
      else 0 := by
  classical
  let pack : (M × M) × ((Ev[d] →₀ ℕ) × (Ev[d] →₀ ℕ)) × Finset Od[d] → Splits[d, M] :=
    fun x => (((x.2.1.1, m.2 \ x.2.2), (x.2.1.2, x.2.2)), x.1)
  have hi : Function.Injective pack := by
    rintro ⟨e, ⟨a,b⟩,s⟩ ⟨e', ⟨a',b'⟩,s'⟩ h
    simp only [pack, Prod.mk.injEq] at h
    exact Prod.ext h.2 (Prod.ext (Prod.ext h.1.1.1 h.1.2.1) h.1.2.2)
  rw [bulkPairingConvolution_def, ← TauCeti.finsum_comp_eq_of_injective hi]
  · rw [finsum_eq_sum_of_support_subset _ (s := Finset.antidiagonal q ×ˢ
        (Finset.antidiagonal m.1 ×ˢ m.2.powerset)) _, Finset.sum_product]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun s hs => ?_
      have hb := (seidelBulkSplit_iff d (p.1, m.2 \ s) (p.2, s) m).mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Finset.disjoint_left.mpr
          (fun _ ha h => (Finset.mem_sdiff.mp ha).2 h),
          Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hs)⟩
      simp only [pack, ite_eq_left (And.intro hb (Finset.HasAntidiagonal.mem_antidiagonal.mp he)),
        seidelBulkSplit_koszulSign, zsmul_eq_mul]
    · rintro ⟨e,p,s⟩ hn
      simp only [Function.mem_support, pack, ne_eq, ite_eq_right_iff] at hn
      by_cases h : Exp[d] (p.1, m.2 \ s) + Exp[d] (p.2, s) = Exp[d] m ∧ e.1 + e.2 = q
      · obtain ⟨hp, _, hu⟩ := (seidelBulkSplit_iff d _ _ _).mp h.1
        refine Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr h.2,
          Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hp,
            Finset.mem_powerset.mpr ?_⟩⟩
        change m.2 \ s ∪ s = m.2 at hu
        exact fun i hi => hu ▸ Finset.mem_union_right _ hi
      · exact False.elim (hn fun he => (h he).elim)
  · rintro ⟨⟨⟨a,u⟩,⟨b,v⟩⟩,e⟩ hn
    refine ite_eq_right fun h => hn ?_
    obtain ⟨_, hd, hu⟩ := (seidelBulkSplit_iff d _ _ _).mp h.1
    change Disjoint u v at hd
    change u ∪ v = m.2 at hu
    have he : m.2 \ v = u := by
      rw [← hu]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,
        fun h => ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩⟩
    exact ⟨(e,(a,b),v), by simp only [pack, he]⟩

/-- A shift of the zero-end curve index changes only the curve constraint
in the ordered localization sum. -/
theorem bulkPairingConvolution_seidel_translate
    (hcan : ∀ a b c : M, a + c = b + c → a = b) (a : M) (C : L →ₗ[ℂ] L) :
    bulkPairingConvolution d Q par flip (fun e b => C (curveTranslate a f e b)) g q m =
    ∑ᶠ t : Splits[d, M],
      if Exp[d] t.1.1 + Exp[d] t.1.2 = Exp[d] m ∧ (t.2.1 + a) + t.2.2 = q then
        (bulkKoszulSign (fun i => (d i : ℤ))
          ((Exp[d] t.1.1).toMultiset.sort (· ≤ ·) ++
            (Exp[d] t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
        Q ((par ^ t.1.2.2.card) (C (f t.2.1 t.1.1))) (flip (g t.2.2 t.1.2))
      else 0 := by
  classical
  let shift : Splits[d, M] → Splits[d, M] := fun t => (t.1, t.2.1 + a, t.2.2)
  have hi : Function.Injective shift := by
    intro t u h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x => x.2.1) h
    have h₃ := congrArg (fun x => x.2.2) h
    exact Prod.ext h₁ (Prod.ext (hcan _ _ a h₂) h₃)
  rw [bulkPairingConvolution_seidel_finsum, ← TauCeti.finsum_comp_eq_of_injective hi]
  · refine finsum_congr fun t => ?_
    simp only [shift, curveTranslate_add hcan]
  · intro t ht
    have hn : ¬ ∃ e, e + a = t.2.1 := by
      rintro ⟨e, he⟩
      exact ht ⟨(t.1,e,t.2.2), Prod.ext rfl (Prod.ext he rfl)⟩
    simp [curveTranslate_eq_zero a f t.2.1 t.1.1 hn]

end HodgeAtoms
