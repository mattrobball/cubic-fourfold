module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import all HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

namespace HodgeAtoms

/-- Reindexing commutes with translating the source indexing by a group element. -/
theorem fourierCoefficientReindex_shift {D L M A : Type*} [AddCommGroup D]
    [AddCommMonoid A] {e : D → L} {v : D → M → A} {out : L → M → A} (d : D)
    (h : FourierCoefficientReindex e (fun l => v (l - d)) out) :
    FourierCoefficientReindex (fun l => e (l + d)) v out := by
  intro p m
  obtain ⟨hfin, hout⟩ := h p m
  refine ⟨?_, ?_⟩
  · have hset : {l : D | e (l + d) = p ∧ v l m ≠ 0} =
        (⇑(Equiv.addRight d)) ⁻¹' {l : D | e l = p ∧ v (l - d) m ≠ 0} := by
      ext l
      simp [add_sub_cancel_right]
    rw [hset]
    exact hfin.preimage (Equiv.addRight d).injective.injOn
  · rw [hout]
    refine ((finsum_mem_eq_of_bijOn (fun l : D => l + d) ?_ ?_).symm)
    · refine ⟨?_, ?_, ?_⟩
      · rintro l hl
        exact hl
      · intro l _ l' _ h
        exact (Equiv.addRight d).injective h
      · rintro l hl
        exact ⟨l - d, by simpa using hl, by simp⟩
    · intro l _
      simp

/-- Reindexed coefficients add. -/
theorem fourierCoefficientReindex_add {D L M A : Type*} [AddCommMonoid A]
    {e : D → L} {v₁ v₂ : D → M → A} {out₁ out₂ : L → M → A}
    (h₁ : FourierCoefficientReindex e v₁ out₁) (h₂ : FourierCoefficientReindex e v₂ out₂) :
    FourierCoefficientReindex e (v₁ + v₂) (out₁ + out₂) := by
  intro p m
  obtain ⟨hfin1, hout1⟩ := h₁ p m
  obtain ⟨hfin2, hout2⟩ := h₂ p m
  refine ⟨?_, ?_⟩
  · refine (hfin1.union hfin2).subset ?_
    rintro l ⟨hl, hne⟩
    by_cases h1 : v₁ l m = 0
    · refine Or.inr ⟨hl, ?_⟩
      simp only [Pi.add_apply, h1, zero_add] at hne
      exact hne
    · exact Or.inl ⟨hl, h1⟩
  · have hsum : (out₁ + out₂) p m =
        SourceMapInjective.fibreSum e (fun β => v₁ β m) p +
          SourceMapInjective.fibreSum e (fun β => v₂ β m) p := by
      rw [Pi.add_apply, Pi.add_apply, hout1, hout2]
    rw [hsum, SourceMapInjective.fibreSum, SourceMapInjective.fibreSum,
      SourceMapInjective.fibreSum]
    rw [← finsum_mem_add_distrib' hfin1 hfin2]
    refine finsum_mem_congr rfl fun β _ => ?_
    rfl

/-- Reindexed coefficients are compatible with scalars. -/
theorem fourierCoefficientReindex_smul {k D L M A : Type*} [Field k] [AddCommGroup A]
    [Module k A] {e : D → L} {v : D → M → A} {out : L → M → A} (c : k)
    (h : FourierCoefficientReindex e v out) :
    FourierCoefficientReindex e (c • v) (c • out) := by
  intro p m
  obtain ⟨hfin, hout⟩ := h p m
  refine ⟨?_, ?_⟩
  · refine hfin.subset ?_
    rintro l ⟨hl, hne⟩
    refine ⟨hl, fun hv => hne ?_⟩
    simp [Pi.smul_apply, hv]
  · have hfin' : ({β : D | e β = p} ∩ Function.support (fun β => v β m)).Finite := hfin
    have hmap := AddMonoidHom.map_finsum_mem'
      ({ toFun := fun x : A => c • x, map_zero' := smul_zero c,
         map_add' := fun x y => smul_add c x y } : A →+ A) hfin'
    rw [Pi.smul_apply, Pi.smul_apply, hout, SourceMapInjective.fibreSum,
      SourceMapInjective.fibreSum]
    refine hmap.trans ?_
    refine finsum_mem_congr rfl fun β _ => ?_
    rfl

/-- A nonzero reindexed polynomial coefficient comes from a source coefficient in its fibre. -/
theorem fourierCoefficientReindex_exists_coeff_ne_zero {F : Type} [TopologicalSpace F]
    {D L M : Type*} {e : D → L} {v : D → M → Polynomial (OrdinaryCohomologyRing F ℂ)}
    {out : L → M → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (h : FourierCoefficientReindex e v out) (p : L) (m : M) (a n : ℕ)
    (hne : ((out p m).coeff a) n ≠ 0) :
    ∃ d, e d = p ∧ ((v d m).coeff a) n ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfin, hout⟩ := h p m
  have hfin' : ({β : D | e β = p} ∩ Function.support (fun β => v β m)).Finite := hfin
  have hsum : out p m = ∑ d ∈ hfin.toFinset, v d m := by
    rw [hout, SourceMapInjective.fibreSum, finsum_mem_eq_sum _ hfin']
    refine congrArg (fun t : Finset D => ∑ d ∈ t, v d m) ?_
    ext d
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_setOf_eq,
      Function.mem_support]
  have hcoeff : ((out p m).coeff a) n = 0 := by
    rw [hsum]
    rw [Polynomial.finsetSum_coeff]
    rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Set.Finite.mem_toFinset] at hd
    exact hcon d hd.1
  exact hne hcoeff


/-- A reindexing exists for every family along an injective exponent map. -/
theorem fourierCoefficientReindex_exists_of_injective {D L M A : Type*} [AddCommMonoid A]
    {e : D → L} (hinj : Function.Injective e) (u : D → M → A) :
    ∃ t, FourierCoefficientReindex e u t := by
  refine ⟨fun p m => SourceMapInjective.fibreSum e (fun d => u d m) p, fun p m => ⟨?_, rfl⟩⟩
  refine ((Set.finite_singleton p).preimage hinj.injOn).subset ?_
  intro l hl
  exact hl.1

/-- The value of a reindexing is the fibre sum. -/
theorem fourierCoefficientReindex_out_eq {D L M A : Type*} [AddCommMonoid A] {e : D → L}
    {v : D → M → A} {out : L → M → A} (h : FourierCoefficientReindex e v out) (l : L) (m : M) :
    out l m = SourceMapInjective.fibreSum e (fun d => v d m) l :=
  (h l m).2

end HodgeAtoms
