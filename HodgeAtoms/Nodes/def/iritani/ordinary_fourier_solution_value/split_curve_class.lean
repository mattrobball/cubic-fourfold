module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import Mathlib.Data.Finset.Image

public noncomputable section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Splitting out the curve-class coordinate along `emb : D → M` identifies each raw summand at
`(l, m, z)` with the corresponding primed raw summand at `(emb d, l - exponent d, m, z)` whose
head and factor positions carry `0` in the `M`-coordinate. -/
theorem ordinaryFourierSolutionRawTerm_splitCurveClass_apply
    {A H D M I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [AddCommMonoid M] [LinearOrder I] [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : D → L) (emb : D → M) (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (d : D) (k : ℕ) (a : I) (l₀ : L) (m₀ : J →₀ ℕ)
    (factors : List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree (fun β : D => (emb β, (0 : L))) character b deg B cor
        (fun q n => if q.1 = 0 then τ q.2 n else 0)
        (fun q n => if q.1 = 0 then v q.2 n else 0)
        (emb d, l - exponent d) m z
        (d, k, a, (((0 : M), l₀), m₀),
          factors.map fun x => (x.1, (((0 : M), x.2.1), x.2.2))) =
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
        l m z (d, k, a, (l₀, m₀), factors) := by
  have hsum_tail :
      (((factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
        Prod.snd).map Prod.fst).sum =
        ((0 : M), ((factors.map Prod.snd).map Prod.fst).sum) := by
    induction factors with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Prod.mk_add_mk, zero_add]
  have hsum_blocks :
      ((((((0 : M), l₀), m₀) ::
        (factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
          Prod.snd).map Prod.fst).sum) =
        ((0 : M), (((l₀, m₀) :: factors.map Prod.snd).map Prod.fst).sum) := by
    simp only [List.map_cons, List.sum_cons, hsum_tail, Prod.mk_add_mk, zero_add]
  have hP1 :
      (emb d, (0 : L)) +
        ((((((0 : M), l₀), m₀) ::
          (factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
            Prod.snd).map Prod.fst).sum) ≠ (emb d, l - exponent d) ↔
      exponent d + ((((l₀, m₀) :: factors.map Prod.snd).map Prod.fst).sum) ≠ l := by
    rw [hsum_blocks, Prod.mk_add_mk, add_zero, zero_add]
    refine not_congr ?_
    rw [Prod.mk.injEq, eq_self, true_and, eq_sub_iff_add_eq']
  have hblocks_snd :
      ((((((0 : M), l₀), m₀) ::
        (factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
          Prod.snd).map Prod.snd)) =
      (((l₀, m₀) :: factors.map Prod.snd).map Prod.snd) := by
    simp only [List.map_cons, List.map_map]
    rfl
  have hlabels :
      ((factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
        Prod.fst) = factors.map Prod.fst := by
    simp only [List.map_map]
    rfl
  have hword :
      (((((0 : M), l₀), m₀) ::
        (factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
          Prod.snd).flatMap fun x => x.2.toMultiset.sort) =
      (((l₀, m₀) :: factors.map Prod.snd).flatMap fun x => x.2.toMultiset.sort) := by
    rw [List.flatMap_cons, List.flatMap_cons]
    congr 1
    simp only [List.map_map, List.flatMap_map]
    rfl
  have hsign :
      bulkKoszulSign bulkDegree
        ((((((0 : M), l₀), m₀) ::
          (factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
            Prod.snd).flatMap fun x => x.2.toMultiset.sort).get) =
      bulkKoszulSign bulkDegree
        ((((l₀, m₀) :: factors.map Prod.snd).flatMap fun x => x.2.toMultiset.sort).get) :=
    congrArg (fun w : List J => bulkKoszulSign bulkDegree w.get) hword
  have hfactorList :
      ((factors.map fun x : I × (L × (J →₀ ℕ)) => (x.1, (((0 : M), x.2.1), x.2.2))).map
        fun x => b.repr (if x.2.1.1 = (0 : M) then τ x.2.1.2 x.2.2 else 0) x.1) =
      factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1 := by
    simp only [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp
  rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
  dsimp only
  simp only [hP1, hblocks_snd, hlabels, hsign, hfactorList, ite_true]

/-- In the curve-class-split raw summand at `(μ, l', m, z)`, any tuple whose curve class fails to
embed to `μ`, or whose head or factor position has nonzero `M`-coordinate, contributes `0`. -/
theorem ordinaryFourierSolutionRawTerm_splitCurveClass_eq_zero
    {A H D M I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [AddCommMonoid M] [LinearOrder I] [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (emb : D → M) (character : D → A)
    (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H)
    (cor : D → ℕ → List H → Module.Dual A H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (μ : M) (l' : L) (m : J →₀ ℕ) (z : ℤ)
    (t' : D × ℕ × I × ((M × L) × (J →₀ ℕ)) × List (I × ((M × L) × (J →₀ ℕ))))
    (hbad : emb t'.1 ≠ μ ∨ t'.2.2.2.1.1.1 ≠ 0 ∨ ∃ x ∈ t'.2.2.2.2, x.2.1.1 ≠ 0) :
    ordinaryFourierSolutionRawTerm bulkDegree (fun β : D => (emb β, (0 : L))) character b deg B cor
        (fun q n => if q.1 = 0 then τ q.2 n else 0)
        (fun q n => if q.1 = 0 then v q.2 n else 0)
        (μ, l') m z t' = 0 := by
  rcases t' with ⟨d, k, a, ⟨⟨μ₀, l₀⟩, m₀⟩, factors⟩
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  by_cases hμ₀ : μ₀ = 0
  · by_cases hall : ∀ x ∈ factors, x.2.1.1 = 0
    · have hμ : emb d ≠ μ := by
        rcases hbad with h1 | h2 | ⟨x, hx, hne⟩
        · exact h1
        · exact absurd hμ₀ h2
        · exact absurd (hall x hx) hne
      have htail_aux : ∀ fs : List (I × ((M × L) × (J →₀ ℕ))),
          (∀ x ∈ fs, x.2.1.1 = 0) → (((fs.map Prod.snd).map Prod.fst).sum).1 = 0 := by
        intro fs
        induction fs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hfs
            have hx0 : x.2.1.1 = 0 := hfs x List.mem_cons_self
            have hxs : ∀ y ∈ xs, y.2.1.1 = 0 :=
              fun y hy => hfs y (List.mem_cons_of_mem x hy)
            simp only [List.map_cons, List.sum_cons, Prod.fst_add, hx0, ih hxs, add_zero]
      have htail : (((factors.map Prod.snd).map Prod.fst).sum).1 = 0 := htail_aux factors hall
      have hne :
          (emb d, (0 : L)) + ((((μ₀, l₀), m₀) :: factors.map Prod.snd).map Prod.fst).sum ≠
            (μ, l') := by
        intro heq
        apply hμ
        have h1 := congrArg Prod.fst heq
        simp only [List.map_cons, List.sum_cons, Prod.fst_add, hμ₀, htail, add_zero] at h1
        exact h1
      exact ite_eq_left (Or.inl hne)
    · push Not at hall
      obtain ⟨x, hxmem, hxne⟩ := hall
      have hprod0 :
          (factors.map fun y =>
            b.repr (if y.2.1.1 = (0 : M) then τ y.2.1.2 y.2.2 else 0) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hxmem, by simp [hxne]⟩)
      split_ifs <;> simp [hprod0]
  · split_ifs <;> simp

/-- Summing a curve-class-split `OrdinaryFourierSolutionValue` over the curve class recovers an
`OrdinaryFourierSolutionValue` for the original exponent map, provided only finitely many curve
classes contribute a nonzero raw summand at each `(l, m, z)` for every homogeneous basis. -/
theorem ordinaryFourierSolutionValue_of_splitCurveClass
    (Y : SmoothProjectiveComplexVariety)
    {M L J : Type} [AddCommMonoid M] [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (emb : effectiveNumericalCurveClasses Y.structureMap → M)
    (hemb : Function.Injective emb)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out' : (M × L) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hout' : OrdinaryFourierSolutionValue Y bulkDegree (fun β => (emb β, (0 : L))) character
      (fun q n => if q.1 = 0 then τ q.2 n else 0)
      (fun q n => if q.1 = 0 then v q.2 n else 0) out')
    (hfin : ∀ (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      OrdinaryFundamentalSolutionInputs Y B cor →
      ∀ (N : ℕ)
        (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (deg : Fin N → ℕ),
        (∀ a, ∃ c, b a = DirectSum.of _ (deg a) c) →
        ∀ (l : L) (m : J →₀ ℕ) (z : ℤ),
          {β : effectiveNumericalCurveClasses Y.structureMap |
            ∃ k a vIndex factors,
              ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v
                l m z (β, k, a, vIndex, factors) ≠ 0}.Finite) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v
      (fun l m z => ∑ᶠ β, out' (emb β, l - exponent β) m z) := by
  obtain ⟨B, cor, hBC, hterms'⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree (fun β => (emb β, (0 : L))) character
      (fun q n => if q.1 = 0 then τ q.2 n else 0)
      (fun q n => if q.1 = 0 then v q.2 n else 0) out').mp hout'
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v
    (fun l m z => ∑ᶠ β, out' (emb β, l - exponent β) m z)).mpr ⟨B, cor, hBC, ?_⟩
  intro N b deg hb l m z
  let D := effectiveNumericalCurveClasses Y.structureMap
  let term := ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z
  let term' (β : D) :=
    ordinaryFourierSolutionRawTerm bulkDegree (fun d => (emb d, (0 : L))) character b deg B cor
      (fun q n => if q.1 = 0 then τ q.2 n else 0)
      (fun q n => if q.1 = 0 then v q.2 n else 0)
      (emb β, l - exponent β) m z
  let ι : D × ℕ × Fin N × (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) →
      D × ℕ × Fin N × ((M × L) × (J →₀ ℕ)) × List (Fin N × ((M × L) × (J →₀ ℕ))) :=
    fun t => (t.1, t.2.1, t.2.2.1, (((0 : M), t.2.2.2.1.1), t.2.2.2.1.2),
      t.2.2.2.2.map fun x => (x.1, (((0 : M), x.2.1), x.2.2)))
  let π : D × ℕ × Fin N × ((M × L) × (J →₀ ℕ)) × List (Fin N × ((M × L) × (J →₀ ℕ))) →
      D × ℕ × Fin N × (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))) :=
    fun t' => (t'.1, t'.2.1, t'.2.2.1, (t'.2.2.2.1.1.2, t'.2.2.2.1.2),
      t'.2.2.2.2.map fun x => (x.1, (x.2.1.2, x.2.2)))
  have hπι : ∀ t, π (ι t) = t := by
    rintro ⟨d, k, a, ⟨l₀, m₀⟩, factors⟩
    simp [ι, π, Function.comp_def]
  have hterm_eq : ∀ t, term' t.1 (ι t) = term t := by
    rintro ⟨d, k, a, ⟨l₀, m₀⟩, factors⟩
    exact ordinaryFourierSolutionRawTerm_splitCurveClass_apply bulkDegree exponent emb character
      b deg B cor τ v l m z d k a l₀ m₀ factors
  have hterm'_nz : ∀ β t', term' β t' ≠ 0 → t'.1 = β ∧ ι (π t') = t' := by
    intro β t' hne
    have hnot : ¬ (emb t'.1 ≠ emb β ∨ t'.2.2.2.1.1.1 ≠ 0 ∨ ∃ x ∈ t'.2.2.2.2, x.2.1.1 ≠ 0) := by
      intro hbad
      exact hne (ordinaryFourierSolutionRawTerm_splitCurveClass_eq_zero bulkDegree emb character
        b deg B cor τ v (emb β) (l - exponent β) m z t' hbad)
    push Not at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    refine ⟨hemb h1, ?_⟩
    rcases t' with ⟨d, k, a, ⟨⟨μ₀, l₀⟩, m₀⟩, factors⟩
    dsimp only at h2 h3
    dsimp only [ι, π]
    subst h2
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    rw [List.map_map]
    conv_rhs => rw [← List.map_id factors]
    refine List.map_congr_left fun x hx => ?_
    rcases x with ⟨i, ⟨μx, lx⟩, mx⟩
    have hμx : μx = 0 := h3 (i, (μx, lx), mx) hx
    subst hμx
    rfl
  let hSβ := hfin B cor hBC N b deg hb l m z
  let Sβ : Finset D := hSβ.toFinset
  let hfin' : ∀ β : D, (Function.support (term' β)).Finite :=
    fun β => (hterms' N b deg hb (emb β, l - exponent β) m z).1
  let T : D → Finset (D × ℕ × Fin N × (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ)))) :=
    fun β => (hfin' β).toFinset.image π
  let U := Sβ.biUnion T
  have hsupp_term : Function.support term ⊆ ↑U := by
    intro t ht
    rw [Function.mem_support] at ht
    have hβ : t.1 ∈ Sβ := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, ht⟩
    have hι : ι t ∈ (hfin' t.1).toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, hterm_eq t]
      exact ht
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t.1, hβ, Finset.mem_image.mpr ⟨ι t, hι, hπι t⟩⟩)
  have hsupp_out : Function.support (fun β : D => out' (emb β, l - exponent β) m z) ⊆ ↑Sβ := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_contra hnot
    apply hβ
    rw [(hterms' N b deg hb (emb β, l - exponent β) m z).2]
    refine finsum_eq_zero_of_forall_eq_zero fun t' => ?_
    by_contra hne
    obtain ⟨h1, hιπ⟩ := hterm'_nz β t' hne
    have htne : term (π t') ≠ 0 := by
      have hπ1 : (π t').1 = β := h1
      rw [← hterm_eq (π t'), hπ1, hιπ]
      exact hne
    apply hnot
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    rcases hp : π t' with ⟨d, k, a, vIndex, factors⟩
    have hd : d = β := by
      have hfst := congrArg Prod.fst hp
      dsimp only [π] at hfst
      exact hfst.symm.trans h1
    subst hd
    exact ⟨k, a, vIndex, factors, by rwa [hp] at htne⟩
  have hdisj : (Sβ : Set D).PairwiseDisjoint T := by
    intro β₁ _ β₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨t₁', ht₁', rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨t₂', ht₂', htEq⟩ := Finset.mem_image.mp ht₂
    have h1 : t₁'.1 = β₁ :=
      (hterm'_nz β₁ t₁' ((Set.Finite.mem_toFinset _).mp ht₁')).1
    have h2 : t₂'.1 = β₂ :=
      (hterm'_nz β₂ t₂' ((Set.Finite.mem_toFinset _).mp ht₂')).1
    have hfst : (π t₂').1 = (π t₁').1 := congrArg Prod.fst htEq
    exact hne (h1.symm.trans (hfst.symm.trans h2))
  have hTsum : ∀ β : D, ∑ t' ∈ (hfin' β).toFinset, term' β t' = ∑ t ∈ T β, term t := by
    intro β
    have hinj : Set.InjOn π ↑((hfin' β).toFinset) := by
      intro t₁' ht₁' t₂' ht₂' hEq
      have h1 := (hterm'_nz β t₁' ((Set.Finite.mem_toFinset _).mp ht₁')).2
      have h2 := (hterm'_nz β t₂' ((Set.Finite.mem_toFinset _).mp ht₂')).2
      rw [← h1, ← h2, hEq]
    rw [Finset.sum_image (s := (hfin' β).toFinset) (f := term) (g := π) hinj]
    refine Finset.sum_congr rfl fun t' ht' => ?_
    obtain ⟨h1, hιπ⟩ := hterm'_nz β t' ((Set.Finite.mem_toFinset _).mp ht')
    have hπ1 : (π t').1 = β := h1
    rw [← hterm_eq (π t'), hπ1, hιπ]
  dsimp only
  refine ⟨U.finite_toSet.subset hsupp_term, ?_⟩
  calc
    (∑ᶠ β : D, out' (emb β, l - exponent β) m z)
        = ∑ β ∈ Sβ, out' (emb β, l - exponent β) m z :=
      finsum_eq_sum_of_support_subset _ hsupp_out
    _ = ∑ β ∈ Sβ, ∑ᶠ t', term' β t' :=
      Finset.sum_congr rfl fun β _ => (hterms' N b deg hb (emb β, l - exponent β) m z).2
    _ = ∑ β ∈ Sβ, ∑ t' ∈ (hfin' β).toFinset, term' β t' :=
      Finset.sum_congr rfl fun β _ =>
        finsum_eq_sum_of_support_subset _ (fun t' ht' =>
          Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr ht'))
    _ = ∑ β ∈ Sβ, ∑ t ∈ T β, term t :=
      Finset.sum_congr rfl fun β _ => hTsum β
    _ = ∑ t ∈ U, term t :=
      (Finset.sum_biUnion hdisj).symm
    _ = ∑ᶠ t, term t :=
      (finsum_eq_sum_of_support_subset _ hsupp_term).symm

end HodgeAtoms
