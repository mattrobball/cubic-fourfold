module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra

@[expose] public section

namespace HodgeAtoms

/-- An injective additive map `κ : M → C` with `t · e ≤ wt ∘ κ` for some `t > 0` pushes
finite-degree Novikov series on `(M, e)` forward to finite-degree Novikov series on `(C, wt)`,
as a continuous algebra map placing the coefficient of `a` at `κ a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.cone_embedding_novikov_map"]
theorem coneEmbeddingNovikovMap
    {R M C : Type*} [CommRing R] [AddCommMonoid M] [AddCommMonoid C]
    (degM : M →+ ℤ) (degC : C →+ ℤ)
    (κ : M →+ C) (hκ : Function.Injective κ) (hdeg : ∀ a, degC (κ a) = degM a)
    (e : M →+ ℝ) (wt : C →+ ℝ) (t : ℝ) (ht : 0 < t) (hbound : ∀ a, t * e a ≤ wt (κ a)) :
    ∃ F : ESeries.finiteDegreeSubalgebra (R := R) degM e →ₐ[R]
        ESeries.finiteDegreeSubalgebra (R := R) degC wt,
      Continuous F ∧
      (∀ (f : ESeries.finiteDegreeSubalgebra (R := R) degM e) a,
        (F f).val.coeff (κ a) = f.val.coeff a) ∧
      (∀ (f : ESeries.finiteDegreeSubalgebra (R := R) degM e) c,
        c ∉ Set.range κ → (F f).val.coeff c = 0) ∧
      (∀ (w : ℤ) (f : ESeries.finiteDegreeSubalgebra (R := R) degM e),
        (∀ a, f.val.coeff a ≠ 0 → degM a = w) →
          ∀ c, (F f).val.coeff c ≠ 0 → degC c = w) := by
  classical
  -- coefficient function of the pushforward
  let coeffP : TauCeti.NovikovSeries R M e → C → R :=
    fun a c => if h : ∃ a', κ a' = c then a.coeff (Classical.choose h) else 0
  have hcoeff_range : ∀ (a : TauCeti.NovikovSeries R M e) (a' : M),
      coeffP a (κ a') = a.coeff a' := by
    intro a a'
    have h : ∃ a'', κ a'' = κ a' := ⟨a', rfl⟩
    simp only [coeffP, dif_pos h]
    have hκc : κ (Classical.choose h) = κ a' := Classical.choose_spec h
    have : Classical.choose h = a' := hκ (by rw [hκc])
    rw [this]
  have hcoeff_off : ∀ (a : TauCeti.NovikovSeries R M e) {c : C},
      c ∉ Set.range κ → coeffP a c = 0 := by
    intro a c hc
    have : ¬ ∃ a', κ a' = c := by
      rintro ⟨a', rfl⟩
      exact hc ⟨a', rfl⟩
    simp only [coeffP, dif_neg this]
  have hcoeff_eq : ∀ (a : TauCeti.NovikovSeries R M e) (m : M) (c : C),
      κ m = c → coeffP a c = a.coeff m := by
    intro a m c hm
    have h : ∃ a', κ a' = c := ⟨m, hm⟩
    have h1 : coeffP a c = a.coeff (Classical.choose h) := by simp only [coeffP, dif_pos h]
    rw [h1]
    have hκc : κ (Classical.choose h) = κ m := by rw [Classical.choose_spec h, hm]
    have : Classical.choose h = m := hκ hκc
    rw [this]
  have hcoeff_ne : ∀ (a : TauCeti.NovikovSeries R M e) (c : C),
      coeffP a c ≠ 0 → ∃ m, κ m = c ∧ a.coeff m ≠ 0 := by
    intro a c hc
    by_contra hcon
    push_neg at hcon
    -- hcon : ∀ m, κ m = c → a.coeff m = 0
    -- then coeffP must be 0
    apply hc
    by_cases hrange : ∃ m, κ m = c
    · obtain ⟨m, hm⟩ := hrange
      rw [hcoeff_eq a m c hm, hcon m hm]
    · have : c ∉ Set.range κ := by
        rintro ⟨m, hm⟩
        exact hrange ⟨m, hm⟩
      exact hcoeff_off a this
  have hfinite : ∀ (a : TauCeti.NovikovSeries R M e) (Cc : ℝ),
      {c : C | coeffP a c ≠ 0 ∧ wt c < Cc}.Finite := by
    intro a Cc
    have hS : {m : M | a.coeff m ≠ 0 ∧ e m < Cc / t}.Finite := a.finite_lt (Cc / t)
    refine (hS.image κ).subset ?_
    intro c hc
    obtain ⟨hcne, hcwt⟩ := hc
    obtain ⟨m, hmκ, hmne⟩ := hcoeff_ne a c hcne
    refine ⟨m, ⟨hmne, ?_⟩, hmκ⟩
    have h1 : t * e m < Cc := lt_of_le_of_lt (by rw [← hmκ]; exact hbound m) hcwt
    exact (lt_div_iff₀ ht).2 (by linarith)
  -- the pushforward as a function of Novikov series
  let PFun : TauCeti.NovikovSeries R M e → TauCeti.NovikovSeries R C wt :=
    fun a => TauCeti.NovikovSeries.mk (N := wt) (coeffP a) (hfinite a)
  have hP_coeff : ∀ (a : TauCeti.NovikovSeries R M e) (c : C),
      (PFun a).coeff c = coeffP a c := fun _ _ => rfl
  have hP_range : ∀ (a : TauCeti.NovikovSeries R M e) (m : M),
      (PFun a).coeff (κ m) = a.coeff m := fun a m => hcoeff_range a m
  have hP_off : ∀ (a : TauCeti.NovikovSeries R M e) {c : C},
      c ∉ Set.range κ → (PFun a).coeff c = 0 := by
    intro a c hc
    exact hcoeff_off a hc
  have hP_support : ∀ (a : TauCeti.NovikovSeries R M e),
      (PFun a).support ⊆ Set.range κ := by
    intro a c hc
    rw [TauCeti.NovikovSeries.mem_support] at hc
    obtain ⟨m, hmκ, -⟩ := hcoeff_ne a c hc
    exact ⟨m, hmκ⟩
  have hκ0 : ∀ m : M, κ m = 0 ↔ m = 0 := by
    intro m
    constructor
    · intro h
      have : κ m = κ 0 := by rw [h, map_zero κ]
      exact hκ this
    · intro h
      rw [h, map_zero κ]
  have h0range : (0 : C) ∈ Set.range κ := ⟨0, map_zero κ⟩
  have hP_zero : PFun 0 = 0 := by
    ext c
    by_cases h : c ∈ Set.range κ
    · obtain ⟨m, rfl⟩ := h
      simp [hP_range, TauCeti.NovikovSeries.coeff_zero]
    · rw [hP_off _ h, TauCeti.NovikovSeries.coeff_zero]
  have hP_add : ∀ a b, PFun (a + b) = PFun a + PFun b := by
    intro a b
    ext c
    by_cases h : c ∈ Set.range κ
    · obtain ⟨m, rfl⟩ := h
      rw [TauCeti.NovikovSeries.coeff_add, hP_range, TauCeti.NovikovSeries.coeff_add,
        hP_range, hP_range]
    · rw [TauCeti.NovikovSeries.coeff_add, hP_off _ h, hP_off _ h, hP_off _ h, add_zero]
  have hP_one : PFun 1 = 1 := by
    ext c
    by_cases h : c ∈ Set.range κ
    · obtain ⟨m, rfl⟩ := h
      rw [hP_range]
      by_cases hm : m = 0
      · subst hm
        have h00 : (κ (0 : M) : C) = 0 := map_zero κ
        rw [h00, TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_same]
      · have hκm : κ m ≠ 0 := fun hh => hm ((hκ0 m).1 hh)
        rw [TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_of_ne hm,
          TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_of_ne hκm]
    · rw [hP_off _ h]
      have hc0 : c ≠ 0 := fun hh => h (hh ▸ h0range)
      rw [TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_of_ne hc0]
  have hP_single0 : ∀ r : R, PFun (TauCeti.NovikovSeries.single 0 r) =
      TauCeti.NovikovSeries.single 0 r := by
    intro r
    ext c
    by_cases h : c ∈ Set.range κ
    · obtain ⟨m, rfl⟩ := h
      rw [hP_range]
      by_cases hm : m = 0
      · subst hm
        have h00 : (κ (0 : M) : C) = 0 := map_zero κ
        rw [h00, TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.NovikovSeries.coeff_single_same]
      · have hκm : κ m ≠ 0 := fun hh => hm ((hκ0 m).1 hh)
        rw [TauCeti.NovikovSeries.coeff_single_of_ne hm,
          TauCeti.NovikovSeries.coeff_single_of_ne hκm]
    · rw [hP_off _ h]
      have hc0 : c ≠ 0 := fun hh => h (hh ▸ h0range)
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hc0]
  have hP_mul : ∀ a b, PFun (a * b) = PFun a * PFun b := by
    intro a b
    ext c
    by_cases h : c ∈ Set.range κ
    · obtain ⟨a0, rfl⟩ := h
      -- expand both sides as finite sums
      classical
      set T := (TauCeti.NovikovSeries.finite_setOf_add_eq a b a0).toFinset
      have hT : ∀ p, p ∈ T ↔ p.1 + p.2 = a0 ∧ a.coeff p.1 ≠ 0 ∧ b.coeff p.2 ≠ 0 := by
        intro p
        exact Set.Finite.mem_toFinset _
      have hLHS : (PFun (a * b)).coeff (κ a0) =
          ∑ p ∈ T, a.coeff p.1 * b.coeff p.2 := by
        rw [hP_range, TauCeti.NovikovSeries.coeff_mul]
      have hRHS : (PFun a * PFun b).coeff (κ a0) =
          ∑ p ∈ T, a.coeff p.1 * b.coeff p.2 := by
        -- rewrite RHS over the image finset
        let g : M × M → C × C := fun p => (κ p.1, κ p.2)
        have hg_inj : Set.InjOn g T := by
          intro p _ q _ hpq
          have h1 : κ p.1 = κ q.1 := congrArg Prod.fst hpq
          have h2 : κ p.2 = κ q.2 := congrArg Prod.snd hpq
          exact Prod.ext (hκ h1) (hκ h2)
        have hsum : (PFun a * PFun b).coeff (κ a0) =
            ∑ q ∈ T.image g, (PFun a).coeff q.1 * (PFun b).coeff q.2 := by
          refine TauCeti.NovikovSeries.coeff_mul_eq_sum (s := T.image g) ?_ ?_
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            have hpT := (hT p).1 hp
            have : κ p.1 + κ p.2 = κ (p.1 + p.2) := by rw [← map_add]
            rw [this, hpT.1]
          · intro u v huv hu hv
            -- u in support of PFun a, v in support of PFun b
            obtain ⟨m1, hm1κ, hm1ne⟩ := hcoeff_ne a u hu
            obtain ⟨m2, hm2κ, hm2ne⟩ := hcoeff_ne b v hv
            have hsum : m1 + m2 = a0 := by
              have hκeq : κ (m1 + m2) = κ a0 := by
                rw [map_add, hm1κ, hm2κ, huv]
              exact hκ hκeq
            have hmem : (m1, m2) ∈ T := (hT _).2 ⟨hsum, hm1ne, hm2ne⟩
            refine Finset.mem_image.2 ⟨(m1, m2), hmem, ?_⟩
            exact Prod.ext hm1κ hm2κ
        rw [hsum, Finset.sum_image hg_inj]
        refine Finset.sum_congr rfl fun p hp => ?_
        show (PFun a).coeff (κ p.1) * (PFun b).coeff (κ p.2) = a.coeff p.1 * b.coeff p.2
        rw [hP_range, hP_range]
      rw [hLHS, hRHS]
    · rw [hP_off _ h]
      -- RHS coefficient vanishes off the range
      have hmul : (PFun a * PFun b).support ⊆ Set.range κ := by
        have hsub := TauCeti.NovikovSeries.support_mul_subset (PFun a) (PFun b)
        intro x hx
        obtain ⟨u, hu, v, hv, huv⟩ := hsub hx
        obtain ⟨m1, hm1⟩ := hP_support a hu
        obtain ⟨m2, hm2⟩ := hP_support b hv
        exact ⟨m1 + m2, by rw [map_add, hm1, hm2]; exact huv⟩
      have : (PFun a * PFun b).coeff c = 0 := by
        by_contra hcne
        have hx : c ∈ (PFun a * PFun b).support :=
          TauCeti.NovikovSeries.mem_support.2 hcne
        exact h (hmul hx)
      rw [this]
  have hP_alg : ∀ r : R, PFun (algebraMap R (TauCeti.NovikovSeries R M e) r) =
      algebraMap R (TauCeti.NovikovSeries R C wt) r := by
    intro r
    rw [TauCeti.NovikovSeries.algebraMap_apply, TauCeti.NovikovSeries.algebraMap_apply]
    exact hP_single0 _
  -- bundled additive map for continuity
  let Padd : TauCeti.NovikovSeries R M e →+ TauCeti.NovikovSeries R C wt :=
    { toFun := PFun
      map_zero' := hP_zero
      map_add' := hP_add }
  have hP_mem : ∀ (Cc : ℝ) {a : TauCeti.NovikovSeries R M e},
      a ∈ TauCeti.NovikovSeries.periodFiltration R e (Cc / t) →
      PFun a ∈ TauCeti.NovikovSeries.periodFiltration R wt Cc := by
    intro Cc a ha
    refine TauCeti.NovikovSeries.mem_periodFiltration.2 fun c hcwt => ?_
    have ha' : ∀ m, e m < Cc / t → a.coeff m = 0 :=
      TauCeti.NovikovSeries.mem_periodFiltration.1 ha
    by_cases h : c ∈ Set.range κ
    · obtain ⟨m, rfl⟩ := h
      rw [hP_range]
      have h1 : t * e m < Cc := lt_of_le_of_lt (hbound m) hcwt
      have h2 : e m < Cc / t := (lt_div_iff₀ ht).2 (by linarith)
      exact ha' m h2
    · exact hP_off _ h
  have hP_tendsto : Filter.Tendsto Padd (nhds 0) (nhds 0) := by
    refine (TauCeti.NovikovSeries.hasBasis_nhds_zero.tendsto_iff
      TauCeti.NovikovSeries.hasBasis_nhds_zero).2 fun Cc _ =>
      ⟨Cc / t, trivial, fun a ha => hP_mem Cc ha⟩
  have hP_cont : Continuous Padd :=
    continuous_of_tendsto_nhds_zero Padd hP_tendsto
  have hPFun_cont : Continuous PFun := hP_cont
  -- preservation of the finite-degree condition
  have hmem : ∀ (a : TauCeti.NovikovSeries R M e),
      a ∈ ESeries.finiteDegreeSubalgebra (R := R) degM e →
      PFun a ∈ ESeries.finiteDegreeSubalgebra (R := R) degC wt := by
    intro a ha
    have ha' : (degM '' a.support).Finite := ha
    refine ha'.subset ?_
    intro w hw
    obtain ⟨c, hc, rfl⟩ := hw
    -- hc : c ∈ (PFun a).support
    rw [TauCeti.NovikovSeries.mem_support] at hc
    obtain ⟨m, hmκ, hmne⟩ := hcoeff_ne a c hc
    refine ⟨m, TauCeti.NovikovSeries.mem_support.2 hmne, ?_⟩
    rw [← hdeg m, hmκ]
  -- the algebra homomorphism between finite-degree subalgebras
  let F : ESeries.finiteDegreeSubalgebra (R := R) degM e →ₐ[R]
      ESeries.finiteDegreeSubalgebra (R := R) degC wt :=
    { toFun := fun a => ⟨PFun a.1, hmem a.1 a.2⟩
      map_one' := Subtype.ext hP_one
      map_mul' := fun a b => Subtype.ext (hP_mul a.1 b.1)
      map_zero' := Subtype.ext hP_zero
      map_add' := fun a b => Subtype.ext (hP_add a.1 b.1)
      commutes' := fun r => by
        apply Subtype.ext
        have h1 : ((algebraMap R (ESeries.finiteDegreeSubalgebra (R := R) degM e) r).1 :
          TauCeti.NovikovSeries R M e) =
            algebraMap R (TauCeti.NovikovSeries R M e) r := Subalgebra.coe_algebraMap _ r
        have h2 : ((algebraMap R (ESeries.finiteDegreeSubalgebra (R := R) degC wt) r).1 :
          TauCeti.NovikovSeries R C wt) =
            algebraMap R (TauCeti.NovikovSeries R C wt) r := Subalgebra.coe_algebraMap _ r
        show PFun (algebraMap R (ESeries.finiteDegreeSubalgebra (R := R) degM e) r).1 =
          (algebraMap R (ESeries.finiteDegreeSubalgebra (R := R) degC wt) r).1
        rw [h1, h2, hP_alg r] }
  have hF_cont : Continuous F := by
    refine (hPFun_cont.comp continuous_subtype_val).subtype_mk (fun a => hmem a.1 a.2)
  refine ⟨F, hF_cont, ?_, ?_, ?_⟩
  · intro f a
    exact hP_range f.1 a
  · intro f c hc
    exact hP_off f.1 hc
  · intro w f hf c hc
    obtain ⟨m, hmκ, hmne⟩ := hcoeff_ne f.1 c hc
    have : degC c = degM m := by rw [← hmκ, hdeg m]
    rw [this, hf m hmne]

end HodgeAtoms
