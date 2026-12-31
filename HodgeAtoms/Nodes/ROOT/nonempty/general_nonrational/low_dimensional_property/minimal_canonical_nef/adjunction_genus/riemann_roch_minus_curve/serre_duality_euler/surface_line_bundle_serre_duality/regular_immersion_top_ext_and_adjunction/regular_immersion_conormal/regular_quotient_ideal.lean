module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Local.Regular
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.KrullDimension.Regular

@[expose] public section

namespace HodgeAtoms

open IsLocalRing
universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.regular_immersion_conormal.regular_quotient_ideal"]
theorem regular_quotient_ideal
    (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (n c : ℕ) (hn : ringKrullDim A = n) (hc : c ≤ n)
    (J : Ideal A) (hJ : J ≠ ⊤) [IsRegularLocalRing (A ⧸ J)]
    (hJdim : ringKrullDim (A ⧸ J) = n - c) :
    ∃ f : Fin c → J,
      Ideal.span (Set.range (fun i => (f i : A))) = J ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun i => (IsLocalRing.maximalIdeal A).toCotangent
          ⟨(f i : A), (IsLocalRing.le_maximalIdeal hJ) (f i).property⟩) ∧
      RingTheory.Sequence.IsRegular A (List.ofFn fun i => (f i : A)) := by
  classical
  have choose_seed : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (d e : ℕ) (hd : ringKrullDim R = d) (I : Ideal R) (hI : I ≠ ⊤)
      [IsRegularLocalRing (R ⧸ I)] (hIdim : ringKrullDim (R ⧸ I) = d - e),
      0 < e → e ≤ d → ∃ x ∈ I, x ∉ maximalIdeal R ^ 2 := by
    intro R _ _ d e hd I hI _ hIdim he hed
    by_contra! hnot
    let m := maximalIdeal R
    let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
    have hmI : I ≤ m := le_maximalIdeal hI
    have hIle : I ≤ m ^ 2 := by
      intro x hx
      exact hnot x hx
    have hmap : m.map q = maximalIdeal (R ⧸ I) :=
      map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
    have hfgQ : (maximalIdeal (R ⧸ I) : Submodule (R ⧸ I) (R ⧸ I)).FG :=
      IsNoetherian.noetherian _
    obtain ⟨s, hs_card, hs_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank hfgQ
    have hLiftExists (y : R ⧸ I) (hy : y ∈ (s : Set (R ⧸ I))) :
        ∃ x, x ∈ m ∧ q x = y := by
      apply (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      rw [hmap, ← hs_span]
      exact Submodule.subset_span hy
    let lift : (R ⧸ I) → R := fun y =>
      if hy : y ∈ (s : Set (R ⧸ I)) then Classical.choose (hLiftExists y hy) else 0
    have hlift (y : R ⧸ I) (hy : y ∈ (s : Set (R ⧸ I))) :
        lift y ∈ m ∧ q (lift y) = y := by
      simpa only [lift, dite_eq_left hy] using Classical.choose_spec (hLiftExists y hy)
    let L : Finset R := s.image lift
    have himage : q '' (L : Set R) = (s : Set (R ⧸ I)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [L, Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rw [(hlift t ht).2]
        exact ht
      · intro hy
        refine ⟨lift y, ?_, (hlift y hy).2⟩
        change lift y ∈ s.image lift
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    let N : Ideal R := Ideal.span (L : Set R)
    have hmapN : N.map q = maximalIdeal (R ⧸ I) := by
      unfold N
      rw [Ideal.map_span, himage]
      exact hs_span
    have hsup : m ≤ N ⊔ m ^ 2 := by
      intro x hx
      have hqx : q x ∈ maximalIdeal (R ⧸ I) := by
        rw [← hmap]
        exact Ideal.mem_map_of_mem q hx
      have hqN : q x ∈ N.map q := by rw [hmapN]; exact hqx
      obtain ⟨y, hy, hqy⟩ :=
        (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hqN
      have hker : q (x - y) = 0 := by rw [map_sub, hqy]; simp
      have hsq : x - y ∈ m ^ 2 := hIle ((Ideal.Quotient.eq_zero_iff_mem).mp hker)
      rw [Submodule.mem_sup]
      exact ⟨y, hy, x - y, hsq, by simp⟩
    have hNle : m ≤ N :=
      Submodule.le_of_le_smul_of_le_jacobson (I := m) m.fg_of_isNoetherianRing
        (by rw [← Ideal.jacobson_bot]; exact (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
        (by simpa [smul_eq_mul, pow_two] using hsup)
    have hleN : N ≤ m := by
      apply Ideal.span_le.mpr
      intro x hx
      simp only [L, Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (hlift y hy).1
    have hNeq : m = N := le_antisymm hNle hleN
    have hdimspan : m.spanFinrank = d := by
      have h : (m.spanFinrank : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
        calc
          (m.spanFinrank : WithBot ℕ∞) = ringKrullDim R := IsRegularLocalRing.spanFinrank_maximalIdeal
          _ = d := hd
      exact_mod_cast h
    have hdimspanQ : (maximalIdeal (R ⧸ I)).spanFinrank = d - e := by
      have h : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = ((d - e : ℕ) : WithBot ℕ∞) := by
        calc
          ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = ringKrullDim (R ⧸ I) :=
            IsRegularLocalRing.spanFinrank_maximalIdeal
          _ = d - e := hIdim
      exact_mod_cast h
    have hbad : d ≤ d - e := by
      calc
        d = m.spanFinrank := hdimspan.symm
        _ = N.spanFinrank := congrArg Submodule.spanFinrank hNeq
        _ ≤ (L : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite
          (s := (L : Set R)) L.finite_toSet
        _ = L.card := Set.ncard_coe_finset L
        _ ≤ s.card := by
          change (s.image lift).card ≤ s.card
          exact Finset.card_image_le
        _ = (maximalIdeal (R ⧸ I)).spanFinrank := hs_card
        _ = d - e := hdimspanQ
    omega
  have quotient_by_regular_element : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (x : R) (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2),
      IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
        ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
    intro R _ _ x hx hx2
    have gen : ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {x : S},
        x ∈ maximalIdeal S → x ∉ maximalIdeal S ^ 2 →
        ((maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {x}))).spanFinrank + 1 ≤
          (maximalIdeal S).spanFinrank := by
      intro S _ _ _ x hx hx2
      let v : CotangentSpace S := (maximalIdeal S).toCotangent ⟨x, hx⟩
      have hv : v ≠ 0 := by
        simpa [v, Ideal.toCotangent_eq_zero] using hx2
      let W : Submodule (ResidueField S) (CotangentSpace S) := Submodule.span _ {v}
      let b := Module.finBasis (ResidueField S) (CotangentSpace S ⧸ W)
      have hfin : Module.finrank (ResidueField S) (CotangentSpace S ⧸ W) + 1 =
          (maximalIdeal S).spanFinrank := by
        rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
          ← Submodule.finrank_quotient_add_finrank W, finrank_span_singleton hv]
      have hsurj : Function.Surjective
          (fun y : maximalIdeal S => W.mkQ ((maximalIdeal S).toCotangent y)) :=
        W.mkQ_surjective.comp (Ideal.toCotangent_surjective _)
      choose y hy using fun i => hsurj (b i)
      let s : Set (maximalIdeal S) := insert ⟨x, hx⟩ (Set.range y)
      have hs : Submodule.span S s = ⊤ := by
        rw [← CotangentSpace.span_image_eq_top_iff]
        set T := Submodule.span (ResidueField S) ((maximalIdeal S).toCotangent '' s)
        have hvT : W ≤ T := by
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
        have hmap : T.map W.mkQ = ⊤ := by
          rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩, hy i⟩
        rwa [Submodule.map_mkQ_eq_top, sup_eq_right.mpr hvT] at hmap
      have hm : maximalIdeal S = Ideal.span (insert x (Set.range fun i => (y i : S))) := by
        have h := congrArg (Submodule.map (maximalIdeal S).subtype) hs
        rw [Submodule.map_span, Submodule.map_subtype_top] at h
        refine h.symm.trans (congrArg _ ?_)
        simp [s, Set.image_insert_eq, ← Set.range_comp]
        rfl
      have hq : (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {x})) =
          Ideal.span (Set.range fun i => Ideal.Quotient.mk (Ideal.span {x}) (y i : S)) := by
        conv_lhs => rw [hm]
        rw [Ideal.map_span, Set.image_insert_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
          Ideal.span_insert_zero, ← Set.range_comp]
        rfl
      rw [hq, ← hfin, add_le_add_iff_right]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    have hnonzero : x ≠ 0 := by
      intro h
      apply hx2
      rw [h]
      exact Ideal.zero_mem _
    have hdomain : IsDomain R := IsLocalRing.isDomain_of_isRegularLocalRing R
    have hxreg : IsSMulRegular R x := by
      intro a b hab
      exact hdomain.toIsCancelMulZero.mul_left_cancel_of_ne_zero hnonzero hab
    let Q := R ⧸ Ideal.span {x}
    have hq_ne_top : Ideal.span {x} ≠ ⊤ := by
      intro htop
      have hspanle : Ideal.span {x} ≤ maximalIdeal R := Ideal.span_le.mpr (by simpa using hx)
      have htople : (⊤ : Ideal R) ≤ maximalIdeal R := htop ▸ hspanle
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp htople)
    have hQnontrivial : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hq_ne_top
    have : Nontrivial Q := hQnontrivial
    let q : R →+* Q := Ideal.Quotient.mk _
    have : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    have : IsNoetherianRing Q := isNoetherianRing_of_surjective R Q q Ideal.Quotient.mk_surjective
    have hmap : (maximalIdeal R).map q = maximalIdeal Q :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have hgen : (maximalIdeal Q).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
      rw [← hmap]
      exact gen R hx hx2
    let n := (maximalIdeal R).spanFinrank
    have hnR : ringKrullDim R = n := by
      simpa [n] using (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
    have hgenN : (maximalIdeal Q).spanFinrank + 1 ≤ n := by simpa [n] using hgen
    have hdimQ : ringKrullDim R ≤ ringKrullDim Q + 1 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact Ideal.height_le_ringKrullDim_quotient_add_one hx
    have hle := ringKrullDim_le_spanFinrank_maximalIdeal Q
    have hreg : IsRegularLocalRing Q := by
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      rw [hnR] at hdimQ
      generalize ringKrullDim Q = D at hdimQ hle ⊢
      generalize (maximalIdeal Q).spanFinrank = d at hgenN hle ⊢
      induction D using WithBot.recBotCoe with
      | bot => simp at hdimQ
      | coe D =>
        induction D using ENat.recTopCoe with
        | top => exact WithBot.coe_le_coe.mpr le_top
        | coe e => norm_cast at hdimQ hle ⊢; omega
    have hdimExact : ringKrullDim Q + 1 = ringKrullDim R :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx
    exact ⟨hreg, hdimExact⟩
  have base_ideal_eq_bot : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (n : ℕ) (hn : ringKrullDim R = n) (I : Ideal R) (hI : I ≠ ⊤)
      [IsRegularLocalRing (R ⧸ I)],
      ringKrullDim (R ⧸ I) = n → I = ⊥ := by
    intro R _ _ n hn I hI _ hIdim
    by_contra hne
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra! h
      apply hne
      ext x
      constructor
      · intro hx
        exact h x hx
      · intro hx
        simp at hx
        simp [hx]
    obtain ⟨x, hxI, hx0⟩ := hex
    have hdomain : IsDomain R := IsLocalRing.isDomain_of_isRegularLocalRing R
    have hxreg : IsSMulRegular R x := by
      intro a b hab
      exact hdomain.toIsCancelMulZero.mul_left_cancel_of_ne_zero hx0 hab
    have hxm : x ∈ maximalIdeal R := (IsLocalRing.le_maximalIdeal hI) hxI
    have hle : Ideal.span {x} ≤ I := Ideal.span_le.mpr (by simpa using hxI)
    have hdimx : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hxm
    let f : R ⧸ Ideal.span {x} →+* R ⧸ I := Ideal.Quotient.factor hle
    have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
    have hdimle : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ Ideal.span {x}) :=
      ringKrullDim_le_of_surjective f hsurj
    have hbad : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R := by
      calc
        ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by gcongr
        _ = ringKrullDim R := hdimx
    rw [hIdim, hn] at hbad
    norm_cast at hbad
    omega
  have regular_cons_quotient : ∀ (R : Type u) [CommRing R] (x : R) (rs : List R)
      (hxreg : IsSMulRegular R x)
      (hseq : RingTheory.Sequence.IsRegular (R ⧸ Ideal.span {x})
        (rs.map (Ideal.Quotient.mk (Ideal.span {x})))),
      RingTheory.Sequence.IsRegular R (x :: rs) := by
    intro R _ x rs hxreg hseq
    classical
    let q : R →+* (R ⧸ Ideal.span {x}) := Ideal.Quotient.mk _
    have hp : (Ideal.span {x} : Submodule R R) = Ideal.ofList [x] • (⊤ : Submodule R R) := by simp
    let e0 : (R ⧸ Ideal.span {x}) ≃ₗ[R]
        (R ⧸ (Ideal.ofList [x] • (⊤ : Submodule R R))) :=
      Submodule.quotEquivOfEq _ _ hp
    let eInner := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R x []
    have eBot : (QuotSMulTop x R ⧸ Ideal.ofList ([] : List R) • (⊤ : Submodule R (QuotSMulTop x R)))
        ≃ₗ[R] QuotSMulTop x R := Submodule.quotEquivOfEqBot _ (by simp [Ideal.ofList_nil])
    let e := e0.trans (eInner.trans eBot)
    have hlist : List.Forall₂ (fun r s => ∀ y, e (r • y) = s • e y)
        (rs.map q) rs := by
      apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_same.mpr
      intro a _ y
      change e ((algebraMap R (R ⧸ Ideal.span {x}) a) • y) = a • e y
      exact e.map_smul a y
    have hseqTop : RingTheory.Sequence.IsRegular (QuotSMulTop x R) rs :=
      e.toAddEquiv.isRegular_congr hlist |>.mp hseq
    exact (RingTheory.Sequence.isRegular_cons_iff R x rs).mpr ⟨hxreg, hseqTop⟩
  have cotangent_head_cons : ∀ {R S : Type u} [CommRing R] [IsLocalRing R]
      [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
      (x : R) (hx : x ∈ maximalIdeal R) (hxq : algebraMap R S x = 0)
      (k : ℕ) (g : Fin k → R) (hg : ∀ i, g i ∈ maximalIdeal R)
      (hx2 : x ∉ (maximalIdeal R) ^ 2)
      (hcond : maximalIdeal R ≤ (maximalIdeal S).comap (Algebra.ofId R S))
      (hli : LinearIndependent (ResidueField S)
        (fun i => (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S)
          (Algebra.ofId R S) hcond) ((maximalIdeal R).toCotangent ⟨g i, hg i⟩))),
      LinearIndependent (ResidueField R) (Fin.cons
        ((maximalIdeal R).toCotangent ⟨x, hx⟩)
        (fun i => (maximalIdeal R).toCotangent ⟨g i, hg i⟩)) := by
    intro R S _ _ _ _ _ _ x hx hxq k g hg hx2 hcond hli
    let φ := Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) (Algebra.ofId R S) hcond
    have hcondx : (Algebra.ofId R S) x ∈ maximalIdeal S := by
      change x ∈ (maximalIdeal S).comap (Algebra.ofId R S)
      exact hcond hx
    have hq0 : (Algebra.ofId R S) x = 0 := by
      change algebraMap R S x = 0
      exact hxq
    have htargetzero : (maximalIdeal S).toCotangent ⟨(Algebra.ofId R S) x, hcondx⟩ = 0 := by
      apply (Ideal.toCotangent_eq_zero _ _).2
      simpa only [hq0] using (Ideal.zero_mem ((maximalIdeal S) ^ 2))
    have hmapx : φ ((maximalIdeal R).toCotangent ⟨x, hx⟩) =
        (maximalIdeal S).toCotangent ⟨(Algebra.ofId R S) x, hcondx⟩ := by
      dsimp [φ]
    have hxzero : φ ((maximalIdeal R).toCotangent ⟨x, hx⟩) = 0 := by rw [hmapx]; exact htargetzero
    have hterm (a : ResidueField R) (r : R) (hr : residue R r = a)
        (v : CotangentSpace R) : φ (a • v) =
          (IsLocalRing.ResidueField.map (algebraMap R S) a) • φ v := by
      have hleft : (residue R r) • v = r • v := by
        change (algebraMap R (ResidueField R) r) • _ = _
        exact algebraMap_smul (R := R) (A := ResidueField R) _ _
      have hright : (IsLocalRing.ResidueField.map (algebraMap R S) (residue R r)) • φ v =
          r • φ v := by
        rw [IsLocalRing.ResidueField.map_residue]
        change (algebraMap S (ResidueField S) (algebraMap R S r)) • _ = _
        rw [algebraMap_smul (R := S) (A := ResidueField S) (M := CotangentSpace S)]
        exact IsScalarTower.algebraMap_smul S r _
      calc
        _ = φ ((residue R r) • v) := by rw [hr]
        _ = φ (r • v) := congrArg φ hleft
        _ = r • φ v := map_smul φ _ _
        _ = _ := by rw [← hr]; exact hright.symm
    have hmap_inj : Function.Injective (IsLocalRing.ResidueField.map (algebraMap R S)) :=
      RingHom.injective _
    have htail : LinearIndependent (ResidueField R)
        (fun i => (maximalIdeal R).toCotangent ⟨g i, hg i⟩) := by
      apply (linearIndependent_iff').2
      intro s a hs i hi
      choose r hr using fun j => IsLocalRing.residue_surjective (a j)
      have hsum : (∑ j ∈ s, (IsLocalRing.ResidueField.map (algebraMap R S) (a j)) •
          φ ((maximalIdeal R).toCotangent ⟨g j, hg j⟩)) = 0 := by
        calc
          _ = ∑ j ∈ s, φ (a j • (maximalIdeal R).toCotangent ⟨g j, hg j⟩) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact (hterm (a j) (r j) (hr j) _).symm
          _ = φ (∑ j ∈ s, a j • (maximalIdeal R).toCotangent ⟨g j, hg j⟩) :=
            (map_sum φ _ s).symm
          _ = 0 := by rw [hs]; exact map_zero φ
      have hc := (linearIndependent_iff'.mp hli) s
        (fun j => IsLocalRing.ResidueField.map (algebraMap R S) (a j)) hsum
      exact hmap_inj (by simpa using hc i hi)
    have hheadnotspan : (maximalIdeal R).toCotangent ⟨x, hx⟩ ∉
        Submodule.span (ResidueField R)
          (Set.range (fun i => (maximalIdeal R).toCotangent ⟨g i, hg i⟩)) := by
      intro hs
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ResidueField R)).mp hs
      choose r hr using fun i => IsLocalRing.residue_surjective (a i)
      have hsum : (∑ i, (IsLocalRing.ResidueField.map (algebraMap R S) (a i)) •
          φ ((maximalIdeal R).toCotangent ⟨g i, hg i⟩)) = 0 := by
        calc
          _ = ∑ i, φ (a i • (maximalIdeal R).toCotangent ⟨g i, hg i⟩) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hterm (a i) (r i) (hr i) _).symm
          _ = φ (∑ i, a i • (maximalIdeal R).toCotangent ⟨g i, hg i⟩) :=
            (map_sum φ _ _).symm
          _ = 0 := by rw [ha]; exact hxzero
      have hc := (linearIndependent_iff').mp hli Finset.univ
        (fun j => IsLocalRing.ResidueField.map (algebraMap R S) (a j)) hsum
      have ha0 : ∀ i, a i = 0 := fun i => hmap_inj (by simpa using hc i (Finset.mem_univ i))
      have ha_sum : (∑ i, a i • (maximalIdeal R).toCotangent ⟨g i, hg i⟩) = 0 := by simp [ha0]
      rw [ha] at ha_sum
      have hx0 : (maximalIdeal R).toCotangent ⟨x, hx⟩ = 0 := ha_sum
      exact hx2 ((Ideal.toCotangent_eq_zero _ _).mp hx0)
    exact LinearIndependent.finCons htail hheadnotspan
  have main : ∀ (c : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (n : ℕ) (hn : ringKrullDim R = n) (hc : c ≤ n)
      (I : Ideal R) (hI : I ≠ ⊤) [IsRegularLocalRing (R ⧸ I)]
      (hIdim : ringKrullDim (R ⧸ I) = n - c),
      ∃ f : Fin c → I,
        Ideal.span (Set.range (fun i => (f i : R))) = I ∧
        LinearIndependent (ResidueField R)
          (fun i => (maximalIdeal R).toCotangent
            ⟨(f i : R), (le_maximalIdeal hI) (f i).property⟩) ∧
        RingTheory.Sequence.IsRegular R (List.ofFn fun i => (f i : R)) := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro R _ _ n hn hc I hI _ hIdim
      by_cases hc0 : c = 0
      · subst c
        have hIdim0 : ringKrullDim (R ⧸ I) = n := by simpa using hIdim
        have hIbot : I = ⊥ := base_ideal_eq_bot R n hn I hI hIdim0
        let f : Fin 0 → I := Fin.elim0
        refine ⟨f, ?_, ?_, ?_⟩
        · simp [hIbot, f]
        · exact linearIndependent_empty_type
        · simpa [f] using (RingTheory.Sequence.IsRegular.nil R R)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
        have hk_lt : k < k + 1 := Nat.lt_succ_self k
        have hkdim : k + 1 ≤ n := hc
        obtain ⟨x, hxI, hx2⟩ := choose_seed R n (k + 1) hn I hI hIdim (by omega) hkdim
        have hxm : x ∈ maximalIdeal R := (le_maximalIdeal hI) hxI
        have hx0 : x ≠ 0 := by
          intro h
          apply hx2
          rw [h]
          exact Ideal.zero_mem _
        have hdomain : IsDomain R := IsLocalRing.isDomain_of_isRegularLocalRing R
        have hxreg : IsSMulRegular R x := by
          intro a b hab
          exact hdomain.toIsCancelMulZero.mul_left_cancel_of_ne_zero hx0 hab
        let X : Ideal R := Ideal.span {x}
        have hXleM : X ≤ maximalIdeal R := Ideal.span_le.mpr (by simpa [X] using hxm)
        have hXne : X ≠ ⊤ := by
          intro ht
          have : (⊤ : Ideal R) ≤ maximalIdeal R := ht ▸ hXleM
          exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp this)
        have : Nontrivial (R ⧸ X) := Ideal.Quotient.nontrivial_iff.mpr hXne
        let Q := R ⧸ X
        let q : R →+* Q := Ideal.Quotient.mk X
        have : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
        have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
        have hQinfo := quotient_by_regular_element R x hxm hx2
        have : IsRegularLocalRing Q := hQinfo.1
        have hQdim : ringKrullDim Q = ((n - 1 : ℕ) : WithBot ℕ∞) := by
          have hQspanCast : ((maximalIdeal Q).spanFinrank + 1 : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
            calc
              ((maximalIdeal Q).spanFinrank + 1 : WithBot ℕ∞) =
                  (maximalIdeal Q).spanFinrank + 1 := by norm_cast
              _ = ringKrullDim Q + 1 := by rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
              _ = ringKrullDim R := hQinfo.2
              _ = n := hn
          have hQspan : (maximalIdeal Q).spanFinrank + 1 = n := by exact_mod_cast hQspanCast
          have hQspanPred : (maximalIdeal Q).spanFinrank = n - 1 := by omega
          calc
            ringKrullDim Q = (maximalIdeal Q).spanFinrank := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
            _ = ((n - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hQspanPred
        have hk_le : k ≤ n - 1 := by omega
        have hXleI : X ≤ I := Ideal.span_le.mpr (by simpa [X] using hxI)
        let I' : Ideal Q := I.map q
        let fac : Q →+* (R ⧸ I) := Ideal.Quotient.factor hXleI
        have hfac_surj : Function.Surjective fac := Ideal.Quotient.factor_surjective hXleI
        have hfac_ker : RingHom.ker fac = I' := by
          simpa [I', X, q] using (Ideal.Quotient.factor_ker hXleI)
        let e : (Q ⧸ I') ≃+* (R ⧸ I) :=
          (Ideal.quotEquivOfEq hfac_ker.symm).trans
            (RingHom.quotientKerEquivOfSurjective hfac_surj)
        have hRnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
        obtain ⟨a, b, hab⟩ := hRnt.exists_pair_ne
        have hQJnt : Nontrivial (Q ⧸ I') := by
          refine ⟨⟨e.symm a, e.symm b, ?_⟩⟩
          intro heq
          exact hab (by simpa using congrArg e heq)
        have hI'ne : I' ≠ ⊤ := (Ideal.Quotient.nontrivial_iff.mp hQJnt)
        have : IsRegularLocalRing (Q ⧸ I') := IsRegularLocalRing.of_ringEquiv e.symm
        have hI'dim : ringKrullDim (Q ⧸ I') = ((n - 1 - k : ℕ) : WithBot ℕ∞) := by
          calc
            ringKrullDim (Q ⧸ I') = ringKrullDim (R ⧸ I) := ringKrullDim_eq_of_ringEquiv e
            _ = ((n - (k + 1) : ℕ) : WithBot ℕ∞) := hIdim
            _ = ((n - 1 - k : ℕ) : WithBot ℕ∞) := by
              congr 1
              omega
        obtain ⟨g, hggen, hgli, hgseq⟩ := ih k hk_lt Q (n - 1) hQdim hk_le I' hI'ne hI'dim
        have hexists (i : Fin k) : ∃ y : R, y ∈ I ∧ q y = (g i : Q) := by
          apply (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
          exact (g i).property
        choose y hy using hexists
        have hym : ∀ i, y i ∈ maximalIdeal R := fun i =>
          (le_maximalIdeal hI) (hy i).1
        let f : Fin (k + 1) → I := Fin.cons ⟨x, hxI⟩ (fun i => ⟨y i, (hy i).1⟩)
        have hxq : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
        let K : Ideal R := Ideal.span (Set.range fun i : Fin (k + 1) => (f i : R))
        have hqfrange : Set.range (fun i : Fin (k + 1) => q (f i : R)) =
            insert (0 : Q) (Set.range fun i : Fin k => (g i : Q)) := by
          ext z
          constructor
          · rintro ⟨i, rfl⟩
            cases i using Fin.cases with
            | zero =>
                exact Set.mem_insert_iff.mpr (Or.inl hxq)
            | succ i => exact Set.mem_insert_of_mem _ ⟨i, (hy i).2.symm⟩
          · intro hz
            rcases Set.mem_insert_iff.mp hz with hz0 | hz
            · refine ⟨0, ?_⟩
              rw [hz0]
              simpa [f] using hxq
            · rcases hz with ⟨i, rfl⟩
              refine ⟨Fin.succ i, ?_⟩
              exact (hy i).2
        have hmapK : K.map q = I' := by
          calc
            K.map q = Ideal.span (q '' Set.range (fun i : Fin (k + 1) => (f i : R))) := by
              change Ideal.map q (Ideal.span (Set.range (fun i : Fin (k + 1) => (f i : R)))) = _
              rw [Ideal.map_span]
            _ = Ideal.span (Set.range (fun i : Fin (k + 1) => q (f i : R))) := by
              congr 1
              ext z
              constructor
              · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
                exact ⟨i, rfl⟩
              · rintro ⟨i, rfl⟩
                exact ⟨f i, ⟨i, rfl⟩, rfl⟩
            _ = Ideal.span (insert (0 : Q) (Set.range fun i : Fin k => (g i : Q))) := by rw [hqfrange]
            _ = I' := by rw [Ideal.span_insert_zero]; exact hggen
        have hKleI : K ≤ I := by
          apply Ideal.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact (f i).property
        have hXleK : X ≤ K := by
          apply Ideal.span_le.mpr
          rintro z hz
          rcases Set.mem_singleton_iff.mp hz with rfl
          exact Ideal.subset_span ⟨0, by simp [f]⟩
        have hkerq : RingHom.ker q = X := by
          dsimp [q, X]
          exact Ideal.mk_ker
        have hkerleI : RingHom.ker q ≤ I := by rw [hkerq]; exact hXleI
        have hkerleK : RingHom.ker q ≤ K := by rw [hkerq]; exact hXleK
        have hcomapK : (K.map q).comap q = K := by
          rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective K]
          rw [sup_eq_left.mpr hkerleK]
        have hgen : K = I := by
          calc
            K = (K.map q).comap q := hcomapK.symm
            _ = (I'.comap q) := by rw [hmapK]
            _ = (I.map q).comap q := rfl
            _ = I ⊔ RingHom.ker q := Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective I
            _ = I := sup_eq_left.mpr hkerleI
        have hcond : maximalIdeal R ≤ (maximalIdeal Q).comap (Algebra.ofId R Q) := by
          change maximalIdeal R ≤ (maximalIdeal Q).comap (algebraMap R Q)
          exact (IsLocalRing.maximalIdeal_comap q).symm.le
        have hGQm (i : Fin k) : (g i : Q) ∈ maximalIdeal Q :=
          (le_maximalIdeal hI'ne) (g i).property
        have hmaptail (i : Fin k) :
            (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal Q) (Algebra.ofId R Q) hcond)
              ((maximalIdeal R).toCotangent ⟨y i, hym i⟩) =
            (maximalIdeal Q).toCotangent ⟨(g i : Q), hGQm i⟩ := by
          have hyq : (Algebra.ofId R Q) (y i) = (g i : Q) := by
            change q (y i) = (g i : Q)
            exact (hy i).2
          rw [Ideal.mapCotangent_toCotangent]
          congr 1
          apply Subtype.ext
          exact hyq
        have hliφ : LinearIndependent (ResidueField Q)
            (fun i => (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal Q)
              (Algebra.ofId R Q) hcond) ((maximalIdeal R).toCotangent ⟨y i, hym i⟩)) := by
          have heq : (fun i => (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal Q)
              (Algebra.ofId R Q) hcond) ((maximalIdeal R).toCotangent ⟨y i, hym i⟩)) =
              (fun i => (maximalIdeal Q).toCotangent ⟨(g i : Q), hGQm i⟩) := by
            funext i
            exact hmaptail i
          rw [heq]
          exact hgli
        have hLI : LinearIndependent (ResidueField R)
            (Fin.cons ((maximalIdeal R).toCotangent ⟨x, hxm⟩)
              (fun i => (maximalIdeal R).toCotangent ⟨y i, hym i⟩)) :=
          cotangent_head_cons x hxm (by
            change (Ideal.Quotient.mk X) x = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x))
            k y hym hx2 hcond hliφ
        let rs : List R := List.ofFn fun i : Fin k => y i
        have hqfun : q ∘ y = fun i => (g i : Q) := by
          funext i
          exact (hy i).2
        have hseqQ : RingTheory.Sequence.IsRegular Q
            ((rs.map q)) := by
          have hlistQ : rs.map q = List.ofFn (fun i => (g i : Q)) := by simp [rs, hqfun]
          rw [hlistQ]
          exact hgseq
        have hseqR : RingTheory.Sequence.IsRegular R (x :: rs) :=
          regular_cons_quotient R x rs hxreg (by simpa [q] using hseqQ)
        have hlist : List.ofFn (fun i : Fin (k + 1) => (f i : R)) = x :: rs := by
          simp [f, rs]
        refine ⟨f, ?_, ?_, ?_⟩
        · simpa [K] using hgen
        · have hvec : (fun i : Fin (k + 1) => (maximalIdeal R).toCotangent
              ⟨(f i : R), (le_maximalIdeal hI) (f i).property⟩) =
              Fin.cons ((maximalIdeal R).toCotangent ⟨x, hxm⟩)
                (fun i => (maximalIdeal R).toCotangent ⟨y i, hym i⟩) := by
            funext i
            cases i using Fin.cases with
            | zero => simp [f]
            | succ i => simp [f]
          rw [hvec]
          exact hLI
        · rw [hlist]
          exact hseqR
  exact main c A n hn hc J hJ hJdim


end HodgeAtoms
