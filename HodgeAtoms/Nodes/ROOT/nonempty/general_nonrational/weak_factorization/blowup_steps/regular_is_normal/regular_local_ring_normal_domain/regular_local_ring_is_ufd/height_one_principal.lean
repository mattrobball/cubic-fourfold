module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

@[expose] public section

namespace HodgeAtoms

/-- The height-one-prime principality step in Stacks 0AG0. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd.height_one_principal"]
theorem regularLocalRing_heightOne_isPrincipal (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    p.IsPrincipal := by
  open CategoryTheory CategoryTheory.Limits IsLocalRing Ideal Module RingTheory.Sequence in
  open scoped Pointwise TensorProduct in
  have regularLocalUFD : ∀ (R : Type u_1) [CommRing R] [IsRegularLocalRing R],
      IsDomain R ∧ UniqueFactorizationMonoid R := by
      intro R _ _
      classical
      open IsLocalRing in
      have gen : ∀ (S : Type u_1) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {x : S},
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
          rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
                (maximalIdeal S).fg_of_isNoetherianRing,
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
      open IsLocalRing in
      have quotientRegular : ∀ (S : Type u_1) [CommRing S] [IsRegularLocalRing S] {x : S},
          x ∈ maximalIdeal S → x ∉ maximalIdeal S ^ 2 →
          IsRegularLocalRing (S ⧸ Ideal.span {x}) := by
        intro S _ _ x hx hx2
        have hne : Ideal.span {x} ≠ ⊤ := fun h =>
          (maximalIdeal.isMaximal S).ne_top
            (top_le_iff.mp (h ▸ Ideal.span_le.mpr (by simpa using hx)))
        have : Nontrivial (S ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
        have : IsLocalRing (S ⧸ Ideal.span {x}) :=
          IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
        have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
          IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        have hmap : (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {x})) =
            maximalIdeal (S ⧸ Ideal.span {x}) := by
          ext z
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp [sup_eq_left.mpr (le_maximalIdeal hne)]
        have hgen := gen S hx hx2
        let n : ℕ := (maximalIdeal S).spanFinrank
        have hn : (maximalIdeal S).spanFinrank = n := rfl
        have hdim : ringKrullDim S = n := by
          rw [← hn]
          exact IsRegularLocalRing.spanFinrank_maximalIdeal.symm
        rw [hmap, hn] at hgen
        have hdimQ : ringKrullDim S ≤ ringKrullDim (S ⧸ Ideal.span {x}) + 1 := by
          rw [← maximalIdeal_height_eq_ringKrullDim]
          exact Ideal.height_le_ringKrullDim_quotient_add_one hx
        let _ : IsNoetherianRing (S ⧸ Ideal.span {x}) :=
          isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
        have hle := ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ Ideal.span {x})
        refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
        rw [hdim] at hdimQ
        generalize ringKrullDim (S ⧸ Ideal.span {x}) = D at hdimQ hle ⊢
        generalize (maximalIdeal (S ⧸ Ideal.span {x})).spanFinrank = d at hgen hle ⊢
        induction D using WithBot.recBotCoe with
        | bot => simp at hdimQ
        | coe D =>
          induction D using ENat.recTopCoe with
          | top => exact WithBot.coe_le_coe.mpr le_top
          | coe e =>
            norm_cast at hdimQ hle ⊢
            omega
      have regularDomain : ∀ (S : Type u_1) [CommRing S] [IsRegularLocalRing S],
          IsDomain S := by
        intro S _ _
        open IsLocalRing in
        have key : ∀ n : ℕ, ∀ (S : Type u_1) [CommRing S] [IsRegularLocalRing S],
            (maximalIdeal S).spanFinrank = n → IsDomain S := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
          intro S _ _ hn
          have hdim : ringKrullDim S = n := by
            rw [← hn]; exact IsRegularLocalRing.spanFinrank_maximalIdeal.symm
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · have hm : maximalIdeal S = ⊥ :=
              (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal S).fg_of_isNoetherianRing).mp hn
            exact (isField_iff_maximalIdeal_eq.mpr hm).isDomain
          have hdpos : 0 < ringKrullDim S := by rw [hdim]; exact_mod_cast hpos
          have hsq : ¬ maximalIdeal S ≤ maximalIdeal S ^ 2 := by
            intro hle
            have hbot : maximalIdeal S = ⊥ :=
              Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal S) (maximalIdeal S)
                (maximalIdeal S).fg_of_isNoetherianRing (by rwa [smul_eq_mul, ← pow_two])
                (by rw [← Ideal.jacobson_bot]; exact (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
            rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hbot)] at hdpos
            exact lt_irrefl _ hdpos
          have hmin : ∀ p ∈ minimalPrimes S, p ≠ maximalIdeal S := by
            rintro p hp rfl
            have h0 := Ideal.height_eq_zero_iff.mpr hp
            rw [← maximalIdeal_height_eq_ringKrullDim, h0] at hdpos
            exact lt_irrefl _ hdpos
          obtain ⟨x, hxm, hx2, hxp⟩ : ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧
              ∀ p ∈ minimalPrimes S, x ∉ p := by
            have hfin := minimalPrimes.finite_of_isNoetherianRing S
            by_contra! h
            have hsub : (maximalIdeal S : Set S) ⊆
                ⋃ i ∈ (↑(insert (maximalIdeal S ^ 2) hfin.toFinset) : Set (Ideal S)),
                  (id i : Set S) := by
              intro z hz
              simp only [Finset.coe_insert, Set.Finite.coe_toFinset, Set.mem_iUnion,
                Set.mem_insert_iff, exists_prop, id]
              by_cases hz2 : z ∈ maximalIdeal S ^ 2
              · exact ⟨_, Or.inl rfl, hz2⟩
              · obtain ⟨p, hp, hzp⟩ := h z hz hz2
                exact ⟨p, Or.inr hp, hzp⟩
            obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime (f := id) (maximalIdeal S ^ 2)
              (maximalIdeal S ^ 2) (fun i hi h1 _ => by
                simp only [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
                exact Ideal.IsMinimalPrime.isPrime (hi.resolve_left h1))).mp hsub
            simp only [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
            rcases hi with rfl | hi
            · exact hsq hle
            · have := Ideal.IsMinimalPrime.isPrime hi
              exact hmin i hi ((maximalIdeal.isMaximal S).eq_of_le this.ne_top hle).symm
          have hne : Ideal.span {x} ≠ ⊤ := fun h =>
            (maximalIdeal.isMaximal S).ne_top
              (top_le_iff.mp (h ▸ Ideal.span_le.mpr (by simpa using hxm)))
          have : Nontrivial (S ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
          have : IsLocalRing (S ⧸ Ideal.span {x}) :=
            IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
          have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
            IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
          have hmap : (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {x})) =
              maximalIdeal (S ⧸ Ideal.span {x}) := by
            ext z
            obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp [sup_eq_left.mpr (le_maximalIdeal hne)]
          have hgen := gen S hxm hx2
          rw [hmap, hn] at hgen
          have hdimQ : ringKrullDim S ≤ ringKrullDim (S ⧸ Ideal.span {x}) + 1 := by
            rw [← maximalIdeal_height_eq_ringKrullDim]
            exact Ideal.height_le_ringKrullDim_quotient_add_one hxm
          let _ : IsNoetherianRing (S ⧸ Ideal.span {x}) :=
            isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
          have hle := ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ Ideal.span {x})
          let hregular : IsRegularLocalRing (S ⧸ Ideal.span {x}) :=
            quotientRegular S hxm hx2
          have hQ : IsDomain (S ⧸ Ideal.span {x}) := ih _ (by omega) _ rfl
          have hprime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hQ
          obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {x})
          have hxp' : x ∉ p := hxp p hp
          have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
          have hpsmul : p ≤ maximalIdeal S • p := by
            intro z hz
            obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp (hpx hz)
            have hw : w ∈ p := (hpp.mem_or_mem hz).resolve_right hxp'
            rw [mul_comm]
            exact Ideal.mul_mem_mul hxm hw
          have hbot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal S) p
            (IsNoetherian.noetherian p) hpsmul
            (by rw [← Ideal.jacobson_bot]; exact (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
          subst hbot
          exact IsDomain.of_bot_isPrime S
        exact key _ S rfl
      have hfdloc : ∀ (R : Type u_1) [CommRing R] [IsRegularLocalRing R],
          (∀ (M : ModuleCat.{u_1} R) [Module.Finite R M],
            ∃ n, HasProjectiveDimensionLE M n) ∧
          (∀ (p : Ideal R) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p)) := by
        intro R _ _
        classical
        have hRnoeth : IsNoetherianRing R := IsRegularLocalRing.toIsNoetherian (R := R)
        have regularFree : ∀ (A : Type u_1) [CommRing A] (x : A), IsSMulRegular A x →
            ∀ (M : Type u_1) [AddCommGroup M] [Module A M] [Module.Free A M], IsSMulRegular M x := by
          intro A _ x hx M _ _ hM
          rcases hM with ⟨⟨I, ⟨e⟩⟩⟩
          rw [e.isSMulRegular_congr]
          apply IsSMulRegular.of_right_eq_zero_of_smul
          intro y hy
          ext i
          apply hx.right_eq_zero_of_smul
          rw [← Finsupp.smul_apply, hy, Finsupp.zero_apply]
        have pdQuot : ∀ (A : Type u_1) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
            (M : ModuleCat.{u_1} A) [Module.Finite A M] (x : A), IsSMulRegular A x →
            IsSMulRegular M x → x ∈ maximalIdeal A → ∀ n,
            HasProjectiveDimensionLE M n ↔
            HasProjectiveDimensionLE (ModuleCat.of (A ⧸ Ideal.span {x}) (QuotSMulTop x M)) n := by
          intro A _ _ _ M _ x hAx hMx hxm n
          have : Nontrivial (A ⧸ Ideal.span {x}) :=
            Ideal.Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
          have : IsLocalRing (A ⧸ Ideal.span {x}) :=
            IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
          induction n generalizing M with
          | zero =>
            simp only [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
            rw [← IsProjective.iff_projective, ← IsProjective.iff_projective]
            have := Module.finitePresentation_of_finite A M
            have := Module.Finite.of_restrictScalars_finite A (A ⧸ Ideal.span {x}) (QuotSMulTop x M)
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have := (Module.free_quotSMulTop_iff_free A M (by rw [← Ideal.jacobson_bot]; exact maximalIdeal_le_jacobson _ hxm) hMx).mpr
                Module.free_of_flat_of_isLocalRing
              exact Module.Projective.of_free
            · have := (Module.free_quotSMulTop_iff_free A M (by rw [← Ideal.jacobson_bot]; exact maximalIdeal_le_jacobson _ hxm) hMx).mp
                Module.free_of_flat_of_isLocalRing
              exact Module.Projective.of_free
          | succ n ih =>
            obtain ⟨N, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation A M
            let S := f.shortComplexKer
            have hS := LinearMap.shortExact_shortComplexKer hf
            have hN : IsSMulRegular N x := regularFree A x hAx N
            have hK : IsSMulRegular f.ker x := hN.submodule _ _
            let q₁ := (QuotSMulTop.map x f.ker.subtype).extendScalarsOfSurjective
              (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
            let q₂ := (QuotSMulTop.map x f).extendScalarsOfSurjective
              (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
            have he : Function.Exact q₁ q₂ := QuotSMulTop.map_exact x f.exact_subtype_ker_map hf
            let Sx := ModuleCat.shortComplexOfCompEqZero q₁ q₂ he.linearMap_comp_eq_zero
            have hinj : Function.Injective q₁ := by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro y hy
              obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
              change (Submodule.Quotient.mk (y' : N) : QuotSMulTop x N) = 0 at hy
              rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hy
              obtain ⟨z, _, hz⟩ := hy
              have hzK : z ∈ f.ker := by
                have hyK := y'.2
                rw [← hz, LinearMap.mem_ker, map_smul] at hyK
                exact hMx.right_eq_zero_of_smul hyK
              rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
              exact ⟨⟨z, hzK⟩, trivial, Subtype.val_inj.mp hz⟩
            have hSx := ModuleCat.shortComplex_shortExact Sx he hinj (QuotSMulTop.map_surjective x hf)
            have := Module.finitePresentation_of_finite A N
            exact ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).trans (ih S.X₁ hK)).trans
              (hSx.hasProjectiveDimensionLT_X₃_iff n inferInstance).symm
        have finitePD : ∀ (A : Type u_1) [CommRing A] [IsRegularLocalRing A]
            (M : ModuleCat.{u_1} A) [Module.Finite A M], ∃ n, HasProjectiveDimensionLE M n := by
          intro A _ _ M _
          let hdomain : IsDomain A := regularDomain A
          obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d :=
            ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩
          induction d generalizing A M with
          | zero =>
            have hm : maximalIdeal A = ⊥ :=
              (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal A).fg_of_isNoetherianRing).mp
                (by exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hd)
            let _ := (isField_iff_maximalIdeal_eq.mpr hm).toField
            exact ⟨0, inferInstance⟩
          | succ d ih =>
            obtain ⟨x, hxm, hx2⟩ := Set.exists_of_ssubset
              (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero (by rw [hd]; exact_mod_cast d.succ_ne_zero))
            have hx0 : x ≠ 0 := fun h ↦ hx2 (by simp [h])
            have hAx : IsSMulRegular A x :=
              Module.Flat.isSMulRegular_of_nonZeroDivisors (R := A) (M := A)
                (mem_nonZeroDivisors_of_ne_zero hx0)
            have : IsRegularLocalRing (A ⧸ Ideal.span {x}) :=
              quotientRegular A hxm hx2
            have hdim : ringKrullDim (A ⧸ Ideal.span {x}) = d := by
              have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hAx hxm
              rwa [hd, Nat.cast_succ, ENat.WithBot.add_one_cancel] at hdim
            obtain ⟨N, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation A M
            have hK : IsSMulRegular f.ker x := (regularFree A x hAx N).submodule _ _
            have := Module.Finite.of_restrictScalars_finite A (A ⧸ Ideal.span {x}) (QuotSMulTop x f.ker)
            obtain ⟨n, hn⟩ := ih (A ⧸ Ideal.span {x})
              (ModuleCat.of (A ⧸ Ideal.span {x}) (QuotSMulTop x f.ker)) hdim
            have hKn := (pdQuot A (ModuleCat.of A f.ker) x hAx hK hxm n).mpr hn
            exact ⟨n + 1, (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃
              (n + 1) hKn inferInstance⟩
        have freeOfSocle : ∀ (A : Type u_1) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
            (a : A), a ≠ 0 → (∀ r ∈ maximalIdeal A, r * a = 0) →
            ∀ (n : ℕ) (M : ModuleCat.{u_1} A) [Module.Finite A M],
            HasProjectiveDimensionLE M n → Module.Free A M := by
          intro A _ _ _ a ha hs n
          induction n with
          | zero =>
            intro M _ hn
            have : Module.Projective A M := (IsProjective.iff_projective M).mpr
              (projective_iff_hasProjectiveDimensionLT_one.mpr hn)
            exact Module.free_of_flat_of_isLocalRing
          | succ n ih =>
            intro M _ hn
            let k := A ⧸ maximalIdeal A
            let _ : Field k := Ideal.Quotient.field (maximalIdeal A)
            have : Module.Finite k (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) :=
              Module.Finite.of_restrictScalars_finite A k _
            obtain ⟨ι, ⟨b⟩⟩ := Basis.exists_basis k (M ⧸ maximalIdeal A • (⊤ : Submodule A M))
            let _ := FiniteDimensional.fintypeBasisIndex b
            let g := (b.repr.restrictScalars A).symm.toLinearMap.comp
              (Finsupp.mapRange.linearMap (Submodule.mkQ (maximalIdeal A)))
            obtain ⟨f, hf⟩ := Module.projective_lifting_property
              (Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M))) g (Submodule.mkQ_surjective _)
            have hfs : Function.Surjective f := by
              have hg : Function.Surjective g := (b.repr.restrictScalars A).symm.surjective.comp
                (Finsupp.mapRange_surjective _ (map_zero _) (Submodule.mkQ_surjective _))
              rw [← hf, ← LinearMap.range_eq_top, LinearMap.range_comp] at hg
              exact LinearMap.range_eq_top.mp (IsLocalRing.map_mkQ_eq_top.mp hg)
            have hKpd := (LinearMap.shortExact_shortComplexKer hfs).hasProjectiveDimensionLT_X₃_iff n
              (inferInstance : CategoryTheory.Projective (ModuleCat.of A (ι →₀ A))) |>.mp hn
            have hKF : Module.Free A f.ker := ih (ModuleCat.of A f.ker) hKpd
            have hK0 : f.ker = ⊥ := by
              by_contra hK0
              have : Nontrivial f.ker := Submodule.nontrivial_iff_ne_bot.mpr hK0
              have haK : a ∈ Module.annihilator A f.ker := by
                apply Module.mem_annihilator.mpr
                intro y
                apply Subtype.val_injective
                change a • (y : ι →₀ A) = 0
                have hg0 : g y = 0 := by
                  rw [← hf, LinearMap.comp_apply, LinearMap.mem_ker.mp y.2, map_zero]
                have hcoords : ∀ i, y.val i ∈ maximalIdeal A := by
                  have hzero : Finsupp.mapRange.linearMap (Submodule.mkQ (maximalIdeal A)) y = 0 :=
                    (b.repr.restrictScalars A).symm.injective (by simpa [g] using hg0)
                  intro i
                  have hzeroi := congrArg (fun v : ι →₀ k ↦ v i) hzero
                  exact Ideal.Quotient.eq_zero_iff_mem.mp hzeroi
                ext i
                exact (mul_comm a (y.val i)).trans (hs (y.val i) (hcoords i))
              have hAnn : Module.annihilator A f.ker = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
              have : a = 0 := by simpa only [hAnn, Submodule.mem_bot] using haK
              exact ha this
            exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hK0, hfs⟩)
        have parameter : ∀ (A : Type u_1) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
            maximalIdeal A ≠ ⊥ → (∃ n, HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) n) →
            ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧ IsSMulRegular A x := by
          intro A _ _ _ hm ⟨n, hn⟩
          have hnotass : maximalIdeal A ∉ associatedPrimes A A := by
            intro hass
            obtain ⟨_, a, ha⟩ := isAssociatedPrime_iff.mp hass
            have ha0 : a ≠ 0 := by
              intro h
              have := (maximalIdeal.isMaximal A).ne_top
              exact this (by simpa [h, Submodule.colon_singleton_zero] using ha)
            have hs : ∀ r ∈ maximalIdeal A, r * a = 0 := by
              intro r hr
              rw [ha, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
              exact hr
            have hseq := ModuleCat.shortComplex_shortExact
              (ModuleCat.shortComplexOfCompEqZero (maximalIdeal A).subtype (maximalIdeal A).mkQ
                (LinearMap.exact_subtype_mkQ _).linearMap_comp_eq_zero)
              (LinearMap.exact_subtype_mkQ _) (maximalIdeal A).subtype_injective
              (maximalIdeal A).mkQ_surjective
            have hkpd : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) (n + 1) :=
              hseq.hasProjectiveDimensionLT_X₃ (n + 1) hn inferInstance
            have := freeOfSocle A a ha0 hs (n + 1) (ModuleCat.of A (A ⧸ maximalIdeal A)) hkpd
            exact hm (by simpa [Ideal.annihilator_quotient] using
              (Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul A (A ⧸ maximalIdeal A))))
          by_contra! H
          have hsub : (maximalIdeal A : Set A) ⊆
              ⋃ i ∈ insert (maximalIdeal A ^ 2) (associatedPrimes A A), (i : Set A) := by
            intro x hx
            by_cases hx2 : x ∈ maximalIdeal A ^ 2
            · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
            · have hxreg := H x hx hx2
              have hxass : x ∈ ⋃ i ∈ associatedPrimes A A, (i : Set A) := by
                rwa [biUnion_associatedPrimes_eq_compl_regular A A]
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxass
              obtain ⟨hi, hxi⟩ := Set.mem_iUnion.mp hi
              exact Set.mem_biUnion (Set.mem_insert_of_mem _ hi) hxi
          obtain ⟨i, hi, hmi⟩ := (subset_union_prime_finite
            ((associatedPrimes.finite A A).insert _) (f := id)
            (maximalIdeal A ^ 2) (maximalIdeal A ^ 2)
            fun (i : Ideal A) hi hi₁ _ ↦
              IsAssociatedPrime.isPrime ((Set.mem_insert_iff.mp hi).resolve_left hi₁)).mp hsub
          rcases Set.mem_insert_iff.mp hi with rfl | hi
          · exact ((maximalIdeal_sq_lt_maximalIdeal A).mpr (isField_iff_maximalIdeal_eq.not.mpr hm)).not_ge hmi
          · have heq : i = maximalIdeal A :=
              le_antisymm (le_maximalIdeal (IsAssociatedPrime.isPrime hi).ne_top) hmi
            exact hnotass (heq ▸ hi)
        have regularOfPD : ∀ (A : Type u_1) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
            (∃ n, HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) n) → IsRegularLocalRing A := by
          intro A _ _ _ h
          generalize hrank : (maximalIdeal A).spanFinrank = d
          induction d using Nat.strong_induction_on generalizing A with
          | ind d ih =>
            by_cases hm : maximalIdeal A = ⊥
            · apply (isRegularLocalRing_iff A).mpr
              rw [hm, Submodule.spanFinrank_bot]
              exact (ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hm)).symm
            obtain ⟨x, hxm, hx2, hxreg⟩ := parameter A hm h
            let A' := A ⧸ Ideal.span {x}
            let _ : IsNoetherianRing A' :=
              isNoetherianRing_of_surjective A A' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
            have : Nontrivial A' := Ideal.Quotient.nontrivial_iff.mpr
              (by simpa [← Submodule.ideal_span_singleton_smul] using hxm)
            have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
              IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
            have : IsLocalRing A' := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
            let V := Submodule.span (ResidueField A) {(maximalIdeal A).toCotangent ⟨x, hxm⟩}
            obtain ⟨W, hWV⟩ := V.exists_isCompl
            let g : maximalIdeal A →ₛₗ[residue A] (maximalIdeal A).Cotangent := {
              __ := (maximalIdeal A).toCotangent
              map_smul' r m := map_smul (maximalIdeal A).toCotangent r m }
            have hgs : Function.Surjective g := (maximalIdeal A).toCotangent_surjective
            have hsup : W.comap g ⊔ Submodule.span A {⟨x, hxm⟩} = ⊤ := by
              have : RingHomSurjective (residue A) := ⟨residue_surjective⟩
              rw [sup_comm, ← sup_eq_left.mpr (LinearMap.ker_le_comap g), ← sup_assoc,
                ← Submodule.comap_map_eq, Submodule.map_sup, Submodule.map_span,
                Submodule.map_comap_eq_of_surjective hgs, Set.image_singleton,
                ← Submodule.comap_top g, ← codisjoint_iff.mp hWV.2]
              rfl
            have hinf : W.comap g ⊓ Submodule.span A {⟨x, hxm⟩} ≤
                x • (⊤ : Submodule A (maximalIdeal A)) := by
              intro y hy
              obtain ⟨hyW, hyx⟩ := hy
              change g y ∈ W at hyW
              obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hyx
              rw [← hr, LinearMap.map_smulₛₗ] at hyW
              have hz := Submodule.mem_inf.mpr
                ⟨Submodule.mem_span_singleton.mpr ⟨residue A r, rfl⟩, hyW⟩
              erw [disjoint_iff.mp hWV.1, Submodule.mem_bot] at hz
              have hgx0 : g ⟨x, hxm⟩ ≠ 0 := by
                change (maximalIdeal A).toCotangent ⟨x, hxm⟩ ≠ 0
                simpa [Ideal.toCotangent_eq_zero] using hx2
              have hrm : r ∈ maximalIdeal A := by
                apply (residue_eq_zero_iff _).mp
                by_contra hr0
                have hzero := congrArg (fun z => (residue A r)⁻¹ • z) hz
                rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, smul_zero] at hzero
                exact hgx0 hzero
              have hy : y = x • ⟨r, hrm⟩ := by
                simpa [← Subtype.val_inj, mul_comm x r] using hr.symm
              simpa [hy] using Submodule.smul_mem_pointwise_smul (⟨r, hrm⟩ : maximalIdeal A) x ⊤ trivial
            let f : maximalIdeal A →ₗ[A] maximalIdeal A' := {
              toFun m := ⟨Ideal.Quotient.mk (Ideal.span {x}) m,
                map_nonunit (Ideal.Quotient.mk (Ideal.span {x})) m.1 m.2⟩
              map_add' a b := by simp
              map_smul' r a := by simp [Algebra.smul_def, A'] }
            have hfs : Function.Surjective f := by
              intro y
              obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective y.1
              have hzm : z ∈ maximalIdeal A := by
                simp [← maximalIdeal_comap (Ideal.Quotient.mk (Ideal.span {x})), hz]
              exact ⟨⟨z, hzm⟩, Subtype.val_inj.mp hz⟩
            have hker : f.ker = Submodule.span A {⟨x, hxm⟩} := by
              ext y
              simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mk_eq_zero, f]
              rw [Ideal.Quotient.eq_zero_iff_mem, ← Submodule.comap_map_eq_of_injective
                (maximalIdeal A).subtype_injective (Submodule.span A {⟨x, hxm⟩})]
              simp
            let U := W.comap g ⊔ Submodule.span A {⟨x, hxm⟩}
            let fU := f.comp U.subtype
            have hfUs : Function.Surjective fU := by
              apply hfs.comp
              intro y
              exact ⟨⟨y, by simp [U, hsup]⟩, rfl⟩
            let e₁ : maximalIdeal A' ≃ₗ[A]
                U ⧸ (Submodule.span A {⟨x, hxm⟩}).comap U.subtype :=
              ((Submodule.quotEquivOfEq _ _ (by simp [fU, LinearMap.ker_comp, hker])).trans
                (LinearMap.quotKerEquivOfSurjective _ hfUs)).symm
            let e₂ := LinearMap.quotientInfEquivSupQuotient (W.comap g) (Submodule.span A {⟨x, hxm⟩})
            let i₃ : (W.comap g ⧸ (W.comap g).comap (W.comap g).subtype ⊓
                (Submodule.span A {⟨x, hxm⟩}).comap (W.comap g).subtype) →ₗ[A]
                QuotSMulTop x (maximalIdeal A) :=
              Submodule.mapQ _ _ (W.comap g).subtype (by
                rw [← Submodule.comap_inf]
                exact Submodule.comap_mono hinf)
            let i' : maximalIdeal A' →ₗ[A] QuotSMulTop x (maximalIdeal A) :=
              i₃.comp (e₁.trans e₂.symm).toLinearMap
            let r' : QuotSMulTop x (maximalIdeal A) →ₗ[A] maximalIdeal A' :=
              Submodule.liftQ _ f (by
                intro y hy
                obtain ⟨z, _, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
                simp [← hz, f, Algebra.smul_def, A'])
            have hri : r'.comp i' = LinearMap.id := by
              ext y
              simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                LinearEquiv.trans_apply, LinearMap.id_coe, id_eq, SetLike.coe_eq_coe, i']
              obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e₂.symm (e₁ y))
              have hy : e₁.symm (e₂ (e₂.symm (e₁ y))) = y := by simp
              apply Eq.trans _ hy
              simp only [← hz, Submodule.mapQ_apply, Submodule.coe_subtype, i₃, Submodule.liftQ_apply, r', e₂,
                LinearMap.quotientInfEquivSupQuotient_apply_mk]
              simp [e₁, fU]
            let r := r'.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
            let i := i'.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
            have hretract : Retract (ModuleCat.of A' (maximalIdeal A'))
                (ModuleCat.of A' (QuotSMulTop x (maximalIdeal A))) := {
              i := ModuleCat.ofHom i
              r := ModuleCat.ofHom r
              retract := by
                apply ModuleCat.hom_ext
                apply LinearMap.ext
                intro y
                change r' (i' y) = y
                exact LinearMap.congr_fun hri y }
            have hpd' : ∃ n, HasProjectiveDimensionLE (ModuleCat.of A' (maximalIdeal A')) n := by
              obtain ⟨n, hn⟩ := h
              have := (pdQuot A (ModuleCat.of A (maximalIdeal A)) x hxreg (hxreg.submodule _ _) hxm n).mp hn
              exact ⟨n, hretract.hasProjectiveDimensionLT (n + 1)⟩
            have hdlt : (maximalIdeal A').spanFinrank < d := by
              have hgen := gen A hxm hx2
              rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, hrank] at hgen
              have hgen' : (maximalIdeal A').spanFinrank + 1 ≤ d := by
                simpa [A'] using hgen
              omega
            have : IsRegularLocalRing A' := ih _ hdlt A' hpd' rfl
            apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
            have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hxm
            obtain ⟨s, hcard, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
              (maximalIdeal A').fg_of_isNoetherianRing
            let q := Ideal.Quotient.mk (Ideal.span {x})
            choose lift hliftq using fun y : A' ↦ Ideal.Quotient.mk_surjective y
            have hmap : (Ideal.span (s.image lift : Set A)).map q = maximalIdeal A' := by
              rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
              exact (congrArg Ideal.span ((Set.image_congr fun y _ ↦ hliftq y).trans (Set.image_id _))).trans hs
            have heq : maximalIdeal A = Ideal.span ((insert x (s.image lift) : Finset A) : Set A) := by
              rw [Finset.coe_insert, Ideal.span_insert, ← Ideal.mk_ker (I := Ideal.span {x}),
                sup_comm, ← Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
                hmap, maximalIdeal_comap q]
            have hgen : (maximalIdeal A).spanFinrank ≤ (maximalIdeal A').spanFinrank + 1 := by
              rw [heq]
              refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
              rw [Set.ncard_coe_finset]
              exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_image_le).trans_eq hcard) 1)
            rw [← hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A')]
            exact_mod_cast hgen
        refine ⟨finitePD R, ?_⟩
        intro p hp
        have : IsNoetherianRing (Localization.AtPrime p) :=
          IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) hRnoeth
        have : Module.Finite R p := Module.Finite.of_fg p.fg_of_isNoetherianRing
        apply regularOfPD
        obtain ⟨n, hn⟩ := finitePD R (ModuleCat.of R p)
        have hl := ModuleCat.localizedModule_hasProjectiveDimensionLE n p.primeCompl (ModuleCat.of R p)
        let e : (ModuleCat.of R p).localizedModule p.primeCompl ≃ₗ[Localization.AtPrime p]
            maximalIdeal (Localization.AtPrime p) := by
          have e₀ := LinearEquiv.extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p)
            (IsLocalizedModule.linearEquiv p.primeCompl
              (LocalizedModule.mkLinearMap p.primeCompl p)
              (Algebra.idealMap (Localization.AtPrime p) p))
          exact (Shrink.linearEquiv (Localization.AtPrime p) (LocalizedModule p.primeCompl p)).trans
            (e₀.trans (LinearEquiv.ofEq _ _ (Localization.AtPrime.map_eq_maximalIdeal (I := p))))
        refine ⟨n, ?_⟩
        exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
          (M := (ModuleCat.of R p).localizedModule p.primeCompl)
          (N := ModuleCat.of (Localization.AtPrime p)
            (maximalIdeal (Localization.AtPrime p))) e n
      have hfd : ∀ (A : Type u_1) [CommRing A] [IsRegularLocalRing A]
          (N : ModuleCat.{u_1} A) [Module.Finite A N], ∃ n : ℕ, HasProjectiveDimensionLE N n :=
        fun A _ _ N _ ↦ (hfdloc A).1 N
      have hregloc : ∀ (A : Type u_1) [CommRing A] [IsRegularLocalRing A]
          (p : Ideal A) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p) :=
        fun A _ _ p _ ↦ (hfdloc A).2 p
      have hstable : ∀ (A : Type u_1) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
          (S : Submonoid A) (N : ModuleCat.{u_1} A) [Module.Finite A N] (n : ℕ),
          HasProjectiveDimensionLE N n →
          Module.Projective (Localization S) (N.localizedModule S) →
          IsStablyFree (Localization S) (N.localizedModule S) := by
        intro R _ _ _ S M _ n hpd hproj
        have : HasProjectiveDimensionLE M n := hpd
        have : Module.Projective (Localization S) (M.localizedModule S) := hproj
        classical
        have loc_free (N : ModuleCat.{u_1} R) [Module.Free R N] :
            Module.Free (Localization S) (N.localizedModule S) :=
          Module.free_of_isLocalizedModule S (N.localizedModuleMkLinearMap S)
        have loc_finite (N : ModuleCat.{u_1} R) [Module.Finite R N] :
            Module.Finite (Localization S) (N.localizedModule S) :=
          Module.Finite.equiv
            (IsLocalizedModule.isBaseChange S (Localization S)
              (N.localizedModuleMkLinearMap S)).equiv
        have aux : ∀ (k : ℕ) (N : ModuleCat.{u_1} R),
            Module.Finite R N → HasProjectiveDimensionLE N k →
            Module.Projective (Localization S) (N.localizedModule S) →
            Module.IsStablyFree (Localization S) (N.localizedModule S) := by
          intro k
          induction k with
          | zero =>
            intro N hfin hpd _hproj
            have : Module.Finite R N := hfin
            have : Projective N := projective_iff_hasProjectiveDimensionLT_one.mpr hpd
            have : Module.Projective R N := (IsProjective.iff_projective N).mpr ‹Projective N›
            have : Module.Free R N := Module.free_of_flat_of_isLocalRing
            have := loc_free N
            infer_instance
          | succ k ih =>
            intro N hfin hpd hproj
            have : Module.Finite R N := hfin
            obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R N
            let T : ShortComplex (ModuleCat.{u_1} R) := f.shortComplexKer
            have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
            have hKpd : HasProjectiveDimensionLE T.X₁ k :=
              (hT.hasProjectiveDimensionLT_X₃_iff k inferInstance).mp hpd
            let TL := T.map (ModuleCat.localizedModuleFunctor S)
            have hTL : TL.ShortExact := hT.map_of_exact (ModuleCat.localizedModuleFunctor S)
            have : Module.Free R T.X₂ := inferInstance
            have : Module.Finite R T.X₂ := inferInstance
            have : Module.Free (Localization S) TL.X₂ := loc_free T.X₂
            have : Module.Finite (Localization S) TL.X₂ := loc_finite T.X₂
            have : Projective TL.X₃ := (IsProjective.iff_projective TL.X₃).mp hproj
            let e : TL.X₂ ≃ₗ[Localization S] TL.X₁ × TL.X₃ :=
              (hTL.splittingOfProjective.isoBinaryBiproduct ≪≫
                ModuleCat.biprodIsoProd _ _).toLinearEquiv
            have : Module.Free (Localization S) (TL.X₁ × TL.X₃) :=
              Module.Free.of_equiv e
            have hKproj : Module.Projective (Localization S) TL.X₁ :=
              Module.Projective.of_split (LinearMap.inl (Localization S) TL.X₁ TL.X₃)
                (LinearMap.fst (Localization S) TL.X₁ TL.X₃) (by ext x; rfl)
            have : Module.Finite R T.X₁ := inferInstance
            have : Module.Finite (Localization S) TL.X₁ := loc_finite T.X₁
            have : Module.IsStablyFree (Localization S) TL.X₁ :=
              ih T.X₁ inferInstance hKpd hKproj
            obtain ⟨Q, _, _, _, _, hQ⟩ := Module.IsStablyFree.exist_free_prod
              (Localization S) TL.X₁
            have := hQ
            have : Module.Free (Localization S) (TL.X₃ × (TL.X₁ × Q)) :=
              Module.Free.of_equiv
                (((e.trans (LinearEquiv.prodComm (Localization S) TL.X₁ TL.X₃)).prodCongr
                  (LinearEquiv.refl (Localization S) Q)).trans
                    (LinearEquiv.prodAssoc (Localization S) TL.X₃ TL.X₁ Q))
            exact Module.IsStablyFree.of_free_prod (Localization S) TL.X₃ (TL.X₁ × Q)
        exact aux n M inferInstance inferInstance inferInstance
      classical
      have haway : ∀ (A : Type u_1) [CommRing A] [IsRegularLocalRing A]
          (x : A) (_ : x ∈ IsLocalRing.maximalIdeal A) (_ : Prime x)
          (_ : ∀ (P : Ideal A) [P.IsPrime], P < IsLocalRing.maximalIdeal A →
            UniqueFactorizationMonoid (Localization.AtPrime P)),
          UniqueFactorizationMonoid (Localization.Away x) := by
        intro A _ _ x hxmem hxp hP
        let hdomain : IsDomain A := regularDomain A
        let S := Localization.Away x
        let M : Submonoid A := Submonoid.powers x
        have : IsDomain S := IsLocalization.Away.isDomain S hxp.ne_zero
        rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
        intro Q hQ hQheight
        have hlocal : ∀ (P : Ideal S) [P.IsMaximal],
            Module.Invertible (Localization.AtPrime P) (LocalizedModule.AtPrime P Q) := by
          intro P _
          let Q' : Ideal (Localization.AtPrime P) := Ideal.map (algebraMap S _) Q
          let eIdeal : LocalizedModule P.primeCompl Q ≃ₗ[Localization.AtPrime P] Q' :=
            LinearEquiv.extendScalarsOfIsLocalization P.primeCompl (Localization.AtPrime P) <|
              IsLocalizedModule.linearEquiv P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl Q)
                (Algebra.idealMap (Localization.AtPrime P) Q)
          by_cases hQP : Q ≤ P
          · let p : Ideal A := Ideal.comap (algebraMap A S) P
            have hx_not_mem_p : x ∉ p := Set.disjoint_left.mp
              ((IsLocalization.isPrime_iff_isPrime_disjoint M S P).1 inferInstance).2
                (Submonoid.mem_powers x)
            have hp_lt_max : p < IsLocalRing.maximalIdeal A :=
              lt_of_le_of_ne (IsLocalRing.le_maximalIdeal_of_isPrime p)
                (fun h ↦ hx_not_mem_p (h ▸ hxmem))
            have : UniqueFactorizationMonoid (Localization.AtPrime P) :=
              IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P
                |>.toMulEquiv.uniqueFactorizationMonoid (hP p hp_lt_max)
            have : Q'.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime P hQP
            have hd : Disjoint (P.primeCompl : Set S) Q := by
              simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hQP]
            have hQh : Q'.height = 1 := by
              simp [Q', IsLocalization.under_map_of_isPrime_disjoint P.primeCompl
                (Localization.AtPrime P) inferInstance hd, hQheight,
                ← IsLocalization.height_under P.primeCompl Q']
            have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQh
            exact Module.Invertible.congr <| Ideal.isoBaseOfIsPrincipal
              (Ideal.height_eq_zero_iff_eq_bot.not.mp (by simp [hQh])) ≪≫ₗ eIdeal.symm
          · exact Module.Invertible.congr <| LinearEquiv.symm <| eIdeal.trans <|
              LinearEquiv.ofTop Q' <|
                IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime P) hQP
        have hinv : Module.Invertible S Q := by
          have : Module.FinitePresentation S Q := Module.finitePresentation_of_finite S Q
          let f (P : Ideal S) [P.IsMaximal] := LocalizedModule.mkLinearMap P.primeCompl Q
          let φ (P : Ideal S) [P.IsMaximal] := TensorProduct.map
            (IsLocalizedModule.mapExtendScalars P.primeCompl (f P)
              (Algebra.linearMap S (Localization.AtPrime P)) (Localization.AtPrime P)) (f P)
          refine ⟨?_⟩
          refine bijective_of_isLocalized_maximal _ φ
            (fun P _ ↦ Localization.AtPrime P)
            (fun P _ ↦ Algebra.linearMap S (Localization.AtPrime P))
            (contractLeft S Q) (fun P _ ↦ ?_)
          let ψ : Module.Dual (Localization.AtPrime P) (LocalizedModule.AtPrime P Q)
              ⊗[Localization.AtPrime P] LocalizedModule.AtPrime P Q ≃ₗ[S]
              Module.Dual (Localization.AtPrime P) (LocalizedModule.AtPrime P Q)
              ⊗[S] LocalizedModule.AtPrime P Q :=
            (IsLocalization.moduleTensorEquiv P.primeCompl (Localization.AtPrime P)
              (Module.Dual (Localization.AtPrime P) (LocalizedModule.AtPrime P Q))
              (LocalizedModule.AtPrime P Q)).restrictScalars S
          have hψ : (IsLocalizedModule.map P.primeCompl (φ P)
                (Algebra.linearMap S (Localization.AtPrime P))) (contractLeft S Q) =
              (contractLeft (Localization.AtPrime P) (LocalizedModule.AtPrime P Q)).restrictScalars S
                ∘ₗ ψ.symm.toLinearMap := by
            apply IsLocalizedModule.linearMap_ext P.primeCompl (φ P)
              (Algebra.linearMap S (Localization.AtPrime P))
            ext α y
            simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
              TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply,
              IsLocalizedModule.map_apply]
            exact (IsLocalizedModule.map_apply P.primeCompl (f P)
              (Algebra.linearMap S (Localization.AtPrime P)) α y).symm
          simp [hψ, (hlocal P).bijective.comp ψ.symm.bijective]
        let q : Ideal A := Q.under A
        have hmap : Ideal.map (algebraMap A S) q = Q := IsLocalization.map_under M S Q
        let eqLoc : (ModuleCat.of A q).localizedModule M ≃ₗ[S] Q := by
          have e := LinearEquiv.extendScalarsOfIsLocalization M S <|
            IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M q)
              (Algebra.idealMap S q)
          exact (Shrink.linearEquiv S (LocalizedModule M q)).trans
            (e.trans (LinearEquiv.ofEq _ _ hmap))
        have : Module.Projective S ((ModuleCat.of A q).localizedModule M) :=
          Module.Projective.of_equiv eqLoc.symm
        obtain ⟨n, hn⟩ := hfd A (ModuleCat.of A q)
        have : Module.IsStablyFree S ((ModuleCat.of A q).localizedModule M) :=
          hstable A M (ModuleCat.of A q) n hn inferInstance
        have : Module.IsStablyFree S Q := Module.IsStablyFree.equiv eqLoc
        have : Module.Free S Q := Module.free_of_isStablyFree_of_invertible S Q
        exact Q.rank_le_one_iff_isPrincipal.mp (by simpa using Q.rank_le)
      refine ⟨regularDomain R, ?_⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R = n :=
        ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm⟩
      induction n using Nat.strong_induction_on generalizing R with
      | ind n ih =>
        by_cases h : IsField R
        · let := h.toField
          infer_instance
        · obtain ⟨x, hxm, hxnm⟩ :=
            Set.exists_of_ssubset ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal R).mpr h)
          have hx_ne_zero : x ≠ 0 := fun hx0 ↦ hxnm (by simp [hx0])
          have hxp : Prime x := by
            let hdomain : IsDomain R := regularDomain R
            let hregular : IsRegularLocalRing (R ⧸ Ideal.span {x}) := quotientRegular R hxm hxnm
            have hQ : IsDomain (R ⧸ Ideal.span {x}) := regularDomain _
            have hprime : (Ideal.span {x}).IsPrime :=
              (Ideal.Quotient.isDomain_iff_prime _).mp hQ
            exact (Ideal.span_singleton_prime hx_ne_zero).mp hprime
          have : UniqueFactorizationMonoid (Localization.Away x) := by
            refine haway R x hxm hxp ?_
            intro P _ hPl
            have : IsRegularLocalRing (Localization.AtPrime P) := hregloc R P
            obtain ⟨k, hk⟩ : ∃ k : ℕ, ringKrullDim (Localization.AtPrime P) = k :=
              ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal
                (R := Localization.AtPrime P)).symm⟩
            refine ih k ?_ _ hk
            rw [← Nat.cast_lt (α := WithBot ℕ∞), ← hk, ← hn]
            rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
              ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
            exact WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime hPl)
          let hdomain : IsDomain R := regularDomain R
          rwa [UniqueFactorizationMonoid.iff_localizationAway_of_prime hxp]
  have hUFD : IsDomain R ∧ UniqueFactorizationMonoid R := regularLocalUFD R
  let hdomain : IsDomain R := hUFD.1
  let hufd : UniqueFactorizationMonoid R := hUFD.2
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp


end HodgeAtoms
