module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.branch_order
import HodgeAtoms.Nodes.«def».chow.ord_norm
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import TauCeti.RingTheory.Length.Algebra

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory

universe u

/-- Step 1: if `A ⊆ B` has finite-length cokernel and `a` is regular on both, then
`B/aB` and `A/aA` have the same `A`-length. -/
theorem length_quot_eq_of_finiteLength_cokernel (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] (hinj : Function.Injective (algebraMap A B)) (a : A)
    (haB : algebraMap A B a ∈ nonZeroDivisors B)
    (hcok : Module.length A (B ⧸ LinearMap.range (Algebra.linearMap A B)) ≠ ⊤) :
    Module.length A (B ⧸ Ideal.span {algebraMap A B a}) =
      Module.length A (A ⧸ Ideal.span {a}) := by
  let L : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let μ : B →ₗ[A] B := LinearMap.lsmul A B a
  have hμ : Function.Injective μ := by
    intro x y hxy
    have h : algebraMap A B a * x = algebraMap A B a * y := by
      simpa [μ, Algebra.smul_def] using hxy
    exact (mul_cancel_left_mem_nonZeroDivisors haB).mp h
  let P : Submodule A B := L.map μ
  let R : Submodule A B := LinearMap.range μ
  have hPL : P ≤ L := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨a * c, by simp [μ, Algebra.smul_def]⟩
  have hPR : P ≤ R := LinearMap.map_le_range
  have h1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hPL
  have h2 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hPR
  let e₁ : (A ⧸ Ideal.span {a}) ≃ₗ[A] (L ⧸ Submodule.comap L.subtype P) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective (Algebra.linearMap A B) hinj) (by
      ext ⟨_, c, rfl⟩
      constructor
      · rintro ⟨d, hd, hde⟩
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hd
        have hc : algebraMap A B (t * a) = algebraMap A B c := congrArg Subtype.val hde
        refine ⟨algebraMap A B t, ⟨t, rfl⟩, ?_⟩
        simpa [μ, Algebra.smul_def, mul_comm] using hc
      · rintro ⟨_, ⟨t, rfl⟩, ht⟩
        have hc : a * t = c := hinj (by simpa [μ, Algebra.smul_def] using ht)
        exact ⟨c, Ideal.mem_span_singleton'.mpr ⟨t, by rw [← hc, mul_comm]⟩, rfl⟩)
  let e₂ : (B ⧸ L) ≃ₗ[A] (R ⧸ Submodule.comap R.subtype P) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective μ hμ) (by
      ext ⟨_, y, rfl⟩
      constructor
      · rintro ⟨z, hz, hze⟩
        exact ⟨z, hz, congrArg Subtype.val hze⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, Subtype.ext hzy⟩)
  have hR : R = (Ideal.span {algebraMap A B a}).restrictScalars A := by
    ext x
    simp [R, μ, Ideal.mem_span_singleton', Algebra.smul_def, mul_comm]
  let e₃ : (B ⧸ R) ≃ₗ[A] (B ⧸ Ideal.span {algebraMap A B a}) :=
    (Submodule.quotEquivOfEq _ _ hR).trans
      (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {algebraMap A B a}))
  have h3 := e₁.length_eq
  have h4 := e₂.length_eq
  have h5 := e₃.length_eq
  rw [← h5, h3]
  have h6 : Module.length A (B ⧸ L) + Module.length A (B ⧸ R) =
      Module.length A (B ⧸ L) + Module.length A (↥L ⧸ Submodule.comap L.subtype P) := by
    rw [h4, ← h2, h1, add_comm]
    rw [h4]
  exact WithTop.add_left_cancel hcok h6

/-- Step 2: the normalization of a Noetherian ring of dimension at most one,
when finite, has finite-length cokernel. -/
theorem length_normalization_cokernel_ne_top (A : Type*) [CommRing A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Module.Finite A (integralClosure A (Localization (nonZeroDivisors A)))] :
    Module.length A (integralClosure A (Localization (nonZeroDivisors A)) ⧸
      LinearMap.range (Algebra.linearMap A
        (integralClosure A (Localization (nonZeroDivisors A))))) ≠ ⊤ := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule A (integralClosure A (Localization (nonZeroDivisors A)))).FG)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (S.image (fun x : integralClosure A (Localization (nonZeroDivisors A)) =>
      (x : Localization (nonZeroDivisors A))))
  have hall : ∀ x : integralClosure A (Localization (nonZeroDivisors A)),
      ∃ c : A, algebraMap A (integralClosure A (Localization (nonZeroDivisors A))) c =
        (d : A) • x := by
    intro x
    have hx : x ∈ Submodule.span A (S : Set _) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ := hd (y : Localization (nonZeroDivisors A))
        (Finset.mem_image_of_mem _ hy)
      exact ⟨c, Subtype.ext (by simpa using hc)⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc⟩ := hy
      obtain ⟨e, he⟩ := hz
      exact ⟨c + e, by simp [hc, he, smul_add]⟩
    | smul t y _ hy =>
      obtain ⟨c, hc⟩ := hy
      exact ⟨t * c, by rw [map_mul, hc, ← Algebra.smul_def, smul_comm]⟩
  refine Module.length_ne_top_iff.mpr
    (TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := (d : A)) ?_ d.2)
  rw [Module.mem_annihilator]
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨c, hc⟩ := hall y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨c, hc⟩

/-- A simple module over a commutative `A`-algebra `B` has `A`-length equal to the finite-support
sum of the `A`-lengths of its localizations at the maximal ideals of `B`: only the localization at
its annihilator survives. -/
theorem length_simple_eq_finsum_localizedModule (A B Q : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup Q] [Module B Q] [IsSimpleModule B Q]
    [Module A Q] [IsScalarTower A B Q] :
    Module.length A Q = ∑ᶠ v : MaximalSpectrum B,
      Module.length A (LocalizedModule v.asIdeal.primeCompl Q) := by
  classical
  have hn : (Module.annihilator B Q).IsMaximal :=
    TauCeti.isMaximal_annihilator_of_isSimpleModule (A := B)
  let v₀ : MaximalSpectrum B := ⟨Module.annihilator B Q, hn⟩
  have hoff : ∀ v : MaximalSpectrum B, v ≠ v₀ →
      Module.length A (LocalizedModule v.asIdeal.primeCompl Q) = 0 := by
    intro v hv
    have hnv : ¬ Module.annihilator B Q ≤ v.asIdeal := fun hle =>
      hv (MaximalSpectrum.ext (hn.eq_of_le v.isMaximal.ne_top hle).symm)
    obtain ⟨s, hs, hsv⟩ := IsConcreteLE.not_le_iff_exists.mp hnv
    have : Subsingleton (LocalizedModule v.asIdeal.primeCompl Q) := by
      refine subsingleton_of_forall_eq 0 fun z => ?_
      induction z using LocalizedModule.induction_on with
      | h q t =>
        rw [← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
        exact ⟨⟨s, hsv⟩, by
          simp [Submonoid.smul_def, smul_comm s, Module.mem_annihilator.mp hs]⟩
    exact Module.length_eq_zero_iff.mpr this
  have hunit : ∀ t : v₀.asIdeal.primeCompl, Function.Bijective (fun q : Q => (t : B) • q) := by
    intro t
    rcases LinearMap.bijective_or_eq_zero (LinearMap.lsmul B Q (t : B)) with h | h
    · exact h
    · exact absurd (Module.mem_annihilator.mpr fun q => by simpa using LinearMap.congr_fun h q) t.2
  have hon : Module.length A (LocalizedModule v₀.asIdeal.primeCompl Q) = Module.length A Q := by
    let mk := LocalizedModule.mkLinearMap v₀.asIdeal.primeCompl Q
    have hbij : Function.Bijective mk := by
      constructor
      · refine (injective_iff_map_eq_zero mk).mpr fun q hq => ?_
        obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff v₀.asIdeal.primeCompl mk).mp hq
        exact (hunit c).1 (by simpa [Submonoid.smul_def] using hc)
      · intro z
        induction z using LocalizedModule.induction_on with
        | h q t =>
          obtain ⟨q', rfl⟩ := (hunit t).2 q
          refine ⟨q', ?_⟩
          change LocalizedModule.mk q' 1 = _
          rw [LocalizedModule.mk_eq]
          exact ⟨1, by simp [Submonoid.smul_def]⟩
    exact (LinearEquiv.ofBijective (mk.restrictScalars A) hbij).length_eq.symm
  rw [finsum_eq_single _ v₀ hoff, hon]

/-- Step 3: a finite-length module over a ring with finitely many maximal ideals has
length the sum of the lengths of its localizations. -/
theorem length_eq_sum_localizedModule (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Finite (MaximalSpectrum B)] [AddCommGroup M] [Module B M] (hM : IsFiniteLength B M)
    [Module A M] [IsScalarTower A B M] :
    Module.length A M = ∑ᶠ v : MaximalSpectrum B,
      Module.length A (LocalizedModule v.asIdeal.primeCompl M) := by
  have key : ∀ (M : Type _) [AddCommGroup M] [Module B M] (_ : IsFiniteLength B M)
      [Module A M] [IsScalarTower A B M],
      Module.length A M = ∑ᶠ v : MaximalSpectrum B,
        Module.length A (LocalizedModule v.asIdeal.primeCompl M) := by
    intro M _ _ h
    induction h with
    | @of_subsingleton M _ _ _ =>
      intro _ _
      simp
    | @of_simple_quotient M _ _ N hsimp _ ih =>
      intro _ _
      have hadd : Module.length A M = Module.length A N + Module.length A (M ⧸ N) :=
        Module.length_eq_add_of_exact (N.subtype.restrictScalars A) (N.mkQ.restrictScalars A)
          N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      have hv : ∀ v : MaximalSpectrum B,
          Module.length A (LocalizedModule v.asIdeal.primeCompl M) =
            Module.length A (LocalizedModule v.asIdeal.primeCompl N) +
              Module.length A (LocalizedModule v.asIdeal.primeCompl (M ⧸ N)) := by
        intro v
        let f₀ := LocalizedModule.mkLinearMap v.asIdeal.primeCompl N
        let f₁ := LocalizedModule.mkLinearMap v.asIdeal.primeCompl M
        let f₂ := LocalizedModule.mkLinearMap v.asIdeal.primeCompl (M ⧸ N)
        exact Module.length_eq_add_of_exact
          ((IsLocalizedModule.map v.asIdeal.primeCompl f₀ f₁ N.subtype).restrictScalars A)
          ((IsLocalizedModule.map v.asIdeal.primeCompl f₁ f₂ N.mkQ).restrictScalars A)
          (IsLocalizedModule.map_injective _ f₀ f₁ _ N.subtype_injective)
          (IsLocalizedModule.map_surjective _ f₁ f₂ _ N.mkQ_surjective)
          (LocalizedModule.map_exact _ _ _ (LinearMap.exact_subtype_mkQ N))
      rw [hadd, ih, length_simple_eq_finsum_localizedModule A B (M ⧸ N),
        ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _), finsum_congr hv]
  exact key M hM

/-- The `A`-length of the localization at a prime `v` of `B/(b)` is the order of `b` in the
local ring `O = B_v` times the residue degree of `O` over `A`. -/
theorem length_localizedModule_quot_eq_ord_mul (A B O : Type*) [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [CommRing O] [IsLocalRing O] [Algebra B O] [Algebra A O]
    [IsScalarTower A B O] [IsLocalHom (algebraMap A O)] (v : Ideal B) [v.IsPrime]
    [IsLocalization.AtPrime O v] (b : B) :
    Module.length A (LocalizedModule v.primeCompl (B ⧸ Ideal.span {b})) =
      Ring.ord O (algebraMap B O b) *
        Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O) := by
  have hsub : Submodule.localized' O v.primeCompl (Algebra.linearMap B O) (Ideal.span {b}) =
      Ideal.span {algebraMap B O b} := by
    rw [Submodule.localized'_span]
    simp [Algebra.linearMap_apply, Ideal.span]
  let e : LocalizedModule v.primeCompl (B ⧸ Ideal.span {b}) ≃ₗ[B]
      (O ⧸ Submodule.localized' O v.primeCompl (Algebra.linearMap B O) (Ideal.span {b})) :=
    IsLocalizedModule.iso v.primeCompl
      (Submodule.toLocalizedQuotient' O v.primeCompl (Algebra.linearMap B O) (Ideal.span {b}))
  let e₂ := Submodule.quotEquivOfEq _ _ hsub
  rw [(e.restrictScalars A).length_eq, (e₂.restrictScalars A).length_eq,
    IsLocalRing.length_restrictScalars A O, Ring.ord]

/-- If `A → O` factors as a ring isomorphism `A ≃ P` followed by a local map `P → O`, the degree
of the residue field of `O` over that of `A` is the degree over that of `P`. -/
theorem length_residueField_toNat_eq_finrank {A P O : Type*} [CommRing A] [IsLocalRing A]
    [CommRing P] [IsLocalRing P] [CommRing O] [IsLocalRing O] [Algebra A O]
    [IsLocalHom (algebraMap A O)] (e : A ≃+* P) (t : P →+* O) [IsLocalHom t]
    (h : ∀ x, t (e x) = algebraMap A O x) :
    (Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O)).toNat =
      letI := (IsLocalRing.ResidueField.map t).toAlgebra
      Module.finrank (IsLocalRing.ResidueField P) (IsLocalRing.ResidueField O) := by
  let := (IsLocalRing.ResidueField.map t).toAlgebra
  let σ : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField P :=
    IsLocalRing.ResidueField.mapEquiv e
  let f : IsLocalRing.ResidueField O →ₛₗ[(σ : IsLocalRing.ResidueField A →+*
      IsLocalRing.ResidueField P)] IsLocalRing.ResidueField O :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c x
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        simp only [id, Algebra.smul_def]
        congr 1
        change IsLocalRing.residue O (algebraMap A O r) = IsLocalRing.residue O (t (e r))
        rw [h] }
  have hlen := LinearMap.length_eq_of_bijective f Function.bijective_id
  rw [hlen, Module.length_eq_rank]
  simp [Module.finrank]

/-- At a point `y` of `Spec B` over the closed point of the local ring `A`, the `A`-length of
`(B/(b))_y` is the residue degree at `y` times the order of `b` in the stalk at `y`. -/
theorem length_localizedModule_toNat_eq_residueDegree_mul {A B : Type u} [CommRing A]
    [IsLocalRing A] [CommRing B] [Algebra A B] (y : Spec (CommRingCat.of B))
    (hy : Spec.map (CommRingCat.ofHom (algebraMap A B)) y = IsLocalRing.closedPoint A) (b : B) :
    (Module.length A (LocalizedModule (show PrimeSpectrum B from y).asIdeal.primeCompl
      (B ⧸ Ideal.span {b}))).toNat =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree y *
        (Ring.ord _ (((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b))).toNat := by
  let ν := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let β : B →+* (Spec (CommRingCat.of B)).presheaf.stalk y :=
    ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let s : A →+* (Spec (CommRingCat.of A)).presheaf.stalk (ν y) :=
    ((Spec (CommRingCat.of A)).presheaf.germ ⊤ (ν y) (by trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  let t := (ν.stalkMap y).hom
  have hts : ∀ r, t (s r) = β (algebraMap A B r) := by
    intro r
    have h1 := ν.germ_stalkMap ⊤ y (by trivial)
    have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B))
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.germ ⊤ (ν y) (by trivial) ≫ ν.stalkMap y =
        CommRingCat.ofHom (algebraMap A B) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
          (Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial) := by
      rw [h1, ← Category.assoc, ← Category.assoc, h2]
      rfl
    exact congrArg (fun f => f.hom r) h3
  have key : ∀ (p : Spec (CommRingCat.of A)) (_ : p = IsLocalRing.closedPoint A),
      Function.Bijective (((Spec (CommRingCat.of A)).presheaf.germ ⊤ p (by trivial)).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := by
    rintro _ rfl
    have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.germ ⊤ (IsLocalRing.closedPoint A) trivial =
        (stalkClosedPointIso (CommRingCat.of A)).inv := by
      rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
    have hb := ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (CommRingCat.of A)).inv
    rw [← h] at hb
    exact hb
  have hs : Function.Bijective s := key (ν y) hy
  let e : A ≃+* (Spec (CommRingCat.of A)).presheaf.stalk (ν y) := RingEquiv.ofBijective s hs
  let : Algebra B ((Spec (CommRingCat.of B)).presheaf.stalk y) := β.toAlgebra
  let : Algebra A ((Spec (CommRingCat.of B)).presheaf.stalk y) :=
    (β.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B ((Spec (CommRingCat.of B)).presheaf.stalk y) :=
    .of_algebraMap_eq' rfl
  have : IsLocalHom t := inferInstance
  have : IsLocalHom (algebraMap A ((Spec (CommRingCat.of B)).presheaf.stalk y)) :=
    ⟨fun r hr => by
      have hr' : IsUnit (t (e r)) := by
        have : t (e r) = β (algebraMap A B r) := hts r
        rw [this]; exact hr
      exact (isUnit_map_iff e r).mp (isUnit_of_map_unit t _ hr')⟩
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of B)).presheaf.stalk y)
      (show PrimeSpectrum B from y).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B y
  have hT := length_localizedModule_quot_eq_ord_mul A B
    ((Spec (CommRingCat.of B)).presheaf.stalk y) (show PrimeSpectrum B from y).asIdeal b
  have hF := length_residueField_toNat_eq_finrank
    (O := (Spec (CommRingCat.of B)).presheaf.stalk y) e t (fun r => hts r)
  rw [hT, ENat.toNat_mul, hF, mul_comm]
  rfl

open Classical in
/-- For a finite algebra `B` over a local ring `A` and `c` in `A` with `B/(c)` of finite
`A`-length, that length is the sum over the closed fibre of residue degree times order. -/
theorem finsum_fibre_length_eq {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (c : A)
    (hA : IsFiniteLength A (B ⧸ Ideal.span {algebraMap A B c})) :
    let ν := Spec.map (CommRingCat.ofHom (algebraMap A B))
    (Function.support fun y : Spec (CommRingCat.of B) =>
      if ν y = IsLocalRing.closedPoint A then
        let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
        let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
        (ν.residueDegree y : ℤ) * ((Ring.ord _ (ι c)).toNat : ℤ)
      else 0).Finite ∧
    ∑ᶠ y : Spec (CommRingCat.of B),
      (if ν y = IsLocalRing.closedPoint A then
        let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
        let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
        (ν.residueDegree y : ℤ) * ((Ring.ord _ (ι c)).toNat : ℤ)
      else 0) = ((Module.length A (B ⧸ Ideal.span {algebraMap A B c})).toNat : ℤ) := by
  intro ν
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Finite (MaximalSpectrum B) := HodgeAtoms.Ring.finite_maximalSpectrum_of_finite A B
  have := Fintype.ofFinite (MaximalSpectrum B)
  have hB : IsFiniteLength B (B ⧸ Ideal.span {algebraMap A B c}) := by
    obtain ⟨h1, h2⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hA
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_of_tower A h1, isArtinian_of_tower A h2⟩
  have hsum := length_eq_sum_localizedModule A B (B ⧸ Ideal.span {algebraMap A B c}) hB
  rw [finsum_eq_sum_of_fintype] at hsum
  have htop : Module.length A (B ⧸ Ideal.span {algebraMap A B c}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr hA
  let toPt : MaximalSpectrum B → Spec (CommRingCat.of B) := fun v =>
    (⟨v.asIdeal, v.isMaximal.isPrime⟩ : PrimeSpectrum B)
  have htoPt : Function.Injective toPt := by
    intro v w h
    exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal h)
  have hfib : ∀ v, ν (toPt v) = IsLocalRing.closedPoint A := by
    intro v
    have hmax : (Ideal.comap (algebraMap A B) v.asIdeal).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) v.asIdeal
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
  have hrange : ∀ y : Spec (CommRingCat.of B), ν y = IsLocalRing.closedPoint A →
      y ∈ Set.range toPt := by
    intro y hy
    have hc : Ideal.comap (algebraMap A B) (show PrimeSpectrum B from y).asIdeal =
        IsLocalRing.maximalIdeal A := congrArg PrimeSpectrum.asIdeal hy
    have hmaxA : (Ideal.comap (algebraMap A B)
        (show PrimeSpectrum B from y).asIdeal).IsMaximal := by
      rw [hc]; exact IsLocalRing.maximalIdeal.isMaximal A
    exact ⟨⟨(show PrimeSpectrum B from y).asIdeal,
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) _ hmaxA⟩, rfl⟩
  refine ⟨(Set.finite_range toPt).subset fun y hy => ?_, ?_⟩
  · by_cases h : ν y = IsLocalRing.closedPoint A
    · exact hrange y h
    · exact absurd (by simp [h]) hy
  · rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map ⟨toPt, htoPt⟩) (fun y hy => by
      by_cases h : ν y = IsLocalRing.closedPoint A
      · obtain ⟨v, rfl⟩ := hrange y h
        simp
      · exact absurd (by simp [h]) hy), Finset.sum_map]
    have hne : ∀ v : MaximalSpectrum B,
        Module.length A (LocalizedModule v.asIdeal.primeCompl
          (B ⧸ Ideal.span {algebraMap A B c})) ≠ ⊤ := by
      intro v hv
      apply htop
      rw [hsum]
      have hle := Finset.single_le_sum (s := Finset.univ) (f := fun i : MaximalSpectrum B =>
        Module.length A (LocalizedModule i.asIdeal.primeCompl
          (B ⧸ Ideal.span {algebraMap A B c}))) (fun _ _ => by simp) (Finset.mem_univ v)
      simp only [hv] at hle
      exact top_le_iff.mp hle
    have hnat : (Module.length A (B ⧸ Ideal.span {algebraMap A B c})).toNat =
        ∑ v : MaximalSpectrum B,
          (Module.length A (LocalizedModule v.asIdeal.primeCompl
            (B ⧸ Ideal.span {algebraMap A B c}))).toNat := by
      have hcast : Module.length A (B ⧸ Ideal.span {algebraMap A B c}) =
          ((∑ v : MaximalSpectrum B,
            (Module.length A (LocalizedModule v.asIdeal.primeCompl
              (B ⧸ Ideal.span {algebraMap A B c}))).toNat : ℕ) : ℕ∞) := by
        rw [hsum]
        push_cast
        exact Finset.sum_congr rfl fun v _ => (ENat.natCast_toNat (hne v)).symm
      rw [hcast, ENat.toNat_natCast]
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : (Module.length A (LocalizedModule v.asIdeal.primeCompl
        (B ⧸ Ideal.span {algebraMap A B c}))).toNat =
        ν.residueDegree (toPt v) *
          (Ring.ord _ (((Spec (CommRingCat.of B)).presheaf.germ ⊤ (toPt v) (by trivial)).hom
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (algebraMap A B c)))).toNat :=
      length_localizedModule_toNat_eq_residueDegree_mul (toPt v) (hfib v) _
    rw [hterm]
    simp only [Function.Embedding.coeFn_mk]
    refine (ite_eq_left_of_eq_true _ _ (eq_true (hfib v))).trans ?_
    push_cast
    rfl

open Classical in
/-- Step 4: the weighted order over the closed fibre of the finite normalization of `A`
is the order in `A`. -/
theorem finsum_fibre_ord_eq (A : Type*) [CommRing A] [IsLocalRing A]
    [IsReduced A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (hfin : Module.Finite A (integralClosure A (Localization (nonZeroDivisors A))))
    (a : nonZeroDivisors A) :
    let B := integralClosure A (Localization (nonZeroDivisors A))
    let ν := Spec.map (CommRingCat.ofHom (algebraMap A B))
    (Function.support fun y : Spec (CommRingCat.of B) =>
      if ν y = IsLocalRing.closedPoint A then
        let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
        let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
        (ν.residueDegree y : ℤ) * ((Ring.ord _ (ι a.val)).toNat : ℤ)
      else 0).Finite ∧
    ∑ᶠ y : Spec (CommRingCat.of B),
      (if ν y = IsLocalRing.closedPoint A then
        let germ := ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y (by trivial)).hom
        let ι := germ.comp ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp (algebraMap A B))
        (ν.residueDegree y : ℤ) * ((Ring.ord _ (ι a.val)).toNat : ℤ)
      else 0) = ((Ring.ord A a.val).toNat : ℤ) := by
  intro B ν
  have : Module.Finite A B := hfin
  have hinj : Function.Injective (algebraMap A B) := by
    intro x y hxy
    exact IsLocalization.injective (Localization (nonZeroDivisors A)) le_rfl
      (congrArg (Subtype.val) hxy)
  have haB : algebraMap A B a.val ∈ nonZeroDivisors B := by
    refine mem_nonZeroDivisors_iff_right.mpr fun x hx => Subtype.ext ?_
    have hx' : (x : Localization (nonZeroDivisors A)) *
        algebraMap A (Localization (nonZeroDivisors A)) a.val = 0 :=
      congrArg Subtype.val hx
    simpa using (IsUnit.mul_left_eq_zero (IsLocalization.map_units _ a)).mp hx'
  have hlen : Module.length A (B ⧸ Ideal.span {algebraMap A B a.val}) =
      Ring.ord A a.val :=
    length_quot_eq_of_finiteLength_cokernel A B hinj a.val haB
      (length_normalization_cokernel_ne_top A)
  have hA : IsFiniteLength A (B ⧸ Ideal.span {algebraMap A B a.val}) := by
    refine TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := a.val) ?_ a.2
    rw [Module.mem_annihilator]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ ((a : A) • y) = 0
    rw [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨h1, h2⟩ := finsum_fibre_length_eq (A := A) (B := B) a.val hA
  exact ⟨h1, h2.trans (by rw [hlen])⟩

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- For a reduced Noetherian local ring of dimension at most one, the order
computed on the normalization fibre equals the order computed in the ring itself. -/
@[blueprint "chow_branch_order_eq_length"]
theorem branchOrder_eq_length (A : Type*) [CommRing A] [IsLocalRing A]
    [IsReduced A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] (a b : nonZeroDivisors A) :
    branchOrder A a b = ((Ring.ord A a.val).toNat : ℤ) - ((Ring.ord A b.val).toNat : ℤ) := by
  classical
  by_cases h : Module.Finite A (integralClosure A (Localization (nonZeroDivisors A)))
  · obtain ⟨hsa, hea⟩ := finsum_fibre_ord_eq A h a
    obtain ⟨hsb, heb⟩ := finsum_fibre_ord_eq A h b
    simp only [branchOrder, h, ↓reduceIte]
    rw [← hea, ← heb, ← finsum_sub_distrib hsa hsb]
    refine finsum_congr fun y => ?_
    split_ifs <;> simp [mul_sub]
  · simp [branchOrder, h]

end HodgeAtoms.Stack
