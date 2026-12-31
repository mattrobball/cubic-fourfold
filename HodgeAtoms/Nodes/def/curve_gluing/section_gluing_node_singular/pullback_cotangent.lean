module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.FittingIdeal.Conormal

public section

open TauCeti

namespace HodgeAtoms

/-- If a square of `R`-algebras `C → A → R`, `C → B → R` is a pullback of rings (so compatible
pairs in `A × B` lift uniquely to `C`), then the conormal module `I / I²` of `ker (C → R)` is
isomorphic as an `R`-module to `(I_A / I_A²) × (I_B / I_B²)`. -/
theorem ker_cotangent_equiv_prod_of_pullback {R A B C : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (sA : A →ₐ[R] R) (sB : B →ₐ[R] R) (pA : C →ₐ[R] A) (pB : C →ₐ[R] B)
    (hcomm : sA.comp pA = sB.comp pB)
    (hpb : ∀ (a : A) (b : B), sA a = sB b → ∃! c : C, pA c = a ∧ pB c = b) :
    Nonempty ((RingHom.ker ((sA.comp pA : C →ₐ[R] R) : C →+* R)).Cotangent ≃ₗ[R]
      (RingHom.ker (sA : A →+* R)).Cotangent × (RingHom.ker (sB : B →+* R)).Cotangent) := by
  set sC : C →ₐ[R] R := sA.comp pA
  set IC : Ideal C := RingHom.ker (sC : C →+* R)
  set IA : Ideal A := RingHom.ker (sA : A →+* R)
  set IB : Ideal B := RingHom.ker (sB : B →+* R)
  have hA : IC ≤ IA.comap pA := fun c hc => by
    simpa [IC, IA, sC] using hc
  have hB : IC ≤ IB.comap pB := fun c hc => by
    have hEq : sB (pB c) = sC c := (AlgHom.congr_fun hcomm c).symm
    simpa [IC, IB, hEq] using hc
  let φ : IC.Cotangent →ₗ[R] IA.Cotangent × IB.Cotangent :=
    (Ideal.mapCotangent IC IA pA hA).prod (Ideal.mapCotangent IC IB pB hB)
  have hex₁ : ∀ x : IA, ∃! c : C, pA c = x.1 ∧ pB c = 0 := fun x =>
    hpb x.1 0 (by
      have hx : sA x.1 = 0 := RingHom.mem_ker.mp x.2
      rw [hx, map_zero])
  let ι₁Fun : IA → C := fun x => (hex₁ x).choose
  have hι₁_pA : ∀ x : IA, pA (ι₁Fun x) = x.1 := fun x => (hex₁ x).choose_spec.1.1
  have hι₁_pB : ∀ x : IA, pB (ι₁Fun x) = 0 := fun x => (hex₁ x).choose_spec.1.2
  have hι₁_mem : ∀ x : IA, ι₁Fun x ∈ IC := fun x => by
    change sA (pA (ι₁Fun x)) = 0
    rw [hι₁_pA]
    exact RingHom.mem_ker.mp x.2
  let ι₁ : IA →ₗ[R] IC :=
    { toFun := fun x => ⟨ι₁Fun x, hι₁_mem x⟩
      map_add' := fun x y => Subtype.ext <| by
        exact ((hex₁ (x + y)).choose_spec.2 (ι₁Fun x + ι₁Fun y)
          ⟨by rw [map_add, hι₁_pA, hι₁_pA]; rfl,
           by rw [map_add, hι₁_pB, hι₁_pB, add_zero]⟩).symm
      map_smul' := fun r x => Subtype.ext <| by
        exact ((hex₁ (r • x)).choose_spec.2 (r • ι₁Fun x)
          ⟨by rw [map_smul, hι₁_pA]; rfl,
           by rw [map_smul, hι₁_pB, smul_zero]⟩).symm }
  have hι₁_mul : ∀ x y : IA, (ι₁ (x * y) : C) = (ι₁ x : C) * (ι₁ y : C) := fun x y => by
    exact ((hex₁ (x * y)).choose_spec.2 (ι₁Fun x * ι₁Fun y)
      ⟨by rw [map_mul, hι₁_pA, hι₁_pA]; rfl,
       by rw [map_mul, hι₁_pB, hι₁_pB, mul_zero]⟩).symm
  have hex₂ : ∀ y : IB, ∃! c : C, pA c = 0 ∧ pB c = y.1 := fun y =>
    hpb 0 y.1 (by
      have hy : sB y.1 = 0 := RingHom.mem_ker.mp y.2
      rw [hy, map_zero])
  let ι₂Fun : IB → C := fun y => (hex₂ y).choose
  have hι₂_pA : ∀ y : IB, pA (ι₂Fun y) = 0 := fun y => (hex₂ y).choose_spec.1.1
  have hι₂_pB : ∀ y : IB, pB (ι₂Fun y) = y.1 := fun y => (hex₂ y).choose_spec.1.2
  have hι₂_mem : ∀ y : IB, ι₂Fun y ∈ IC := fun y => by
    have hEq : sA (pA (ι₂Fun y)) = sB (pB (ι₂Fun y)) := AlgHom.congr_fun hcomm (ι₂Fun y)
    change sA (pA (ι₂Fun y)) = 0
    rw [hEq, hι₂_pB]
    exact RingHom.mem_ker.mp y.2
  let ι₂ : IB →ₗ[R] IC :=
    { toFun := fun y => ⟨ι₂Fun y, hι₂_mem y⟩
      map_add' := fun x y => Subtype.ext <| by
        exact ((hex₂ (x + y)).choose_spec.2 (ι₂Fun x + ι₂Fun y)
          ⟨by rw [map_add, hι₂_pA, hι₂_pA, add_zero],
           by rw [map_add, hι₂_pB, hι₂_pB]; rfl⟩).symm
      map_smul' := fun r y => Subtype.ext <| by
        exact ((hex₂ (r • y)).choose_spec.2 (r • ι₂Fun y)
          ⟨by rw [map_smul, hι₂_pA, smul_zero],
           by rw [map_smul, hι₂_pB]; rfl⟩).symm }
  have hι₂_mul : ∀ x y : IB, (ι₂ (x * y) : C) = (ι₂ x : C) * (ι₂ y : C) := fun x y => by
    exact ((hex₂ (x * y)).choose_spec.2 (ι₂Fun x * ι₂Fun y)
      ⟨by rw [map_mul, hι₂_pA, hι₂_pA, mul_zero],
       by rw [map_mul, hι₂_pB, hι₂_pB]; rfl⟩).symm
  let ψ₁ : IA.Cotangent →ₗ[R] IC.Cotangent :=
    Ideal.Cotangent.lift (IC.toCotangent.restrictScalars R ∘ₗ ι₁) fun x y => by
      change IC.toCotangent (ι₁ (x * y)) = 0
      rw [Ideal.toCotangent_eq_zero, hι₁_mul, pow_two]
      exact Ideal.mul_mem_mul (ι₁ x).2 (ι₁ y).2
  let ψ₂ : IB.Cotangent →ₗ[R] IC.Cotangent :=
    Ideal.Cotangent.lift (IC.toCotangent.restrictScalars R ∘ₗ ι₂) fun x y => by
      change IC.toCotangent (ι₂ (x * y)) = 0
      rw [Ideal.toCotangent_eq_zero, hι₂_mul, pow_two]
      exact Ideal.mul_mem_mul (ι₂ x).2 (ι₂ y).2
  let ψ : IA.Cotangent × IB.Cotangent →ₗ[R] IC.Cotangent := ψ₁.coprod ψ₂
  refine ⟨LinearEquiv.ofLinearMap φ ψ ?_ ?_⟩
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := IA.toCotangent_surjective x
    obtain ⟨b, rfl⟩ := IB.toCotangent_surjective y
    have hψ : ψ (IA.toCotangent a, IB.toCotangent b) =
        IC.toCotangent (ι₁ a) + IC.toCotangent (ι₂ b) := by
      change ψ₁ (IA.toCotangent a) + ψ₂ (IB.toCotangent b) = _
      rw [Ideal.Cotangent.lift_toCotangent, Ideal.Cotangent.lift_toCotangent]
      rfl
    change φ (ψ (IA.toCotangent a, IB.toCotangent b)) = (IA.toCotangent a, IB.toCotangent b)
    rw [hψ, map_add]
    change (Ideal.mapCotangent IC IA pA hA (IC.toCotangent (ι₁ a)) +
        Ideal.mapCotangent IC IA pA hA (IC.toCotangent (ι₂ b)),
      Ideal.mapCotangent IC IB pB hB (IC.toCotangent (ι₁ a)) +
        Ideal.mapCotangent IC IB pB hB (IC.toCotangent (ι₂ b))) =
      (IA.toCotangent a, IB.toCotangent b)
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent,
      Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
    refine Prod.ext ?_ ?_
    · have h2 : IA.toCotangent ⟨pA (ι₂ b), hA (ι₂ b).2⟩ = 0 := by
        rw [Ideal.toCotangent_eq_zero]
        change pA (ι₂Fun b) ∈ IA ^ 2
        rw [hι₂_pA]
        exact zero_mem _
      rw [h2, add_zero]
      exact congrArg IA.toCotangent (Subtype.ext (hι₁_pA a))
    · have h1 : IB.toCotangent ⟨pB (ι₁ a), hB (ι₁ a).2⟩ = 0 := by
        rw [Ideal.toCotangent_eq_zero]
        change pB (ι₁Fun a) ∈ IB ^ 2
        rw [hι₁_pB]
        exact zero_mem _
      rw [h1, zero_add]
      exact congrArg IB.toCotangent (Subtype.ext (hι₂_pB b))
  · apply LinearMap.ext
    intro z
    obtain ⟨c, rfl⟩ := IC.toCotangent_surjective z
    change ψ₁ (Ideal.mapCotangent IC IA pA hA (IC.toCotangent c)) +
      ψ₂ (Ideal.mapCotangent IC IB pB hB (IC.toCotangent c)) = IC.toCotangent c
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent,
      Ideal.Cotangent.lift_toCotangent, Ideal.Cotangent.lift_toCotangent]
    change IC.toCotangent (ι₁ ⟨pA c.1, hA c.2⟩) + IC.toCotangent (ι₂ ⟨pB c.1, hB c.2⟩) =
      IC.toCotangent c
    rw [← map_add]
    congr 1
    apply Subtype.ext
    have huniq := hpb (pA c.1) (pB c.1) (AlgHom.congr_fun hcomm c.1)
    have h1 : ι₁Fun ⟨pA c.1, hA c.2⟩ + ι₂Fun ⟨pB c.1, hB c.2⟩ = huniq.choose :=
      huniq.choose_spec.2 _
        ⟨by rw [map_add, hι₁_pA, hι₂_pA, add_zero],
         by rw [map_add, hι₁_pB, hι₂_pB, zero_add]⟩
    have h2 : c.1 = huniq.choose := huniq.choose_spec.2 c.1 ⟨rfl, rfl⟩
    exact h1.trans h2.symm

/-- If an `R`-algebra section `s : A →ₐ[R] R` has kernel generated by a nonzerodivisor `a : A`,
then its conormal module `(ker s) / (ker s)²` is free of rank one over `R`. -/
theorem ker_cotangent_equiv_self_of_isSMulRegular {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (s : A →ₐ[R] R) (a : A) (hreg : IsSMulRegular A a)
    (hker : RingHom.ker (s : A →+* R) = Ideal.span {a}) :
    Nonempty ((RingHom.ker (s : A →+* R)).Cotangent ≃ₗ[R] R) := by
  set I : Ideal A := RingHom.ker (s : A →+* R)
  have ha : a ∈ I := hker.symm ▸ Ideal.subset_span (Set.mem_singleton a)
  let f : R →ₗ[R] I.Cotangent :=
    LinearMap.toSpanSingleton R I.Cotangent (I.toCotangent ⟨a, ha⟩)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro r hr
      have hmem : algebraMap R A r * a ∈ I ^ 2 := by
        have h1 : f r = I.toCotangent ⟨algebraMap R A r * a, I.mul_mem_left _ ha⟩ := by
          change r • I.toCotangent ⟨a, ha⟩ = _
          rw [← algebraMap_smul A r, ← map_smul]
          exact congrArg I.toCotangent (Subtype.ext rfl)
        rw [h1, Ideal.toCotangent_eq_zero] at hr
        exact hr
      rw [hker, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hmul : a * algebraMap R A r = a * (a * c) := by
        calc
          a * algebraMap R A r = algebraMap R A r * a := mul_comm _ _
          _ = a ^ 2 * c := hc
          _ = a * (a * c) := by rw [pow_two, mul_assoc]
      have heq : algebraMap R A r = a * c := hreg hmul
      have hmemI : algebraMap R A r ∈ I := by
        rw [heq, hker, Ideal.mem_span_singleton]
        exact ⟨c, rfl⟩
      have hsr : s (algebraMap R A r) = 0 := RingHom.mem_ker.mp hmemI
      rwa [s.commutes] at hsr
    · intro y
      obtain ⟨⟨x, hx⟩, rfl⟩ := I.toCotangent_surjective y
      have hx' : x ∈ Ideal.span {a} := hker ▸ hx
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
      refine ⟨s u, ?_⟩
      have h1 : f (s u) = I.toCotangent ⟨algebraMap R A (s u) * a, I.mul_mem_left _ ha⟩ := by
        change s u • I.toCotangent ⟨a, ha⟩ = _
        rw [← algebraMap_smul A (s u), ← map_smul]
        exact congrArg I.toCotangent (Subtype.ext rfl)
      rw [h1, Ideal.toCotangent_eq]
      change algebraMap R A (s u) * a - u * a ∈ I ^ 2
      rw [← sub_mul, pow_two]
      refine Ideal.mul_mem_mul ?_ ha
      change s (algebraMap R A (s u) - u) = 0
      rw [map_sub, s.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact ⟨(LinearEquiv.ofBijective f hbij).symm⟩

/-- For a pullback `C = A ×_R B` of `R`-algebras with sections `sA : A →ₐ[R] R` and `sB : B →ₐ[R] R`
whose kernels are each generated by a nonzerodivisor, the first Fitting ideal of `Ω[C⁄R]` lies in
the kernel of the glued section `C →ₐ[R] R`. -/
theorem fittingIdeal_kaehlerDifferential_le_ker_of_pullback {R A B C : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (sA : A →ₐ[R] R) (sB : B →ₐ[R] R) (pA : C →ₐ[R] A) (pB : C →ₐ[R] B)
    (hcomm : sA.comp pA = sB.comp pB)
    (hpb : ∀ (a : A) (b : B), sA a = sB b → ∃! c : C, pA c = a ∧ pB c = b)
    [Module.Finite C Ω[C⁄R]]
    (a : A) (ha_reg : IsSMulRegular A a) (ha_ker : RingHom.ker (sA : A →+* R) = Ideal.span {a})
    (b : B) (hb_reg : IsSMulRegular B b) (hb_ker : RingHom.ker (sB : B →+* R) = Ideal.span {b}) :
    fittingIdeal C Ω[C⁄R] 1 ≤ RingHom.ker ((sA.comp pA : C →ₐ[R] R) : C →+* R) := by
  set sC : C →ₐ[R] R := sA.comp pA
  suffices hbot : (fittingIdeal C Ω[C⁄R] 1).map sC = ⊥ by
    have hle : (fittingIdeal C Ω[C⁄R] 1).map (sC : C →+* R) ≤ ⊥ := hbot.le
    rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot] at hle
    exact hle
  rw [← sC.fittingIdeal_ker_cotangent 1]
  obtain ⟨eProd⟩ := ker_cotangent_equiv_prod_of_pullback sA sB pA pB hcomm hpb
  obtain ⟨eA⟩ := ker_cotangent_equiv_self_of_isSMulRegular sA a ha_reg ha_ker
  obtain ⟨eB⟩ := ker_cotangent_equiv_self_of_isSMulRegular sB b hb_reg hb_ker
  have e : (RingHom.ker (sC : C →+* R)).Cotangent ≃ₗ[R] R × R :=
    eProd.trans (eA.prodCongr eB)
  rw [fittingIdeal_congr e 1]
  nontriviality R
  refine fittingIdeal_eq_bot_of_lt_finrank ?_
  rw [Module.finrank_prod, Module.finrank_self]
  omega

end HodgeAtoms
