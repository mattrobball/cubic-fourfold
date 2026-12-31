module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.ClosedPointAction (coordinateEquiv closedPointEquiv closedPointEquiv_val
  action orbit openAction openAction_equivariant)
open scoped CategoryTheory.MonObj

namespace HodgeAtoms.OrbitLimits

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "h𝐆" => (Eq.trans (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def K
  (TauCeti.SplitTorus.characterGroup (Fin 1))))
    (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver K
      (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))))) : 𝐆 = Scheme.asOver
  (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))) 𝐒)

omit [IsAlgClosed K] in
/-- Every point of the affine line lies in the image of the torus chart at either end, or is the
origin. -/
theorem chart_range_or_zero (e : Bool) (p : Spec (CommRingCat.of (Polynomial K))) :
    p ∈ Set.range (Spec.map (CommRingCat.ofHom
      (((coordinateEquiv (R := K)).symm.toAlgHom.comp
        ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
          Polynomial.toLaurentAlg)).toRingHom))) ∨
      p = (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom))
          (IsLocalRing.closedPoint K) := by
  by_cases hX : (Polynomial.X : Polynomial K) ∈ p.asIdeal
  · right
    have hker : RingHom.ker (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom =
        p.asIdeal := by
      have hmax : (RingHom.ker
          (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ fun c => ⟨Polynomial.C c, by simp⟩
      refine hmax.eq_of_le p.isPrime.ne_top ?_
      intro f hf
      have hdvd : (Polynomial.X : Polynomial K) ∣ f := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hf
      obtain ⟨g, rfl⟩ := hdvd
      exact Ideal.mul_mem_right _ _ hX
    have key : ∀ q : PrimeSpectrum K,
        p = PrimeSpectrum.comap (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom q := by
      intro q
      apply PrimeSpectrum.ext
      have hq : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      change p.asIdeal = Ideal.comap _ q.asIdeal
      rw [hq, ← RingHom.ker_eq_comap_bot, hker]
    exact key _
  · left
    have hmem : p ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (Polynomial K) (LaurentPolynomial K))) := by
      rw [PrimeSpectrum.localization_away_comap_range (LaurentPolynomial K)
        (Polynomial.X : Polynomial K)]
      exact hX
    obtain ⟨q, rfl⟩ := hmem
    let c : Polynomial K →ₐ[K] MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)) :=
      (coordinateEquiv (R := K)).symm.toAlgHom.comp
        ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
          Polynomial.toLaurentAlg)
    let ψ : MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)) →+* LaurentPolynomial K :=
      (if e then (LaurentPolynomial.invert (R := K)).toRingEquiv.toRingHom else RingHom.id _).comp
        (coordinateEquiv (R := K)).toRingEquiv.toRingHom
    have hψ : ψ.comp c.toRingHom = algebraMap (Polynomial K) (LaurentPolynomial K) := by
      ext f <;> cases e <;> simp [ψ, c]
    have hmem' : PrimeSpectrum.comap (algebraMap (Polynomial K) (LaurentPolynomial K)) q ∈
        Set.range (Spec.map (CommRingCat.ofHom c.toRingHom)) := by
      refine ⟨PrimeSpectrum.comap ψ q, ?_⟩
      change PrimeSpectrum.comap c.toRingHom (PrimeSpectrum.comap ψ q) = _
      rw [← PrimeSpectrum.comap_comp_apply, hψ]
    exact hmem'

/-- For an invariant open `U` of `V`, a closed point of `U` has a limit in `U` at a given end
exactly when its limit in `V` at that end exists and lies in `U`. -/
@[blueprint "orbit_limit_open"]
theorem orbitLimit_open_iff {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens) [IsIntegral U.toScheme] [QuasiCompact (U.ι ≫ v)]
    (normalU : ∀ x : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk x))
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    letI := openAction v U stable
    ∀ (e : Bool) (x : closedPoints U.toScheme),
      Nonempty ((construction (U.ι ≫ v) normalU).val.2.2.2.1 e x) ↔
        ∃ y : closedPoints V,
          (construction v normal).val.2.2.2.2.2.1 e
            (closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫
              (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))) y ∧ y.val ∈ U := by
  let actU := openAction v U stable
  have hEq := openAction_equivariant v U stable
  intro e x
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  let p := (closedPointEquiv (U.ι ≫ v)).symm x
  have horbit : orbit (U.ι ≫ v) x ≫ iU = orbit v (closedPointEquiv v (p ≫ iU)) := by
    simp only [orbit, Equiv.symm_apply_apply]
    exact TauCeti.orbitMap_comp _ _ _
  constructor
  · rintro ⟨f⟩
    let z : 𝟙_ (Over 𝐒) ⟶ 𝐀 := (construction v normal).val.2.1
    refine ⟨closedPointEquiv v (z ≫ f.1 ≫ iU), ⟨⟨f.1 ≫ iU, ?_⟩, rfl⟩, ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ iU) f.2).trans horbit)
    · change U.ι ((z ≫ f.1).left (IsLocalRing.closedPoint K)) ∈ U
      exact ((z ≫ f.1).left (IsLocalRing.closedPoint K)).property
  · rintro ⟨y, ⟨g, hg⟩, hyU⟩
    have hrange : Set.range g.1.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      let c : Bool → (Polynomial K →ₐ[K]
          MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) :=
        fun e => (coordinateEquiv (R := K)).symm.toAlgHom.comp
          ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
            Polynomial.toLaurentAlg)
      have hT := TauCeti.DiagonalizableGroup.groupScheme_X_left K
        (TauCeti.SplitTorus.characterGroup (Fin 1))
      have hEqRange : ∀ {X Y Z : Scheme} (h : X = Y) (g : Y ⟶ Z),
          Set.range (eqToHom h ≫ g) = Set.range g := by
        intro X Y Z h g
        subst h
        simp
      have hleft : ((construction v normal).val.1 e).left =
          eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom) := by
        have eqToHom_left_eq : ∀ {A B : Over 𝐒} (h : A = B),
            (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
          intro A B h
          subst h
          rfl
        change (eqToHom h𝐆 ≫ (Spec.map (CommRingCat.ofHom (c e).toRingHom)).asOver 𝐒).left = _
        simp only [Over.comp_left, eqToHom_left_eq]
        rfl
      have hzero : ((construction v normal).val.2.1).left (IsLocalRing.closedPoint K) =
          (Spec.map (CommRingCat.ofHom
            (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom))
            (IsLocalRing.closedPoint K) := by
        rfl
      rcases chart_range_or_zero e q with ⟨t, ht⟩ | hz
      · have hq : q ∈ Set.range ((construction v normal).val.1 e).left := by
          rw [hleft]
          exact (hEqRange hT
            (Spec.map (CommRingCat.ofHom (c e).toRingHom))).ge ⟨t, ht⟩
        obtain ⟨t, rfl⟩ := hq
        have h1 : g.1.left (((construction v normal).val.1 e).left t) =
            U.ι ((orbit (U.ι ≫ v) x).left t) :=
          congrArg (fun φ : _ ⟶ Over.mk v => φ.left t) (g.2.trans horbit.symm)
        rw [h1]
        exact ((orbit (U.ι ≫ v) x).left t).property
      · have hq : q = ((construction v normal).val.2.1).left
            (IsLocalRing.closedPoint K) := by
          rw [hz, hzero]
        subst hq
        have h2 : g.1.left (((construction v normal).val.2.1).left
            (IsLocalRing.closedPoint K)) = y.val := by
          rw [← hg]
          rfl
        rw [h2]
        exact hyU
    let f : 𝐀 ⟶ Over.mk (U.ι ≫ v) :=
      Over.homMk (IsOpenImmersion.lift U.ι g.1.left hrange) (by
        change _ ≫ (U.ι ≫ v) = _
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w g.1)
    have hf : f ≫ iU = g.1 := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have : Mono iU := Over.mono_of_mono_left iU
    refine ⟨⟨f, (cancel_mono iU).1 ?_⟩⟩
    rw [Category.assoc, hf, horbit]
    exact g.2

/-- If the closed points of an open `W` of `V` are those of the invariant open `U` with no limit
in `U` at a given end, then the preimage of `W` in `U` represents the nonextension locus of the
restricted action at that end. -/
theorem representative_of_open {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens) [IsIntegral U.toScheme] [QuasiCompact (U.ι ≫ v)]
    (normalU : ∀ x : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk x))
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (e : Bool) (W : V.Opens)
    (hpts : ∀ x : closedPoints V, x.val ∈ W ↔ x.val ∈ U ∧
      ¬∃ y : closedPoints V, y.val ∈ U ∧ (construction v normal).val.2.2.2.2.2.1 e x y) :
    letI := openAction v U stable
    (construction (U.ι ≫ v) normalU).val.2.2.2.2.2.2.2.1 e (U.ι ⁻¹ᵁ W) := by
  let := openAction v U stable
  change (construction (U.ι ≫ v) normalU).val.2.2.2.2.2.2.1 e =
    {x : closedPoints U.toScheme | x.val ∈ U.ι ⁻¹ᵁ W}
  ext x
  change ¬Nonempty ((construction (U.ι ≫ v) normalU).val.2.2.2.1 e x) ↔ U.ι x.val ∈ W
  have hiff := orbitLimit_open_iff v normal U normalU stable e x
  let x' : closedPoints V := closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫
    (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))
  have hx' : x'.val = U.ι x.val := by
    rw [closedPointEquiv_val]
    change U.ι (((closedPointEquiv (U.ι ≫ v)).symm x).left (IsLocalRing.closedPoint K)) = _
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hx'U : x'.val ∈ U := by
    rw [hx']
    exact x.val.property
  rw [← hx']
  constructor
  · intro hn
    exact (hpts x').2 ⟨hx'U, fun ⟨y, hyU, hL⟩ => hn (hiff.2 ⟨y, hL, hyU⟩)⟩
  · intro hx hne
    obtain ⟨y, hL, hyU⟩ := hiff.1 hne
    exact ((hpts x').1 hx).2 ⟨y, hyU, hL⟩

end HodgeAtoms.OrbitLimits
