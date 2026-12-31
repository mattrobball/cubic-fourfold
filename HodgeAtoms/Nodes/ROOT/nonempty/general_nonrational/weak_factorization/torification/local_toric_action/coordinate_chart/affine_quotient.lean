module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.RingHom.FiniteType
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.coaction_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.degree_zero_fg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.sectionwise_basis

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- The degree-zero part of a graded ring meets every extended prime ideal in the prime itself, so
its spectrum is covered. -/
private theorem comap_surjective_of_degree_zero {A₀ A : Type*} [CommRing A₀] [CommRing A]
    [Algebra A₀ A] (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜]
    (hinj : Function.Injective (algebraMap A₀ A))
    (h₀ : ∀ a, a ∈ 𝒜 0 ↔ ∃ r, algebraMap A₀ A r = a) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A₀ A)) := by
  classical
  intro p
  rw [← Set.mem_range, PrimeSpectrum.mem_range_comap_iff]
  refine le_antisymm ?_ Ideal.le_comap_map
  intro r hr
  have key : ∀ a ∈ p.asIdeal.map (algebraMap A₀ A), ∃ s ∈ p.asIdeal,
      algebraMap A₀ A s = (DirectSum.decompose 𝒜 a 0 : A) := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hs, (DirectSum.decompose_of_mem_same 𝒜 ((h₀ _).mpr ⟨s, rfl⟩)).symm⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, DirectSum.decompose_zero]; rfl⟩
    · rintro x y - - ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
      exact ⟨s + t, add_mem hs ht, by
        rw [map_add, h1, h2, DirectSum.decompose_add]; rfl⟩
    · intro b x hx ih
      -- `x` lies in the span; expand it as a combination of elements of `p`.
      clear ih
      refine Submodule.span_induction (p := fun x _ => ∀ b : A, ∃ s ∈ p.asIdeal,
        algebraMap A₀ A s = (DirectSum.decompose 𝒜 (b • x) 0 : A)) ?_ ?_ ?_ ?_ hx b
      · rintro _ ⟨s, hs, rfl⟩ b
        obtain ⟨c, hc⟩ := (h₀ _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 b 0))
        refine ⟨c * s, Ideal.mul_mem_left _ _ hs, ?_⟩
        rw [map_mul, hc, smul_eq_mul]
        exact (DirectSum.coe_decompose_mul_of_right_mem_zero 𝒜 ((h₀ _).mpr ⟨s, rfl⟩)).symm
      · intro b
        exact ⟨0, zero_mem _, by rw [map_zero, smul_zero, DirectSum.decompose_zero]; rfl⟩
      · rintro x y - - h1 h2 b
        obtain ⟨s, hs, h1⟩ := h1 b
        obtain ⟨t, ht, h2⟩ := h2 b
        exact ⟨s + t, add_mem hs ht, by
          rw [map_add, h1, h2, smul_add, DirectSum.decompose_add]; rfl⟩
      · intro c x _ h1 b
        obtain ⟨s, hs, h1⟩ := h1 (b * c)
        exact ⟨s, hs, by rw [h1, mul_smul]⟩
  obtain ⟨s, hs, h1⟩ := key _ hr
  rw [DirectSum.decompose_of_mem_same 𝒜 ((h₀ _).mpr ⟨r, rfl⟩)] at h1
  exact hinj h1 ▸ hs

/-- Over a principal open of the spectrum of the ring of invariants, every invariant function
comes from the base. -/
theorem invariant_sections_basicOpen_of_isAffine {P W U : Scheme.{u}} [IsAffine P] [IsAffine W]
    [IsAffine U] (σ π : P ⟶ W) (q : W ⟶ U) (h : σ ≫ q = π ≫ q)
    (hinj : Function.Injective q.appTop)
    (hinv : ∀ a : Γ(W, ⊤), σ.appTop a = π.appTop a → ∃ t, q.appTop t = a) (O : U.Opens)
    (hO : ∃ r : Γ(U, ⊤), O = U.basicOpen r) :
    Function.Injective (q.app O) ∧
      ∀ s : Γ(W, q ⁻¹ᵁ O), σ.app (q ⁻¹ᵁ O) s =
        π.appLE (q ⁻¹ᵁ O) _
          (le_of_eq (congrArg (fun k : P ⟶ U => k ⁻¹ᵁ O) h)) s →
        ∃ t : Γ(U, O), q.app O t = s := by
  obtain ⟨r, hr⟩ := hO
  let ρ := (U.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op).hom
  let ρ' := (W.presheaf.map (homOfLE (show q ⁻¹ᵁ O ≤ ⊤ from le_top)).op).hom
  let ρ'' := (P.presheaf.map (homOfLE (show σ ⁻¹ᵁ q ⁻¹ᵁ O ≤ ⊤ from le_top)).op).hom
  have hU : @IsLocalization.Away _ _ r _ _ ρ.toAlgebra :=
    (isAffineOpen_top U).isLocalization_of_eq_basicOpen r (homOfLE le_top) hr
  have hW : @IsLocalization.Away _ _ (q.appTop r) _ _ ρ'.toAlgebra :=
    (isAffineOpen_top W).isLocalization_of_eq_basicOpen (q.appTop r) (homOfLE le_top)
      (by rw [hr]; exact Scheme.preimage_basicOpen q r)
  have hP : @IsLocalization.Away _ _ (σ.appTop (q.appTop r)) _ _ ρ''.toAlgebra :=
    (isAffineOpen_top P).isLocalization_of_eq_basicOpen (σ.appTop (q.appTop r)) (homOfLE le_top)
      (by rw [hr, Scheme.preimage_basicOpen q r]; exact Scheme.preimage_basicOpen σ _)
  have hq : ∀ t : Γ(U, ⊤), q.app O (ρ t) = ρ' (q.appTop t) := fun t =>
    ConcreteCategory.congr_hom (q.naturality (homOfLE (show O ≤ ⊤ from le_top)).op) t
  have hσ : ∀ a : Γ(W, ⊤), σ.app (q ⁻¹ᵁ O) (ρ' a) = ρ'' (σ.appTop a) := fun a =>
    ConcreteCategory.congr_hom (σ.naturality (homOfLE le_top).op) a
  have hπ : ∀ a : Γ(W, ⊤), π.appLE (q ⁻¹ᵁ O) (σ ⁻¹ᵁ q ⁻¹ᵁ O)
      (le_of_eq (congrArg (fun k : P ⟶ U => k ⁻¹ᵁ O) h)) (ρ' a) =
      ρ'' (π.appTop a) := by
    intro a
    have e1 : W.presheaf.map (homOfLE (show q ⁻¹ᵁ O ≤ ⊤ from le_top)).op ≫
        π.appLE (q ⁻¹ᵁ O) (σ ⁻¹ᵁ q ⁻¹ᵁ O)
          (le_of_eq (congrArg (fun k : P ⟶ U => k ⁻¹ᵁ O) h)) =
        π.appTop ≫ P.presheaf.map
          (homOfLE (show σ ⁻¹ᵁ q ⁻¹ᵁ O ≤ ⊤ from le_top)).op := by
      rw [Scheme.Hom.map_appLE]
      exact ((congrArg (· ≫ _) (Scheme.Hom.app_eq_appLE (f := π) (U := ⊤))).trans
        (Scheme.Hom.appLE_map π _ _)).symm
    exact ConcreteCategory.congr_hom e1 a
  have hsame : σ.appTop (q.appTop r) = π.appTop (q.appTop r) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, h]
  have hunit : IsUnit (ρ r) :=
    @IsLocalization.Away.algebraMap_isUnit _ _ _ _ ρ.toAlgebra r hU
  refine ⟨?_, fun s hs => ?_⟩
  · refine (injective_iff_map_eq_zero (q.app O).hom).mpr fun t ht => ?_
    obtain ⟨n, a, ha⟩ :=
      (let := ρ.toAlgebra; have := hU; IsLocalization.Away.surj (S := Γ(U, O)) r t)
    have ha' : t * ρ r ^ n = ρ a := ha
    have h1 : ρ' (q.appTop a) = 0 := by
      rw [← hq, ← ha', map_mul]
      exact mul_eq_zero_of_left ht _
    obtain ⟨m, hm⟩ := @IsLocalization.Away.exists_of_eq _ _ _ _ ρ'.toAlgebra (q.appTop r) hW
      (q.appTop a) 0 (h1.trans (map_zero ρ').symm)
    have h2 : r ^ m * a = 0 := by
      apply hinj
      rw [map_mul, map_pow, hm, mul_zero, map_zero]
    have h3 : ρ r ^ m * (t * ρ r ^ n) = 0 := by
      rw [ha', ← map_pow, ← map_mul, h2, map_zero]
    have h4 : t * ρ r ^ n = 0 := ((hunit.pow m).mul_right_eq_zero).mp h3
    exact ((hunit.pow n).mul_left_eq_zero).mp h4
  · obtain ⟨n, a, ha⟩ :=
      (let := ρ'.toAlgebra; have := hW;
        IsLocalization.Away.surj (S := Γ(W, q ⁻¹ᵁ O)) (q.appTop r) s)
    have ha' : s * ρ' (q.appTop r) ^ n = ρ' a := ha
    have h1 : ρ'' (σ.appTop a) = ρ'' (π.appTop a) := by
      rw [← hσ, ← hπ, ← ha', map_mul, map_mul, map_pow, map_pow]
      exact congrArg₂ (· * ·) hs (congrArg (· ^ n)
        ((hσ _).trans ((congrArg ρ'' hsame).trans (hπ _).symm)))
    obtain ⟨m, hm⟩ := @IsLocalization.Away.exists_of_eq _ _ _ _ ρ''.toAlgebra _ hP _ _ h1
    have e1 : σ.appTop (q.appTop r ^ m * a) = σ.appTop (q.appTop r) ^ m * σ.appTop a := by
      rw [map_mul, map_pow]
    have e2 : π.appTop (q.appTop r ^ m * a) = σ.appTop (q.appTop r) ^ m * π.appTop a := by
      rw [map_mul, map_pow, hsame]
    obtain ⟨b, hb⟩ := hinv (q.appTop r ^ m * a) (e1.trans (hm.trans e2.symm))
    obtain ⟨v, hv⟩ := (hunit.pow (m + n))
    refine ⟨ρ b * ↑v⁻¹, ?_⟩
    have h2 : q.app O (ρ r ^ (m + n)) = ρ' (q.appTop r) ^ (m + n) := by
      rw [map_pow, hq]
    have h3 : q.app O (ρ r ^ (m + n)) * q.app O (↑v⁻¹) = 1 := by
      rw [← map_mul, ← hv, Units.mul_inv, map_one]
    rw [map_mul, hq, hb, map_mul, map_pow, ← ha', mul_left_comm, ← pow_add, ← h2, mul_assoc, h3,
      mul_one]

/-- An affine scheme of finite type over a field with an action of the multiplicative group has
an affine good quotient of finite type: the spectrum of the ring of invariant functions. -/
theorem exists_affineGoodQuotient_of_isAffine (K : Type u) [Field K]
    (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [LocallyOfFiniteType V.hom]
    [ModObj (multiplicativeGroupScheme K).X V] :
    ∃ (Q : Over (Spec (CommRingCat.of K))) (q : V ⟶ Q)
      (hinv : (γ[(multiplicativeGroupScheme K).X, V]).left ≫ q.left =
        (snd (multiplicativeGroupScheme K).X V).left ≫ q.left),
      IsAffine Q.left ∧ LocallyOfFiniteType Q.hom ∧ (IsIntegral V.left → IsIntegral Q.left) ∧
        affineGoodQuotient (multiplicativeGroupScheme K).X V Q inferInstance q
          (by ext; exact hinv) := by
  let M : FGCommGrpCat.{u} := multiplicativeCharacterGroup.{u}
  let : Algebra K Γ(V.left, ⊤) := (Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom := Spec.map_preimage _
  obtain ⟨θ, hcoassoc, hcounit, hθ0, -⟩ := exists_coaction_of_isAffine K M V halg
  let A₀ : Subalgebra K Γ(V.left, ⊤) := AlgHom.equalizer θ Algebra.TensorProduct.includeRight
  have hA₀ : ∀ a, a ∈ A₀ ↔ θ a = 1 ⊗ₜ a := fun a => AlgHom.mem_equalizer _ _ _
  have hval : ∀ r : A₀, algebraMap A₀ Γ(V.left, ⊤) r = r := fun r => rfl
  let e : Multiplicative ℤ ≃* M := MulEquiv.ulift.symm
  obtain ⟨𝒜, _, h𝒜⟩ := exists_gradedRing_of_coaction K M e Γ(V.left, ⊤) θ hcoassoc hcounit A₀
    (fun r => (hA₀ _).mp r.2)
  have h𝒜0 : ∀ a, a ∈ 𝒜 0 ↔ a ∈ A₀ := fun a => by
    rw [h𝒜, ofAdd_zero, map_one, ← MonoidAlgebra.one_def, hA₀]
  have hft : Algebra.FiniteType K Γ(V.left, ⊤) := by
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤)))) := by
      rw [halg]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h1
  have hft0 : Algebra.FiniteType K A₀ :=
    (Subalgebra.fg_iff_finiteType A₀).mp (fg_of_mem_degree_zero A₀ 𝒜 h𝒜0)
  let ν : CommRingCat.of A₀ ⟶ Γ(V.left, ⊤) := CommRingCat.ofHom (algebraMap A₀ Γ(V.left, ⊤))
  have hν : Function.Injective ν := Subtype.val_injective
  let Q : Over (Spec (CommRingCat.of K)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A₀)))
  let q₀ : V.left ⟶ Spec (CommRingCat.of A₀) := V.left.isoSpec.hom ≫ Spec.map ν
  let q : V ⟶ Q := Over.homMk q₀ (by
    change (V.left.isoSpec.hom ≫ Spec.map ν) ≫ Spec.map _ = _
    rw [Category.assoc, ← Spec.map_comp]
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) = _
    rw [halg, Iso.hom_inv_id_assoc])
  -- The functions on the quotient.
  let ε := (Scheme.ΓSpecIso (CommRingCat.of A₀))
  have hqtop : ∀ r : A₀, q₀.appTop (ε.inv r) = (r : Γ(V.left, ⊤)) := by
    intro r
    have h1 : ε.inv ≫ q₀.appTop = ν := by
      have h2 : V.left.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom :=
        Scheme.toSpecΓ_appTop V.left
      rw [Scheme.Hom.comp_appTop, h2, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id]
      exact Category.comp_id _
    exact ConcreteCategory.congr_hom h1 r
  have hεsurj : ∀ t, ∃ r, ε.inv r = t := fun t =>
    ⟨ε.hom t, ConcreteCategory.congr_hom ε.hom_inv_id t⟩
  have hinv : (γ[(multiplicativeGroupScheme K).X, V]).left ≫ q₀ =
      (snd (multiplicativeGroupScheme K).X V).left ≫ q₀ := by
    refine ext_of_isAffine ?_
    ext t
    obtain ⟨r, rfl⟩ := hεsurj t
    change (γ[(multiplicativeGroupScheme K).X, V]).left.appTop (q₀.appTop (ε.inv r)) =
      (snd (multiplicativeGroupScheme K).X V).left.appTop (q₀.appTop (ε.inv r))
    rw [hqtop]
    exact (hθ0 _).mp ((hA₀ _).mp r.2)
  have hIsG : IsAffine (multiplicativeGroupScheme K).X.left :=
    IsAffine.of_isIso (eqToHom (groupScheme_X_left K M))
  have hIsP : IsAffine ((multiplicativeGroupScheme K).X ⊗ V).left :=
    inferInstanceAs (IsAffine (Limits.pullback (multiplicativeGroupScheme K).X.hom V.hom))
  have hinj : Function.Injective q₀.appTop := by
    intro t t' h
    obtain ⟨r, rfl⟩ := hεsurj t
    obtain ⟨r', rfl⟩ := hεsurj t'
    rw [hqtop, hqtop] at h
    rw [Subtype.ext h]
  have hsurj : Surjective q₀ := by
    have h1 : Surjective (Spec.map ν) := ⟨comap_surjective_of_degree_zero 𝒜 hν
      (fun a => (h𝒜0 a).trans ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩)⟩
    exact inferInstanceAs (Surjective (V.left.isoSpec.hom ≫ Spec.map ν))
  have hlft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A₀))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      ((RingHom.finiteType_algebraMap).mpr hft0)
  refine ⟨Q, q, hinv, inferInstanceAs (IsAffine (Spec _)), hlft, fun _ => ?_, ?_⟩
  · have : IsDomain A₀ := hν.isDomain (algebraMap A₀ Γ(V.left, ⊤))
    exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of A₀)))
  · refine affineGoodQuotient_of_sectionwise _ V Q q hinv
      (inferInstanceAs (IsAffineHom (V.left.isoSpec.hom ≫ Spec.map ν))) hsurj ?_
    have : IsAffine Q.left := inferInstanceAs (IsAffine (Spec _))
    exact sectionwise_of_basicOpen _ _ q.left hinv
      (invariant_sections_basicOpen_of_isAffine _ _ q.left hinv hinj fun a ha =>
        ⟨ε.inv ⟨a, (hA₀ a).mpr ((hθ0 a).mpr ha)⟩, hqtop _⟩)

end HodgeAtoms
