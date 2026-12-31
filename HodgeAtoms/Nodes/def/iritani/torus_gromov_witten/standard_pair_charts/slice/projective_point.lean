module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Segre.ProjMono
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Complex.Basic
import Hironaka.Algebra.Proj.Dehomogenize

set_option linter.unusedSectionVars false

public section

open CategoryTheory Limits HomogeneousLocalization AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A morphism to `Proj` defined by global sections is an open immersion if the source is affine,
some `t` of degree one goes to `1`, and the comparison from the chart ring `(𝒜_t)₀` is bijective. -/
private theorem isOpenImmersion_fromOfGlobalSections_of_bijective {σ A : Type u} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} [IsAffine X]
    (f : A →+* Γ(X, ⊤)) (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    {t : A} (ht : t ∈ 𝒜 1) (hft : f t = 1)
    (g : Away 𝒜 t →+* Γ(X, ⊤)) (hg : Function.Bijective g)
    (hgf : ∀ (n : ℕ) (b : A) (hb : b ∈ 𝒜 (n • 1)), g (Away.mk 𝒜 ht n b hb) = f b) :
    IsOpenImmersion (Proj.fromOfGlobalSections 𝒜 f hirr) := by
  have hV : X.basicOpen (f t) = ⊤ := by rw [hft]; exact X.basicOpen_one
  have key : ∀ {x : Γ(X, ⊤)} (H : f t = x) (_ : x = 1),
      IsIso (Proj.toBasicOpenOfGlobalSections 𝒜 f H Nat.one_pos ht) := by
    intro x H hx
    subst hx
    have hpow : Submonoid.powers t ≤ Submonoid.comap f (Submonoid.powers (1 : Γ(X, ⊤))) := by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]
      simp [H]
    have hcomp : (IsLocalization.map (Localization.Away (1 : Γ(X, ⊤))) f hpow).comp
        (algebraMap (Away 𝒜 t) (Localization.Away t)) =
        (algebraMap Γ(X, ⊤) (Localization.Away (1 : Γ(X, ⊤)))).comp g := by
      ext y
      obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective 𝒜 ht y
      have hsub : (⟨f (t ^ n), hpow (by exact ⟨n, rfl⟩)⟩ : Submonoid.powers (1 : Γ(X, ⊤))) = 1 :=
        Subtype.ext (by simp [map_pow, H])
      simp only [RingHom.coe_comp, Function.comp_apply, HomogeneousLocalization.algebraMap_apply,
        Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', hgf]
      rw [show (⟨f (t ^ n), _⟩ : Submonoid.powers (1 : Γ(X, ⊤))) = 1 from hsub,
        IsLocalization.mk'_one]
    have hbij : Function.Bijective ((IsLocalization.map (Localization.Away (1 : Γ(X, ⊤))) f hpow).comp
        (algebraMap (Away 𝒜 t) (Localization.Away t))) := by
      rw [hcomp]
      exact (IsLocalization.atOne Γ(X, ⊤) (Localization.Away (1 : Γ(X, ⊤)))).bijective.comp hg
    have hspec : IsIso (Spec.map (CommRingCat.ofHom
        ((IsLocalization.map (Localization.Away (1 : Γ(X, ⊤))) f hpow).comp
          (algebraMap (Away 𝒜 t) (Localization.Away t))))) := by
      have : IsIso (CommRingCat.ofHom
        ((IsLocalization.map (Localization.Away (1 : Γ(X, ⊤))) f hpow).comp
          (algebraMap (Away 𝒜 t) (Localization.Away t)))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hbij
      infer_instance
    have hres : IsIso (X.toSpecΓ ∣_ PrimeSpectrum.basicOpen (1 : Γ(X, ⊤))) :=
      IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme.{u})
        (MorphismProperty.isomorphisms.infer_property _) _
    simp only [Proj.toBasicOpenOfGlobalSections]
    infer_instance
  have := key (rfl : f t = f t) hft
  have hle := (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hirr Nat.one_pos ht).ge
  have hcomp : IsOpenImmersion ((X.basicOpen (f t)).ι ≫ Proj.fromOfGlobalSections 𝒜 f hirr) := by
    rw [← Scheme.Hom.resLE_comp_ι (Proj.fromOfGlobalSections 𝒜 f hirr) hle,
      Proj.fromOfGlobalSections_resLE 𝒜 f hirr Nat.one_pos ht]
    infer_instance
  have hiso : IsIso (X.basicOpen (f t)).ι := by
    rw [← Scheme.isoOfEq_hom_ι X hV, ← Scheme.topIso_hom]
    infer_instance
  have hfac : Proj.fromOfGlobalSections 𝒜 f hirr = inv (X.basicOpen (f t)).ι
      ≫ ((X.basicOpen (f t)).ι ≫ Proj.fromOfGlobalSections 𝒜 f hirr) := by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [hfac]
  infer_instance

open scoped AlgebraicGeometry.Proj in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The map to projective space with coordinates `s`, one of them `1`, is an open immersion as
soon as the other coordinates are polynomial coordinates on the affine source. -/
private theorem isOpenImmersion_fromOfGlobalSections_polynomial {K : Type u} {σ : Type} [CommRing K]
    {X : Scheme.{u}} [IsAffine X] (c : K →+* Γ(X, ⊤)) (s : σ → Γ(X, ⊤)) (j : σ) (hj : s j = 1)
    (hs : Function.Bijective (MvPolynomial.eval₂Hom c (fun i : {i : σ // i ≠ j} => s i.1)))
    (hirr : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ K)).toIdeal.map
      (MvPolynomial.eval₂Hom c s) = ⊤) :
    IsOpenImmersion (Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule σ K)
      (MvPolynomial.eval₂Hom c s) hirr) := by
  classical
  have hX : (MvPolynomial.X j : MvPolynomial σ K) ∈ MvPolynomial.homogeneousSubmodule σ K 1 :=
    AlgebraicGeometry.Proj.X_mem_one K j
  let D := AlgebraicGeometry.Proj.dehom K j (MvPolynomial.X j) rfl
  let q := MvPolynomial.eval₂Hom c (fun i : {i : σ // i ≠ j} => s i.1)
  refine isOpenImmersion_fromOfGlobalSections_of_bijective _ _ hirr hX (by simp [hj])
    (q.comp D.symm.toRingEquiv.toRingHom) (hs.comp D.symm.bijective) ?_
  intro n b hb
  -- every fraction is the image of the dehomogenized numerator
  have hq : q.comp (AlgebraicGeometry.Proj.dehomogenize K j).toRingHom = MvPolynomial.eval₂Hom c s := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [q, MvPolynomial.algHom_C]
    · intro i
      by_cases h : i = j
      · subst h; simp [q, AlgebraicGeometry.Proj.dehomogenize_X_self, hj]
      · simp [q, AlgebraicGeometry.Proj.dehomogenize_X_of_ne K j h]
  have hD : D.symm (Away.mk _ hX n b hb) = AlgebraicGeometry.Proj.dehomogenize K j b := by
    rw [AlgEquiv.symm_apply_eq, AlgebraicGeometry.Proj.dehom_apply]
    rw [AlgebraicGeometry.Proj.dehomAux_dehomogenize]
    exact (AlgebraicGeometry.Proj.aeval_mkX_of_mem K j (MvPolynomial.X j) rfl (m := n)
      (by simpa using hb)).symm
  change q (D.symm _) = _
  rw [hD, ← hq]
  rfl

/-- Setting the coordinate over `i` to `1` and renaming the others gives polynomial coordinates. -/
private theorem bijective_eval₂Hom_insertNth {K B : Type} [CommRing K] [CommRing B] {s : ℕ}
    (e : MvPolynomial (Fin s) K ≃+* B) (c : K →+* B) (hc : ∀ x, c x = e (MvPolynomial.C x))
    (i : Fin (s + 1)) {σ : Type} (τ : σ ≃ Fin (s + 1)) (j : σ) (hj : τ j = i) (v : σ → B)
    (hv : ∀ k, v k = i.insertNth (α := fun _ => B) 1 (fun n => e (MvPolynomial.X n)) (τ k)) :
    Function.Bijective (MvPolynomial.eval₂Hom c (fun k : {k : σ // k ≠ j} => v k.1)) := by
  have hq : ∀ k, k ≠ j ↔ τ k ≠ i := fun k => by rw [← hj, τ.injective.ne_iff]
  let ρ : {k : σ // k ≠ j} ≃ Fin s := (τ.subtypeEquiv hq).trans (finSuccAboveEquiv i).symm
  have hρ (k : {k : σ // k ≠ j}) : i.succAbove (ρ k) = τ k.1 :=
    congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply (τ.subtypeEquiv hq k))
  have h : MvPolynomial.eval₂Hom c (fun k : {k : σ // k ≠ j} => v k.1) =
      e.toRingHom.comp (MvPolynomial.renameEquiv K ρ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [hc]
    · intro k
      simp [hv, ← hρ]
  rw [h]
  exact e.bijective.comp (MvPolynomial.renameEquiv K ρ).bijective

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The point `(x₁, ..., 1, ..., x_s)` of projective space over affine `s`-space is an open
immersion. -/
theorem isOpenImmersion_fromOfGlobalSections_insertNth {s : ℕ} (i : Fin (s + 1)) {σ : Type}
    (τ : σ ≃ Fin (s + 1)) (j : σ) (hj : τ j = i)
    (b : Spec (CommRingCat.of (MvPolynomial (Fin s) ℂ)) ⟶ Spec (CommRingCat.of ℂ))
    (hb : b = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin s) ℂ))))
    (v : σ → Γ(Spec (CommRingCat.of (MvPolynomial (Fin s) ℂ)), ⊤))
    (hv : ∀ k, v k = i.insertNth
      (α := fun _ => Γ(Spec (CommRingCat.of (MvPolynomial (Fin s) ℂ)), ⊤)) 1
      (fun n => (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin s) ℂ))).inv
        (MvPolynomial.X n)) (τ k))
    (hirr : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ ℂ)).toIdeal.map
      (MvPolynomial.eval₂Hom (b.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) v)
        = ⊤) :
    IsOpenImmersion (Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule σ ℂ)
      (MvPolynomial.eval₂Hom (b.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) v)
      hirr) := by
  subst hb
  refine isOpenImmersion_fromOfGlobalSections_polynomial _ v j ?_ ?_ hirr
  · rw [hv j, hj]; simp
  · refine bijective_eval₂Hom_insertNth
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin s) ℂ))).symm.commRingCatIsoToRingEquiv
      _ ?_ i τ j hj v hv
    intro x
    have h := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin s) ℂ)))
    exact (congrArg (fun f => f.hom x) h).symm

end HodgeAtoms
