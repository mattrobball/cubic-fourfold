module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_no_polynomial_factor_isClosedMap
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "h𝐆" => (Eq.trans (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def K
  (TauCeti.SplitTorus.characterGroup (Fin 1))))
    (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver K
      (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))))) : 𝐆 = Scheme.asOver
  (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))) 𝐒)

/-- A morphism from the rank-one split torus to an affine scheme over `K` whose orbit
map extends along neither Laurent chart (at zero or at infinity) has closed range on
scheme points. -/
@[blueprint "laurent_chart_no_extension_range_isClosed"]
theorem laurent_chart_no_extension_range_isClosed
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {W : Scheme} (w : W ⟶ 𝐒) [IsAffine W]
    (l : 𝐆 ⟶ Over.mk w)
    (hno : ∀ e : Bool, ¬ ∃ f : 𝐀 ⟶ Over.mk w,
      (OrbitLimits.construction b normal).val.1 e ≫ f = l) :
    IsClosed (Set.range l.left) := by
  classical
  have hT : 𝐆.left = Spec (CommRingCat.of
      (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left K
      (TauCeti.SplitTorus.characterGroup (Fin 1))
  letI : Algebra K Γ(W, ⊤) := w.sectionsAlgebra ⊤
  have happ : w.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = w.appTop := by
    simp only [AlgebraicGeometry.Scheme.Hom.appLE, AlgebraicGeometry.Scheme.Γ_map_op,
      AlgebraicGeometry.Scheme.Hom.appTop]
    exact (congrArg (w.app ⊤ ≫ ·)
      (W.presheaf.map_id (Opposite.op (w ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens))))).trans
      (Category.comp_id _)
  have halg : CommRingCat.ofHom (algebraMap K Γ(W, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w.appTop := by
    rw [AlgebraicGeometry.Scheme.Hom.algebraMap_sections, CommRingCat.ofHom_hom, happ]
  have hWiso : W.isoSpec.hom ≫ Spec.algebraMap K Γ(W, ⊤) = w := by
    show W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, ⊤))) = w
    rw [halg, Spec.map_comp]
    calc W.toSpecΓ ≫ Spec.map w.appTop ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv
        = (w ≫ (Spec (CommRingCat.of K)).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
        congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
          (Scheme.toSpecΓ_naturality w).symm
      _ = w ≫ ((Spec (CommRingCat.of K)).toSpecΓ ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv) := Category.assoc _ _ _
      _ = w := by
        rw [AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hWinv : W.isoSpec.inv ≫ w = Spec.algebraMap K Γ(W, ⊤) := by
    rw [← hWiso, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eqToHom_left_eq : ∀ {A B : Over 𝐒} (h : A = B),
      (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
    intro A B h
    subst h
    rfl
  have hGhom : 𝐆.hom = eqToHom hT ≫
      Spec.algebraMap K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) := by
    have h := (eqToHom h𝐆).w
    rw [eqToHom_left_eq] at h
    exact h.symm
  have hGhom' : eqToHom hT.symm ≫ 𝐆.hom =
      Spec.algebraMap K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) := by
    rw [hGhom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  let transport : Spec (CommRingCat.of (AddMonoidAlgebra K ℤ)) ⟶ 𝐆.left :=
    Spec.map (CommRingCat.ofHom
      (ClosedPointAction.coordinateEquiv (R := K)).toRingHom) ≫ eqToHom hT.symm
  let transportInv : 𝐆.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra K ℤ)) :=
    eqToHom hT ≫ Spec.map (CommRingCat.ofHom
      (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom)
  have htransport : transportInv ≫ transport = 𝟙 𝐆.left := by
    show (eqToHom hT ≫ Spec.map (CommRingCat.ofHom
        (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom
        (ClosedPointAction.coordinateEquiv (R := K)).toRingHom) ≫ eqToHom hT.symm) = _
    rw [Category.assoc, ← Category.assoc
      (Spec.map (CommRingCat.ofHom
        (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom))
      (Spec.map (CommRingCat.ofHom
        (ClosedPointAction.coordinateEquiv (R := K)).toRingHom)) (eqToHom hT.symm),
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom.comp
        (ClosedPointAction.coordinateEquiv (R := K)).toRingHom = RingHom.id _ := by
      refine RingHom.ext fun a => ?_
      simp
    rw [hcomp]
    show eqToHom hT ≫ Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ eqToHom hT.symm = _
    simp
  let Φ : Spec (CommRingCat.of (AddMonoidAlgebra K ℤ)) ⟶
      Spec (CommRingCat.of Γ(W, ⊤)) :=
    transport ≫ l.left ≫ W.isoSpec.hom
  have hover : Φ ≫ Spec.algebraMap K Γ(W, ⊤) =
      Spec.algebraMap K (AddMonoidAlgebra K ℤ) := by
    have step : Φ ≫ Spec.algebraMap K Γ(W, ⊤) = transport ≫ 𝐆.hom := by
      show (transport ≫ l.left ≫ W.isoSpec.hom) ≫ Spec.algebraMap K Γ(W, ⊤) = _
      simp only [Category.assoc]
      rw [hWiso]
      congr 1
      exact l.w
    rw [step]
    show (Spec.map (CommRingCat.ofHom
        (ClosedPointAction.coordinateEquiv (R := K)).toRingHom) ≫ eqToHom hT.symm) ≫
        𝐆.hom = _
    rw [Category.assoc, hGhom', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    show Spec.map (CommRingCat.ofHom
      ((ClosedPointAction.coordinateEquiv (R := K)).toRingHom.comp
        (algebraMap K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))))) = _
    have hcomm : (ClosedPointAction.coordinateEquiv (R := K)).toRingHom.comp
        (algebraMap K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))) =
        algebraMap K (AddMonoidAlgebra K ℤ) := by
      refine RingHom.ext fun r => ?_
      exact (ClosedPointAction.coordinateEquiv (R := K)).commutes r
    rw [hcomm]
  let f : Γ(W, ⊤) →ₐ[K] LaurentPolynomial K :=
    Spec.homEquivAlgHom ⟨Φ, hover⟩
  have hΦ : Φ = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    have h := congrArg Subtype.val
      (Spec.homEquivAlgHom.symm_apply_apply (⟨Φ, hover⟩ :
        {g : Spec (CommRingCat.of (AddMonoidAlgebra K ℤ)) ⟶
          Spec (CommRingCat.of Γ(W, ⊤)) //
          g ≫ Spec.algebraMap K Γ(W, ⊤) =
            Spec.algebraMap K (AddMonoidAlgebra K ℤ)}))
    rw [AlgebraicGeometry.Spec.homEquivAlgHom_symm_apply_val] at h
    exact h.symm
  have hlleft : l.left = transportInv ≫ Φ ≫ W.isoSpec.inv := by
    show l.left = transportInv ≫ (transport ≫ l.left ≫ W.isoSpec.hom) ≫ W.isoSpec.inv
    rw [← Category.assoc transportInv (transport ≫ l.left ≫ W.isoSpec.hom) W.isoSpec.inv,
      ← Category.assoc transportInv transport (l.left ≫ W.isoSpec.hom),
      htransport, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let c : Bool → (Polynomial K →ₐ[K] MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) :=
    fun e => (ClosedPointAction.coordinateEquiv (R := K)).symm.toAlgHom.comp
      ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
        Polynomial.toLaurentAlg)
  have hc : ∀ e : Bool, ((OrbitLimits.construction b normal).val.1 e).left =
      eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom) := by
    intro e
    change (eqToHom h𝐆 ≫ (Spec.map (CommRingCat.ofHom (c e).toRingHom)).asOver 𝐒).left = _
    simp only [Over.comp_left, eqToHom_left_eq]
    rfl
  have hinv2 : LaurentPolynomial.invert.toAlgHom.comp
      (LaurentPolynomial.invert (R := K)).toAlgHom = AlgHom.id K (LaurentPolynomial K) := by
    refine AlgHom.ext fun a => ?_
    exact LaurentPolynomial.involutive_invert a
  let extOf : (Γ(W, ⊤) →ₐ[K] Polynomial K) → (𝐀 ⟶ Over.mk w) := fun F =>
    Over.homMk (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ W.isoSpec.inv) (by
      show (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ W.isoSpec.inv) ≫ w =
        Spec.algebraMap K (Polynomial K)
      rw [Category.assoc, hWinv, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomm : F.toRingHom.comp (algebraMap K Γ(W, ⊤)) =
          algebraMap K (Polynomial K) := by
        refine RingHom.ext fun r => ?_
        exact F.commutes r
      rw [hcomm])
  have hext : ∀ (F : Γ(W, ⊤) →ₐ[K] Polynomial K) (e : Bool),
      (c e).comp F =
        (ClosedPointAction.coordinateEquiv (R := K)).symm.toAlgHom.comp f →
      (OrbitLimits.construction b normal).val.1 e ≫ extOf F = l := by
    intro F e hAlg
    apply Over.OverMorphism.ext
    show ((OrbitLimits.construction b normal).val.1 e).left ≫ (extOf F).left = l.left
    rw [hc e, hlleft, hΦ]
    show (eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ W.isoSpec.inv) =
      transportInv ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫ W.isoSpec.inv
    have hring : (c e).toRingHom.comp F.toRingHom =
        (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom.comp
          f.toRingHom := by
      refine RingHom.ext fun a => ?_
      have h := AlgHom.congr_fun hAlg a
      simpa using h
    show (eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ W.isoSpec.inv) = _
    rw [Category.assoc, ← Category.assoc
      (Spec.map (CommRingCat.ofHom (c e).toRingHom))
      (Spec.map (CommRingCat.ofHom F.toRingHom)) W.isoSpec.inv,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
    have hmid : eqToHom hT ≫ Spec.map (CommRingCat.ofHom
        ((ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom.comp f.toRingHom)) =
        transportInv ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
      show eqToHom hT ≫ Spec.map (CommRingCat.ofHom
          ((ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom.comp f.toRingHom)) =
        (eqToHom hT ≫ Spec.map (CommRingCat.ofHom
          (ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom)
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    calc (eqToHom hT ≫ Spec.map (CommRingCat.ofHom
          ((ClosedPointAction.coordinateEquiv (R := K)).symm.toRingHom.comp f.toRingHom))) ≫
          W.isoSpec.inv
        = (transportInv ≫ Spec.map (CommRingCat.ofHom f.toRingHom)) ≫ W.isoSpec.inv :=
        congrArg (· ≫ W.isoSpec.inv) hmid
      _ = transportInv ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫ W.isoSpec.inv :=
        Category.assoc _ _ _
  have hzero : ¬ ∃ F : Γ(W, ⊤) →ₐ[K] Polynomial K,
      (Polynomial.toLaurentAlg.restrictScalars K).comp F = f := by
    rintro ⟨F, hF⟩
    apply hno false
    refine ⟨extOf F, hext F false ?_⟩
    have hF' : Polynomial.toLaurentAlg.comp F = f := by
      refine AlgHom.ext fun a => ?_
      have h := AlgHom.congr_fun hF a
      simpa using h
    show ((ClosedPointAction.coordinateEquiv (R := K)).symm.toAlgHom.comp
        ((AlgHom.id K (LaurentPolynomial K)).comp Polynomial.toLaurentAlg)).comp F = _
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, AlgHom.id_comp, hF']
  have hinf : ¬ ∃ F : Γ(W, ⊤) →ₐ[K] Polynomial K,
      (Polynomial.toLaurentAlg.restrictScalars K).comp F =
        LaurentPolynomial.invert.toAlgHom.comp f := by
    rintro ⟨F, hF⟩
    apply hno true
    refine ⟨extOf F, hext F true ?_⟩
    have hF' : Polynomial.toLaurentAlg.comp F =
        LaurentPolynomial.invert.toAlgHom.comp f := by
      refine AlgHom.ext fun a => ?_
      have h := AlgHom.congr_fun hF a
      simpa using h
    show ((ClosedPointAction.coordinateEquiv (R := K)).symm.toAlgHom.comp
        (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg)).comp F = _
    simp only [AlgHom.comp_assoc, hF', ← AlgHom.comp_assoc
      LaurentPolynomial.invert.toAlgHom, hinv2, AlgHom.id_comp]
  have hcm := laurent_no_polynomial_factor_isClosedMap f hzero hinf
  have hclosedΦ : IsClosed (Set.range Φ) := by
    have h := hcm Set.univ isClosed_univ
    rw [Set.image_univ] at h
    rw [hΦ]
    exact h
  have hrangeΦ : Set.range Φ = W.isoSpec.hom '' Set.range l.left := by
    show Set.range (transport ≫ l.left ≫ W.isoSpec.hom) = _
    change Set.range (W.isoSpec.hom ∘ l.left ∘ transport) = _
    rw [Set.range_comp, Set.range_comp]
    have hsurj : Function.Surjective transport := by
      intro t
      refine ⟨transportInv t, ?_⟩
      show transport (transportInv t) = t
      have ht2 : (transportInv ≫ transport) t = (𝟙 𝐆.left) t := by rw [htransport]
      exact ht2
    rw [hsurj.range_eq, Set.image_univ]
  have hclosedInv : IsClosed (W.isoSpec.inv '' Set.range Φ) := by
    have h := (CategoryTheory.Iso.schemeIsoToHomeo W.isoSpec).symm.isClosed_image.mpr
      hclosedΦ
    exact h
  have hrangeEq : Set.range l.left = W.isoSpec.inv '' Set.range Φ := by
    rw [hrangeΦ, ← Set.image_comp]
    simp
  rwa [hrangeEq]

end

end HodgeAtoms
