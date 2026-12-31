module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.TranslatedSmoothModel
import StacksFrontier.AlgebraicGeometry.Thickenings.Existence.Affine

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- An affine scheme over an affine base whose linear coordinate maps
satisfy the universal lifting property has coordinate ring the symmetric
algebra on the module of coordinates. -/
theorem regularSpecialization_linearChart {U Y : Scheme.{0}} [IsAffine U] [IsAffine Y]
    (p : Y ⟶ U) {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (k : R ≃+* Γ(U, ⊤)) :
    letI := (p.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ w : A →ₗ[R] Γ(Y, ⊤),
      (∀ (T : Scheme.{0}) [IsAffine T] (a : T ⟶ U),
        letI := (a.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ v : A →ₗ[R] Γ(T, ⊤), ∃! f : T ⟶ Y, f ≫ p = a ∧
          ∀ b, f.appTop (w b) = v b) →
      ∃ e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y, ⊤),
        ∀ b, e (SymmetricAlgebra.ι R A b) = w b := by
  dsimp only
  intro w huniv
  letI : Algebra R Γ(Y, ⊤) := (p.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨a, ha⟩ := Stacks.AlgebraicGeometry.exists_appTop_eq_of_isAffine
    (X := U) (W := Spec (CommRingCat.of (SymmetricAlgebra R A)))
    (CommRingCat.ofHom ((algebraMap R (SymmetricAlgebra R A)).comp k.symm.toRingHom) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv)
  have ha_apply : ∀ x : Γ(U, ⊤), a.appTop.hom x =
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom
        (algebraMap R (SymmetricAlgebra R A) (k.symm x)) := by
    intro x
    rw [ha]
    rfl
  letI : Algebra R Γ(Spec (CommRingCat.of (SymmetricAlgebra R A)), ⊤) :=
    (a.appTop.hom.comp k.toRingHom).toAlgebra
  have hsmul : ∀ (r : R) (x : SymmetricAlgebra R A),
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom (r • x) =
        r • (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom x := by
    intro r x
    simp only [Algebra.smul_def]
    rw [map_mul]
    congr 1
    show (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom
        (algebraMap R (SymmetricAlgebra R A) r) = a.appTop.hom (k r)
    rw [ha_apply, RingEquiv.symm_apply_apply]
  let ιT : SymmetricAlgebra R A →ₐ[R]
      Γ(Spec (CommRingCat.of (SymmetricAlgebra R A)), ⊤) :=
    AlgHom.mk' _ hsmul
  obtain ⟨f, ⟨hf_over, hf_w⟩, -⟩ := huniv
    (Spec (CommRingCat.of (SymmetricAlgebra R A))) a
    (ιT.toLinearMap.comp (SymmetricAlgebra.ι R A))
  have hf_w' : ∀ b, f.appTop.hom (w b) =
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom
        (SymmetricAlgebra.ι R A b) := by
    intro b
    exact hf_w b
  have h1 : ∀ y : Γ(U, ⊤), f.appTop.hom (p.appTop.hom y) = a.appTop.hom y := by
    intro y
    rw [← hf_over, Scheme.Hom.comp_appTop]
    rfl
  have h2 : ∀ z : SymmetricAlgebra R A,
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).inv.hom z) = z := by
    intro z
    exact CategoryTheory.ConcreteCategory.congr_hom
      (CategoryTheory.Iso.inv_hom_id
        (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A)))) z
  have hGsmul : ∀ (r : R) (x : Γ(Y, ⊤)),
      ((Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).hom.hom.comp
        f.appTop.hom) (r • x) =
      r • (((Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).hom.hom.comp
        f.appTop.hom) x) := by
    intro r x
    simp only [Algebra.smul_def, RingHom.comp_apply, map_mul]
    congr 1
    show (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).hom.hom
        (f.appTop.hom (p.appTop.hom (k r))) = algebraMap R (SymmetricAlgebra R A) r
    rw [h1, ha_apply, RingEquiv.symm_apply_apply, h2]
  let G : Γ(Y, ⊤) →ₐ[R] SymmetricAlgebra R A :=
    AlgHom.mk' _ hGsmul
  have hG_apply : ∀ x : Γ(Y, ⊤), G x =
      (Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R A))).hom.hom
        (f.appTop.hom x) :=
    fun x => rfl
  have hGw : ∀ b, G (w b) = SymmetricAlgebra.ι R A b := by
    intro b
    rw [hG_apply, hf_w', h2]
  have hGF : G.comp (SymmetricAlgebra.lift w) = AlgHom.id R (SymmetricAlgebra R A) := by
    apply SymmetricAlgebra.algHom_ext
    ext b
    show G (SymmetricAlgebra.lift w (SymmetricAlgebra.ι R A b)) =
      SymmetricAlgebra.ι R A b
    rw [SymmetricAlgebra.lift_ι_apply]
    exact hGw b
  obtain ⟨g, hg⟩ := Stacks.AlgebraicGeometry.exists_appTop_eq_of_isAffine
    (X := Y) (W := Y)
    (CommRingCat.ofHom ((SymmetricAlgebra.lift w).comp G).toRingHom)
  have hg_apply : ∀ x : Γ(Y, ⊤), g.appTop.hom x =
      ((SymmetricAlgebra.lift w).comp G) x := by
    intro x
    rw [hg]
    rfl
  have hgover : g ≫ p = p := by
    apply Stacks.Thickenings.hom_ext_of_appTop_eq
    ext y
    rw [Scheme.Hom.comp_appTop]
    show g.appTop.hom (p.appTop.hom y) = p.appTop.hom y
    rw [hg_apply, AlgHom.comp_apply]
    have hy : ∀ r : R, p.appTop.hom (k r) = algebraMap R Γ(Y, ⊤) r :=
      fun r => rfl
    rw [← RingEquiv.apply_symm_apply k y, hy]
    simp
  have hg_w : ∀ b, g.appTop (w b) = w b := by
    intro b
    have h : g.appTop.hom (w b) = w b := by
      rw [hg_apply, AlgHom.comp_apply, hGw b, SymmetricAlgebra.lift_ι_apply]
    exact h
  obtain ⟨f₀, -, huniq⟩ := huniv Y p w
  have hg_id : g = 𝟙 Y := by
    have hg1 := huniq g ⟨hgover, hg_w⟩
    have hg2 := huniq (𝟙 Y) ⟨CategoryTheory.Category.id_comp p, fun b => rfl⟩
    rw [hg1, hg2]
  have hFG : (SymmetricAlgebra.lift w).comp G = AlgHom.id R Γ(Y, ⊤) := by
    ext x
    rw [← hg_apply x, hg_id]
    rfl
  refine ⟨AlgEquiv.ofAlgHom (SymmetricAlgebra.lift w) G hFG hGF, fun b => ?_⟩
  show (SymmetricAlgebra.lift w) (SymmetricAlgebra.ι R A b) = w b
  exact SymmetricAlgebra.lift_ι_apply w b

end HodgeAtoms.Stack
