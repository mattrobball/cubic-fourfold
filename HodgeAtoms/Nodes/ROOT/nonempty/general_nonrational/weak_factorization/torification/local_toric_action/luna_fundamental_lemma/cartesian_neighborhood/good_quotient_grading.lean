module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.coaction_grading

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- Every character with values in the units of `C` is a `C`-point of the diagonalizable group. -/
private theorem exists_point_of_character (K : Type u) [Field K] (M : FGCommGrpCat.{u})
    {C : Type u} [CommRing C] [Algebra K C] (χ : M →* Cˣ) :
    ∃ g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X,
      schemePointsMulEquiv (R := K) (A := C) M g = χ :=
  (schemePointsMulEquiv (R := K) (A := C) M).surjective χ

/-- The weight grading of an affine good quotient `V → Q` by `𝔾ₘ`. The functions on `V` are a
`ℤ`-graded algebra over the functions on `Q`, with degree zero part the functions on `Q`, and `a`
has degree `d` when `a (g • f) = gᵈ a (f)` for all points `f` of `V` and `g` of `𝔾ₘ`. -/
theorem exists_gradedRing_of_affineGoodQuotient (K : Type u) [Field K]
    (V Q : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine Q.left]
    [ModObj (multiplicativeGroupScheme K).X V] (q : V ⟶ Q)
    (hinv : (γ[(multiplicativeGroupScheme K).X, V]).left ≫ q.left =
      (snd (multiplicativeGroupScheme K).X V).left ≫ q.left)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X V Q inferInstance q
      (by ext; exact hinv))
    [Algebra K Γ(V.left, ⊤)]
    (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom)
    [Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤)]
    (hq : ∀ r, algebraMap Γ(Q.left, ⊤) Γ(V.left, ⊤) r = q.left.appTop r) :
    ∃ (𝒜 : ℤ → Submodule Γ(Q.left, ⊤) Γ(V.left, ⊤)) (_ : GradedRing 𝒜),
      (∀ a, a ∈ 𝒜 0 ↔ ∃ r, algebraMap Γ(Q.left, ⊤) Γ(V.left, ⊤) r = a) ∧
      ∀ d a, a ∈ 𝒜 d ↔ ∀ (C : Type u) [CommRing C] [Algebra K C]
        (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
          (multiplicativeGroupScheme K).X)
        (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V)
        (x : Γ(V.left, ⊤) →ₐ[K] C),
        (∀ b, f.left.appTop b = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x b)) →
        (g • f).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (((multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) g ^ d : Cˣ) : C) *
            x a) := by
  let M : FGCommGrpCat.{u} := multiplicativeCharacterGroup.{u}
  obtain ⟨θ, hcoassoc, hcounit, hθ0, hact⟩ :=
    exists_coaction_of_affineGoodQuotient K M V Q q hinv hgood halg
  let e : Multiplicative ℤ ≃* M := MulEquiv.ulift.symm
  obtain ⟨𝒜, hgr, h𝒜⟩ := exists_gradedRing_of_coaction K M e Γ(V.left, ⊤) θ hcoassoc hcounit
    Γ(Q.left, ⊤) (fun r => (hθ0 _).mpr ⟨r, (hq r).symm⟩)
  refine ⟨𝒜, hgr, fun a => ?_, fun d a => ?_⟩
  · rw [h𝒜, ofAdd_zero, map_one, ← MonoidAlgebra.one_def, hθ0]
    simp only [hq]
  · have hchar : ∀ (C : Type u) [CommRing C] [Algebra K C]
        (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
          (multiplicativeGroupScheme K).X),
        schemePointsMulEquiv (R := K) (A := C) M g (e (Multiplicative.ofAdd d)) =
          multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) g ^ d := by
      intro C _ _ g
      rw [multiplicativeGroupSchemePointsMulEquiv_apply, ← map_zpow]
      congr 1
      change ULift.up (Multiplicative.ofAdd d) = ULift.up (Multiplicative.ofAdd (1 : ℤ) ^ d)
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [h𝒜]
    constructor
    · intro ha C _ _ g f x hx
      rw [hact C g f x hx, ha, Algebra.TensorProduct.productMap_apply_tmul,
        MonoidAlgebra.lift_single, one_smul, ← hchar C g]
      rfl
    · intro ha
      let C0 := MonoidAlgebra K M ⊗[K] Γ(V.left, ⊤)
      let inl : MonoidAlgebra K M →ₐ[K] C0 := Algebra.TensorProduct.includeLeft
      let inr : Γ(V.left, ⊤) →ₐ[K] C0 := Algebra.TensorProduct.includeRight
      obtain ⟨g, hg⟩ := exists_point_of_character K M (C := C0)
        ((Units.map inl.toRingHom.toMonoidHom).comp (MonoidAlgebra.of K M).toHomUnits)
      obtain ⟨f, hf⟩ := exists_point_of_algHom V halg inr
      have h1 := (hact C0 g f inr hf a).symm.trans (ha C0 g f inr hf)
      have h2 : MonoidAlgebra.lift K C0 M ((Units.coeHom C0).comp
          (schemePointsMulEquiv (R := K) (A := C0) M g)) = inl := by
        rw [hg]
        refine MonoidAlgebra.algHom_ext (fun m => ?_) (Algebra.ext_id _ _ _)
        rw [MonoidAlgebra.lift_single, one_smul]
        rfl
      have h3 : Algebra.TensorProduct.productMap inl inr = AlgHom.id K C0 := by
        apply Algebra.TensorProduct.ext'
        intro a b
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change (a ⊗ₜ[K] (1 : Γ(V.left, ⊤))) * (1 ⊗ₜ b) = a ⊗ₜ b
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h2, h3, ← hchar, hg] at h1
      have h4 := (Scheme.ΓSpecIso (CommRingCat.of C0)).symm.commRingCatIsoToRingEquiv.injective h1
      refine h4.trans ?_
      change (MonoidAlgebra.single (e (Multiplicative.ofAdd d)) (1 : K) ⊗ₜ[K]
        (1 : Γ(V.left, ⊤))) * (1 ⊗ₜ a) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end HodgeAtoms
