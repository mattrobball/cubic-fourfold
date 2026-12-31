module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Category.Ring.Constructions

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- On global functions, the inclusion of `U ≅ Spec R` into the split square-zero thickening
takes the first coordinate. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_appTop_inclusion
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J] (x : TrivSqZeroExt R J) :
    (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R J))).inv.hom x) =
      eU.hom.appTop.hom ((Scheme.ΓSpecIso R).inv.hom x.fst) := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) x
  rw [Scheme.Hom.comp_appTop]
  exact congrArg eU.hom.appTop.hom h.symm

/-- The chart square of the split square-zero thickening: for an affine scheme `S` étale over
`U`, the pullback `P` of `S` along the retraction receives a section `c` making a cartesian
square over the thickening, and the functions on `P` are `Γ(S) ⊗[R] (R ⊕ J)`. Step of
`split_square_zero_etale_ideal`. -/
theorem splitEtale_chart_square
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J]
    (S : Scheme.{u}) [IsAffine S] (e : S ⟶ U) [Etale e] [Algebra R Γ(S, ⊤)]
    (hB : ∀ r : R, algebraMap R Γ(S, ⊤) r =
      e.appTop.hom (eU.hom.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r))) :
    ∃ (P : Scheme.{u}) (q : P ⟶ Spec (CommRingCat.of (TrivSqZeroExt R J))) (c : S ⟶ P)
      (_ : Etale q)
      (_ : IsPullback c e q
        (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)))
      (γ : Γ(S, ⊤) ⊗[R] TrivSqZeroExt R J ≃+* Γ(P, ⊤)),
      (∀ x : TrivSqZeroExt R J, γ (1 ⊗ₜ x) =
        q.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R J))).inv.hom x)) ∧
      ∀ (b : Γ(S, ⊤)) (x : TrivSqZeroExt R J),
        c.appTop.hom (γ (b ⊗ₜ x)) = b * algebraMap R Γ(S, ⊤) x.fst := by
  let E := CommRingCat.of (TrivSqZeroExt R J)
  let ι : R ⟶ E := CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)
  let pr : E ⟶ R := CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom
  let i : U ⟶ Spec E := eU.hom ≫ Spec.map pr
  have hιpr : ι ≫ pr = 𝟙 R := by
    ext r
    rfl
  have hi : i ≫ Spec.map ι = eU.hom := by
    dsimp only [i]
    rw [Category.assoc, ← Spec.map_comp, hιpr, Spec.map_id, Category.comp_id]
  let p := pullback.fst (e ≫ eU.hom) (Spec.map ι)
  let q := pullback.snd (e ≫ eU.hom) (Spec.map ι)
  have hpq : IsPullback p q (e ≫ eU.hom) (Spec.map ι) := IsPullback.of_hasPullback _ _
  have hcomm : 𝟙 S ≫ (e ≫ eU.hom) = (e ≫ i) ≫ Spec.map ι := by
    rw [Category.id_comp, Category.assoc, hi]
  let c : S ⟶ pullback (e ≫ eU.hom) (Spec.map ι) := pullback.lift (𝟙 S) (e ≫ i) hcomm
  have hcp : c ≫ p = 𝟙 S := pullback.lift_fst _ _ _
  have hcq : c ≫ q = e ≫ i := pullback.lift_snd _ _ _
  have hsq : IsPullback c e q i := by
    refine IsPullback.of_right (h₁₂ := p) (h₂₂ := Spec.map ι) (v₁₃ := e ≫ eU.hom) ?_ hcq hpq
    rw [hcp, hi]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have hq : Etale q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpq (inferInstanceAs (Etale (e ≫ eU.hom)))
  -- functions on the pullback
  have hR : IsPushout (CommRingCat.ofHom (algebraMap R Γ(S, ⊤)))
      (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R J))) p.appTop
      ((Scheme.ΓSpecIso E).inv ≫ q.appTop) := by
    refine (isPushout_appTop_of_isPullback hpq).of_iso (Scheme.ΓSpecIso R) (Iso.refl _)
      (Scheme.ΓSpecIso E) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      ext y
      have hy : (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom y) = y :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).hom_inv_id y
      show (e ≫ eU.hom).appTop.hom y = algebraMap R Γ(S, ⊤) ((Scheme.ΓSpecIso R).hom.hom y)
      rw [hB, hy, Scheme.Hom.comp_appTop]
      rfl
    · exact Scheme.ΓSpecIso_naturality ι
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  let k := (CommRingCat.isPushout_tensorProduct R Γ(S, ⊤) (TrivSqZeroExt R J)).isoIsPushout _ _ hR
  let γ : Γ(S, ⊤) ⊗[R] TrivSqZeroExt R J ≃+* Γ(pullback (e ≫ eU.hom) (Spec.map ι), ⊤) :=
    k.commRingCatIsoToRingEquiv
  have hγl : ∀ b : Γ(S, ⊤), γ (b ⊗ₜ 1) = p.appTop.hom b := fun b =>
    ConcreteCategory.congr_hom (IsPushout.inl_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct R Γ(S, ⊤) (TrivSqZeroExt R J)) hR) b
  have hγr : ∀ x : TrivSqZeroExt R J, γ (1 ⊗ₜ x) =
      q.appTop.hom ((Scheme.ΓSpecIso E).inv.hom x) := fun x =>
    ConcreteCategory.congr_hom (IsPushout.inr_isoIsPushout_hom _ _
      (CommRingCat.isPushout_tensorProduct R Γ(S, ⊤) (TrivSqZeroExt R J)) hR) x
  refine ⟨_, q, c, hq, hsq, γ, hγr, fun b x => ?_⟩
  have h1 : c.appTop.hom (p.appTop.hom b) = b := by
    have h := congrArg (fun f : S ⟶ S => f.appTop.hom b) hcp
    simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] using h
  have h2 : ∀ y, c.appTop.hom (q.appTop.hom y) = e.appTop.hom (i.appTop.hom y) := by
    intro y
    have h := congrArg (fun f : S ⟶ Spec E => f.appTop.hom y) hcq
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h
  have hsplit : b ⊗ₜ[R] x = (b ⊗ₜ[R] (1 : TrivSqZeroExt R J)) * ((1 : Γ(S, ⊤)) ⊗ₜ[R] x) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit, map_mul γ, map_mul c.appTop.hom, hγl, hγr, h1, h2, hB]
  exact congrArg (fun t => b * e.appTop.hom t) (splitEtale_appTop_inclusion R U eU J x)

end HodgeAtoms.Stack
