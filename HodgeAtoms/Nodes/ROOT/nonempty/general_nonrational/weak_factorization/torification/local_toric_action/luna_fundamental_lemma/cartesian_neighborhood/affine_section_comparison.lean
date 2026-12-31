module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.PullbackTensorProduct
import StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.cartesian_over_open

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- A morphism of affine schemes is an isomorphism over a principal open as soon as it is bijective
on the sections there. -/
private theorem isIso_restrict_basicOpen {V P : Scheme.{u}} [IsAffine V] [IsAffine P] (F : V ⟶ P)
    (b : Γ(P, ⊤)) (h : Function.Bijective (F.app (P.basicOpen b)).hom) :
    IsIso (F ∣_ (P.basicOpen b)) := by
  have h1 : IsAffine (P.basicOpen b) := (isAffineOpen_top P).basicOpen b
  have h2 : IsAffine (F ⁻¹ᵁ P.basicOpen b) := by
    have := (isAffineOpen_top V).basicOpen (F.appTop b)
    rw [← Scheme.preimage_basicOpen_top] at this
    exact this
  apply Stacks.AlgebraicGeometry.isIso_of_isAffine_of_isIso_appTop
  rw [morphismRestrict_appTop]
  have h3 : IsIso (F.app (P.basicOpen b)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  have h4 : IsIso (F.app ((P.basicOpen b).ι ''ᵁ ⊤)) := by
    rw [Scheme.Opens.ι_image_top]
    exact h3
  have h5 : ∀ {A B : (TopologicalSpace.Opens V)ᵒᵖ} (e : A = B), IsIso (V.presheaf.map (eqToHom e)) :=
    fun e => by subst e; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; infer_instance
  rw [eqToHom_op]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h4 (h5 _)

/-- Localizing at an element and at its image under a ring isomorphism are the same. -/
private theorem isLocalization_away_comp_ringEquiv {T B R : Type*} [CommRing T] [CommRing B]
    [CommRing R] (e : T ≃+* B) (t : T) (l : B →+* R)
    (h : @IsLocalization.Away B _ (e t) R _ l.toAlgebra) :
    @IsLocalization.Away T _ t R _ (l.comp e.toRingHom).toAlgebra := by
  let : Algebra B R := l.toAlgebra
  let : Algebra T R := (l.comp e.toRingHom).toAlgebra
  have h1 : IsLocalization ((Submonoid.powers (e t)).map e.symm) R :=
    IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers (e t)) R e.symm
  have h2 : (Submonoid.powers (e t)).map e.symm = Submonoid.powers t := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers (e.symm_apply_apply t)
  rw [h2] at h1
  exact h1

/-- Let `V, X, Q_V, Q_X` be affine and `r` a function on `Q_V`. If `Γ(X) ⊗ Γ(Q_V) → Γ(V)` becomes
bijective after inverting `r`, then the square `V → X`, `Q_V → Q_X` is cartesian over `D(r)`. -/
theorem isPullback_over_basicOpen_of_away_bijective {V X QV QX : Scheme.{u}} [IsAffine V]
    [IsAffine X] [IsAffine QV] [IsAffine QX] (eta : V ⟶ X) (qV : V ⟶ QV) (qX : X ⟶ QX)
    (g : QV ⟶ QX) (hg : eta ≫ qX = qV ≫ g) (r : Γ(QV, ⊤))
    [Algebra Γ(QX, ⊤) Γ(X, ⊤)] [Algebra Γ(QX, ⊤) Γ(QV, ⊤)]
    (hqX : algebraMap Γ(QX, ⊤) Γ(X, ⊤) = qX.appTop.hom)
    (hgalg : algebraMap Γ(QX, ⊤) Γ(QV, ⊤) = g.appTop.hom)
    (h : ∀ (ψ : Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤) →+* Γ(V, ⊤)),
      (∀ a b, ψ (a ⊗ₜ b) = eta.appTop a * qV.appTop b) →
      ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra (Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤)) R]
        [Algebra Γ(V, ⊤) S] [IsLocalization.Away ((1 : Γ(X, ⊤)) ⊗ₜ[Γ(QX, ⊤)] r) R]
        [IsLocalization.Away (qV.appTop r) S] (f : R →+* S),
        f.comp (algebraMap (Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤)) R) = (algebraMap Γ(V, ⊤) S).comp ψ →
          Function.Bijective f) :
    IsPullback ((qV ⁻¹ᵁ QV.basicOpen r).ι ≫ eta) (qV ∣_ QV.basicOpen r) qX
      ((QV.basicOpen r).ι ≫ g) := by
  let F : V ⟶ pullback qX g := pullback.lift eta qV hg
  have hF₁ : F ≫ pullback.fst qX g = eta := pullback.lift_fst _ _ _
  have hF₂ : F ≫ pullback.snd qX g = qV := pullback.lift_snd _ _ _
  have hP := IsPullback.of_hasPullback qX g
  refine isPullback_of_isIso_restrict hP F hF₁ hF₂ ?_
  obtain ⟨e, he₁, he₂⟩ : ∃ e : Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤) ≃+* Γ(pullback qX g, ⊤),
      (∀ a, e (a ⊗ₜ 1) = (pullback.fst qX g).appTop a) ∧
        ∀ b, e (1 ⊗ₜ b) = (pullback.snd qX g).appTop b := by
    have a₁ : (inferInstance : Algebra Γ(QX, ⊤) Γ(X, ⊤)) = qX.appTop.hom.toAlgebra :=
      Algebra.algebra_ext _ _ fun c => RingHom.congr_fun hqX c
    have a₂ : (inferInstance : Algebra Γ(QX, ⊤) Γ(QV, ⊤)) = g.appTop.hom.toAlgebra :=
      Algebra.algebra_ext _ _ fun c => RingHom.congr_fun hgalg c
    subst a₁ a₂
    exact ⟨Stacks.AlgebraicGeometry.tensorProductΓEquivOfIsPullback hP,
      Stacks.AlgebraicGeometry.tensorProductΓEquivOfIsPullback_tmul_one hP,
      Stacks.AlgebraicGeometry.tensorProductΓEquivOfIsPullback_one_tmul hP⟩
  let b : Γ(pullback qX g, ⊤) := (pullback.snd qX g).appTop r
  have hb : (pullback.snd qX g) ⁻¹ᵁ QV.basicOpen r = (pullback qX g).basicOpen b :=
    Scheme.preimage_basicOpen_top _ _
  rw [hb]
  apply isIso_restrict_basicOpen
  have hFb : F.appTop b = qV.appTop r := by
    rw [← hF₂, Scheme.Hom.comp_appTop]
    rfl
  let ψ : Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤) →+* Γ(V, ⊤) := F.appTop.hom.comp e.toRingHom
  have hψ : ∀ a c, ψ (a ⊗ₜ c) = eta.appTop a * qV.appTop c := by
    intro a c
    have h1 : a ⊗ₜ[Γ(QX, ⊤)] c = (a ⊗ₜ 1) * (1 ⊗ₜ c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul]
    change F.appTop (e _) * F.appTop (e _) = _
    rw [he₁, he₂, ← hF₁, ← hF₂, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    rfl
  let l : Γ(pullback qX g, ⊤) →+* Γ(pullback qX g, (pullback qX g).basicOpen b) :=
    ((pullback qX g).presheaf.map (homOfLE le_top).op).hom
  let l' : Γ(V, ⊤) →+* Γ(V, F ⁻¹ᵁ (pullback qX g).basicOpen b) :=
    (V.presheaf.map (homOfLE le_top).op).hom
  let : Algebra (Γ(X, ⊤) ⊗[Γ(QX, ⊤)] Γ(QV, ⊤))
      Γ(pullback qX g, (pullback qX g).basicOpen b) := (l.comp e.toRingHom).toAlgebra
  let : Algebra Γ(V, ⊤) Γ(V, F ⁻¹ᵁ (pullback qX g).basicOpen b) := l'.toAlgebra
  have hR : IsLocalization.Away ((1 : Γ(X, ⊤)) ⊗ₜ[Γ(QX, ⊤)] r)
      Γ(pullback qX g, (pullback qX g).basicOpen b) := by
    apply isLocalization_away_comp_ringEquiv e _ l
    rw [he₂]
    exact (isAffineOpen_top (pullback qX g)).isLocalization_of_eq_basicOpen b (homOfLE le_top) rfl
  have hS : IsLocalization.Away (qV.appTop r) Γ(V, F ⁻¹ᵁ (pullback qX g).basicOpen b) := by
    rw [← hFb]
    exact (isAffineOpen_top V).isLocalization_of_eq_basicOpen (F.appTop b) (homOfLE le_top)
      (Scheme.preimage_basicOpen_top _ _)
  refine h ψ hψ _ _ (F.app ((pullback qX g).basicOpen b)).hom ?_
  apply RingHom.ext
  intro t
  exact ConcreteCategory.congr_hom (F.naturality (homOfLE le_top).op) (e t)

end HodgeAtoms
