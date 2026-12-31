module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import Hironaka.Scheme.BlowUp.InverseImage
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.coaction

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

section Points

variable {K : Type u} [Field K] (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
  [Algebra K Γ(V.left, ⊤)]
  (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) = V.left.isoSpec.inv ≫ V.hom)

/-- The point of an affine `K`-scheme given by a homomorphism of `K`-algebras. -/
private noncomputable def pointOfAlgHom {C : Type u} [CommRing C] [Algebra K C]
    (x : Γ(V.left, ⊤) →ₐ[K] C) :
    (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V :=
  (Spec.map (CommRingCat.ofHom x.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫
    (Over.isoMk V.left.isoSpec.symm halg.symm :
      (Spec Γ(V.left, ⊤)).asOver (Spec (CommRingCat.of K)) ≅ V).hom

private theorem pointOfAlgHom_appTop {C : Type u} [CommRing C] [Algebra K C]
    (x : Γ(V.left, ⊤) →ₐ[K] C) (a : Γ(V.left, ⊤)) :
    (pointOfAlgHom V halg x).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a) := by
  change (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ V.left.isoSpec.inv).appTop a = _
  rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom x.toRingHom)) a).symm

private theorem pointOfAlgHom_surjective {C : Type u} [CommRing C] [Algebra K C]
    (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V) :
    ∃ y : Γ(V.left, ⊤) →ₐ[K] C, f = pointOfAlgHom V halg y := by
  let e : (Spec Γ(V.left, ⊤)).asOver (Spec (CommRingCat.of K)) ≅ V :=
    Over.isoMk V.left.isoSpec.symm halg.symm
  let φ : CommRingCat.of Γ(V.left, ⊤) ⟶ CommRingCat.of C := Spec.preimage (f ≫ e.inv).left
  have hφ : Spec.map φ = (f ≫ e.inv).left := Spec.map_preimage _
  have hbase : CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤)) ≫ φ =
      CommRingCat.ofHom (algebraMap K C) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ]
    exact Over.w (f ≫ e.inv)
  refine ⟨{ φ.hom with commutes' := fun k => ConcreteCategory.congr_hom hbase k }, ?_⟩
  change f = _ ≫ e.hom
  rw [← Iso.comp_inv_eq]
  apply Over.OverMorphism.ext
  exact hφ.symm

include halg in
/-- A homomorphism of `K`-algebras from the functions on an affine scheme is a point. -/
theorem exists_point_of_algHom {C : Type u} [CommRing C] [Algebra K C]
    (x : Γ(V.left, ⊤) →ₐ[K] C) :
    ∃ f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V,
      ∀ a, f.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a) :=
  ⟨pointOfAlgHom V halg x, pointOfAlgHom_appTop V halg x⟩

include halg in
/-- A point of an affine scheme is evaluation along a homomorphism of `K`-algebras. -/
theorem exists_algHom_of_point {C : Type u} [CommRing C] [Algebra K C]
    (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V) :
    ∃ x : Γ(V.left, ⊤) →ₐ[K] C,
      ∀ a, f.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a) := by
  obtain ⟨x, rfl⟩ := pointOfAlgHom_surjective V halg f
  exact ⟨x, pointOfAlgHom_appTop V halg x⟩

include halg in
/-- Points of an affine scheme with the same values on all functions are equal. -/
theorem point_ext_of_appTop {C : Type u} [CommRing C] [Algebra K C]
    {f g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V}
    (h : ∀ a, f.left.appTop a = g.left.appTop a) : f = g := by
  obtain ⟨x, rfl⟩ := pointOfAlgHom_surjective V halg f
  obtain ⟨y, rfl⟩ := pointOfAlgHom_surjective V halg g
  congr 1
  apply AlgHom.ext
  intro a
  apply Scheme.IdealSheafData.injective_ΓSpecIso_inv (S := CommRingCat.of C)
  rw [← pointOfAlgHom_appTop V halg x, ← pointOfAlgHom_appTop V halg y, h]

end Points

/-- An action of a diagonalizable group on an affine scheme `V` over a field, written as a
coaction `θ` on the functions of `V`: `θ` is coassociative and counital, it describes the action
on points, and `θ a = 1 ⊗ a` exactly when `a` is an invariant function. -/
theorem exists_coaction_of_isAffine (K : Type u) [Field K] (M : FGCommGrpCat.{u})
    (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [ModObj (groupScheme K M).X V]
    [Algebra K Γ(V.left, ⊤)]
    (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom) :
    ∃ θ : Γ(V.left, ⊤) →ₐ[K] MonoidAlgebra K M ⊗[K] Γ(V.left, ⊤),
      (∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C)
        (x : Γ(V.left, ⊤) →ₐ[K] C) (a : Γ(V.left, ⊤)),
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
          Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
            ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a)) ∧
      (∀ a, Algebra.TensorProduct.productMap (MonoidAlgebra.lift K Γ(V.left, ⊤) M 1)
        (AlgHom.id K Γ(V.left, ⊤)) (θ a) = a) ∧
      (∀ a, θ a = 1 ⊗ₜ a ↔ (γ[(groupScheme K M).X, V]).left.appTop a =
        (snd (groupScheme K M).X V).left.appTop a) ∧
      ∀ (C : Type u) [CommRing C] [Algebra K C]
        (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X)
        (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V)
        (x : Γ(V.left, ⊤) →ₐ[K] C),
        (∀ a, f.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a)) →
        ∀ a, (g • f).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M
            ((Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g))) x (θ a)) := by
  let e : (Spec Γ(V.left, ⊤)).asOver (Spec (CommRingCat.of K)) ≅ V :=
    Over.isoMk V.left.isoSpec.symm halg.symm
  obtain ⟨θ, hθ⟩ := exists_coaction_of_modObj K M V Γ(V.left, ⊤) e
  let pt : ∀ (C : Type u) [CommRing C] [Algebra K C], (Γ(V.left, ⊤) →ₐ[K] C) →
      ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V) :=
    fun C _ _ x => pointOfAlgHom V halg x
  have happ : ∀ (C : Type u) [CommRing C] [Algebra K C] (x : Γ(V.left, ⊤) →ₐ[K] C)
      (a : Γ(V.left, ⊤)),
      (pt C x).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a) :=
    fun C _ _ x a => pointOfAlgHom_appTop V halg x a
  have hinj : ∀ (C : Type u) [CommRing C] [Algebra K C] (x y : Γ(V.left, ⊤) →ₐ[K] C),
      pt C x = pt C y → x = y := by
    intro C _ _ x y h
    apply AlgHom.ext
    intro a
    apply Scheme.IdealSheafData.injective_ΓSpecIso_inv (S := CommRingCat.of C)
    rw [← happ C x, ← happ C y, h]
  have hchar : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ : M →* Cˣ),
      ∃ g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X,
        schemePointsMulEquiv (R := K) (A := C) M g = χ :=
    fun C _ _ χ => (schemePointsMulEquiv (R := K) (A := C) M).surjective χ
  have hact : ∀ (C : Type u) [CommRing C] [Algebra K C]
      (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X)
      (χ : M →* C), (Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g) = χ →
      ∀ x : Γ(V.left, ⊤) →ₐ[K] C, g • pt C x =
        pt C ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ) x).comp θ) := by
    intro C _ _ g χ hχ x
    subst hχ
    exact hθ C g x
  have hcoassoc : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C)
      (x : Γ(V.left, ⊤) →ₐ[K] C) (a : Γ(V.left, ⊤)),
      Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
          ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a) := by
    intro C _ _ χ₁ χ₂ x a
    obtain ⟨g₁, h₁⟩ := hchar C χ₁.toHomUnits
    obtain ⟨g₂, h₂⟩ := hchar C χ₂.toHomUnits
    have e₁ : (Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g₁) = χ₁ := by
      rw [h₁]
      rfl
    have e₂ : (Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g₂) = χ₂ := by
      rw [h₂]
      rfl
    have e₁₂ : (Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M (g₁ * g₂)) =
        χ₁ * χ₂ := by
      rw [map_mul, h₁, h₂]
      rfl
    have h := mul_smul g₁ g₂ (pt C x)
    rw [hact C _ _ e₁₂, hact C _ _ e₂, hact C _ _ e₁] at h
    exact AlgHom.congr_fun (hinj C _ _ h) a
  have hcounit : ∀ a, Algebra.TensorProduct.productMap (MonoidAlgebra.lift K Γ(V.left, ⊤) M 1)
      (AlgHom.id K Γ(V.left, ⊤)) (θ a) = a := by
    intro a
    have h := one_smul ((Spec (CommRingCat.of Γ(V.left, ⊤))).asOver (Spec (CommRingCat.of K)) ⟶
      (groupScheme K M).X) (pt Γ(V.left, ⊤) (AlgHom.id K Γ(V.left, ⊤)))
    rw [hact _ _ 1 (by rw [map_one]; rfl)] at h
    exact AlgHom.congr_fun (hinj _ _ _ h) a
  -- Invariant functions satisfy the equalizer condition.
  have hIsG : IsAffine (groupScheme K M).X.left :=
    IsAffine.of_isIso (eqToHom (groupScheme_X_left K M))
  have hIsP : IsAffine ((groupScheme K M).X ⊗ V).left :=
    inferInstanceAs (IsAffine (Limits.pullback (groupScheme K M).X.hom V.hom))
  have hmem : ∀ s : Γ(V.left, ⊤), θ s = 1 ⊗ₜ s → (γ[(groupScheme K M).X, V]).left.appTop s =
      (snd (groupScheme K M).X V).left.appTop s := by
    intro s hs
    let P := ((groupScheme K M).X ⊗ V)
    let : Algebra K Γ(P.left, ⊤) := (Spec.preimage (P.left.isoSpec.inv ≫ P.hom)).hom.toAlgebra
    let i : (Spec Γ(P.left, ⊤)).asOver (Spec (CommRingCat.of K)) ⟶ P :=
      Over.homMk P.left.isoSpec.inv (Spec.map_preimage _).symm
    obtain ⟨y, hy⟩ := pointOfAlgHom_surjective V halg (i ≫ snd _ _)
    obtain ⟨g, hg⟩ : ∃ g, g = i ≫ fst _ _ := ⟨_, rfl⟩
    have hsm : i ≫ γ[(groupScheme K M).X, V] = g • pt _ y := by
      change _ = g • pointOfAlgHom V halg y
      rw [← hy, hg, Hom.smul_def, lift_comp_fst_snd]
    rw [hact _ g _ rfl] at hsm
    have h1 := congrArg (fun f => f.left.appTop s) hsm
    have h2 := congrArg (fun f => f.left.appTop s) hy
    simp only [happ, AlgHom.comp_apply, hs, Algebra.TensorProduct.productMap_apply_tmul,
      map_one, one_mul] at h1
    simp only [pointOfAlgHom_appTop] at h2
    have h3 := h1.trans h2.symm
    have hi : Function.Injective i.left.appTop := by
      change Function.Injective P.left.isoSpec.inv.appTop
      rw [Scheme.isoSpec_inv_appTop]
      exact Scheme.IdealSheafData.injective_ΓSpecIso_inv
    exact hi h3
  have hpull : ∀ s : Γ(V.left, ⊤), (γ[(groupScheme K M).X, V]).left.appTop s =
      (snd (groupScheme K M).X V).left.appTop s → θ s = 1 ⊗ₜ s := by
    intro s hs
    let C0 := MonoidAlgebra K M ⊗[K] Γ(V.left, ⊤)
    let inl : MonoidAlgebra K M →ₐ[K] C0 := Algebra.TensorProduct.includeLeft
    let inr : Γ(V.left, ⊤) →ₐ[K] C0 := Algebra.TensorProduct.includeRight
    obtain ⟨g, hg⟩ := hchar C0
      ((Units.map inl.toRingHom.toMonoidHom).comp (MonoidAlgebra.of K M).toHomUnits)
    have h1 : g • pt C0 inr = pt C0 θ := by
      rw [hact C0 g (inl.toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M))
        (by rw [hg]; rfl)]
      have h2 : MonoidAlgebra.lift K C0 M (inl.toRingHom.toMonoidHom.comp (MonoidAlgebra.of K M)) =
          inl := by
        refine MonoidAlgebra.algHom_ext (fun m => ?_) (Algebra.ext_id _ _ _)
        rw [MonoidAlgebra.lift_single, one_smul]
        rfl
      have h3 : Algebra.TensorProduct.productMap inl inr = AlgHom.id K C0 := by
        apply Algebra.TensorProduct.ext'
        intro a b
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change (a ⊗ₜ[K] (1 : Γ(V.left, ⊤))) * (1 ⊗ₜ b) = a ⊗ₜ b
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h2, h3, AlgHom.id_comp]
    have h4 : (pt C0 θ).left.appTop s = (pt C0 inr).left.appTop s := by
      rw [← h1, Hom.smul_def, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, lift_snd]
    rw [happ, happ] at h4
    exact Scheme.IdealSheafData.injective_ΓSpecIso_inv (S := CommRingCat.of C0) h4
  refine ⟨θ, hcoassoc, hcounit, fun a => ⟨hmem a, hpull a⟩, ?_⟩
  · intro C _ _ g f x hf a
    have h : f = pt C x := point_ext_of_appTop V halg fun b => (hf b).trans (happ C x b).symm
    rw [h, hact C g _ rfl, happ, AlgHom.comp_apply]

/-- The coaction of an affine good quotient `V → Q` by the diagonalizable group with character
group `M`: it is coassociative and counital, its invariants are the functions on `Q`, and it
computes the functions at the translate `g • f` of a point `f`. -/
theorem exists_coaction_of_affineGoodQuotient (K : Type u) [Field K] (M : FGCommGrpCat.{u})
    (V Q : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine Q.left]
    [ModObj (groupScheme K M).X V] (q : V ⟶ Q)
    (hinv : (γ[(groupScheme K M).X, V]).left ≫ q.left = (snd (groupScheme K M).X V).left ≫ q.left)
    (hgood : affineGoodQuotient (groupScheme K M).X V Q inferInstance q (by ext; exact hinv))
    [Algebra K Γ(V.left, ⊤)]
    (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom) :
    ∃ θ : Γ(V.left, ⊤) →ₐ[K] MonoidAlgebra K M ⊗[K] Γ(V.left, ⊤),
      (∀ (C : Type u) [CommRing C] [Algebra K C] (χ₁ χ₂ : M →* C)
        (x : Γ(V.left, ⊤) →ₐ[K] C) (a : Γ(V.left, ⊤)),
        Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M (χ₁ * χ₂)) x (θ a) =
          Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₁)
            ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M χ₂) x).comp θ) (θ a)) ∧
      (∀ a, Algebra.TensorProduct.productMap (MonoidAlgebra.lift K Γ(V.left, ⊤) M 1)
        (AlgHom.id K Γ(V.left, ⊤)) (θ a) = a) ∧
      (∀ a, θ a = 1 ⊗ₜ a ↔ ∃ t, q.left.appTop t = a) ∧
      ∀ (C : Type u) [CommRing C] [Algebra K C]
        (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X)
        (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V)
        (x : Γ(V.left, ⊤) →ₐ[K] C),
        (∀ a, f.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv (x a)) →
        ∀ a, (g • f).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
          (Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M
            ((Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g))) x (θ a)) := by
  obtain ⟨θ, h₁, h₂, h₃, h₄⟩ := exists_coaction_of_isAffine K M V halg
  have happLE : ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) (le : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤),
      f.appLE ⊤ ⊤ le = f.appTop := fun X Y f _ => by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  refine ⟨θ, h₁, h₂, fun a => (h₃ a).trans ⟨fun h => ?_, ?_⟩, h₄⟩
  · refine (affineGoodQuotient_sectionwise (groupScheme K M).X V Q q hinv hgood ⊤).2 a ?_
    exact h.trans (ConcreteCategory.congr_hom (happLE _ _ (snd (groupScheme K M).X V).left
      (fun _ _ => trivial)) a).symm
  · rintro ⟨t, rfl⟩
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hinv]

end HodgeAtoms
