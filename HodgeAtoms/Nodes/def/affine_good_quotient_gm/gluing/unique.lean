module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.affine_invariant_map
import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.orbit_space_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient

/-!
# Uniqueness of affine good quotients by the multiplicative group
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- The pullback of a function along a morphism that coequalizes two morphisms has equal pullbacks
along these. -/
private theorem app_eq_appLE_of_comp_eq {P V N : Scheme.{u}} (a b : P ⟶ V) (p : V ⟶ N)
    (h : a ≫ p = b ≫ p) (O : N.Opens) (hle : a ⁻¹ᵁ p ⁻¹ᵁ O ≤ b ⁻¹ᵁ p ⁻¹ᵁ O) (x : Γ(N, O)) :
    a.app (p ⁻¹ᵁ O) (p.app O x) = b.appLE (p ⁻¹ᵁ O) (a ⁻¹ᵁ p ⁻¹ᵁ O) hle (p.app O x) := by
  rw [Scheme.Hom.app_eq_appLE a, Scheme.Hom.app_eq_appLE p, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [h]

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- The target of an affine good quotient of an affine scheme is affine. -/
private theorem isAffine_of_affineGoodQuotient (V N : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] [LocallyOfFiniteType V.hom] [LocallyOfFiniteType N.hom]
    (act : ModObj (multiplicativeGroupScheme K).X V) (p : V ⟶ N)
    (hp : act.smul ≫ p = snd (multiplicativeGroupScheme K).X V ≫ p)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X V N act p hp) :
    IsAffine N.left := by
  have hsec := affineGoodQuotient_sectionwise _ V N p (congrArg Over.Hom.left hp) hgood ⊤
  exact isAffine_of_orbitSpace K V N p hp hgood.2.1.surj hsec.1 fun a ha => hsec.2 a (ha.trans
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (snd (multiplicativeGroupScheme K).X V).left
      (U := ⊤)) a).symm)

/-- A morphism between two affine good quotients of the same scheme that is compatible with the
quotient morphisms is an isomorphism. -/
theorem isIso_of_affineGoodQuotient_comp (V N Q : Over (Spec (CommRingCat.of K)))
    [LocallyOfFiniteType V.hom] [LocallyOfFiniteType N.hom]
    (act : ModObj (multiplicativeGroupScheme K).X V) (p : V ⟶ N)
    (hp : act.smul ≫ p = snd (multiplicativeGroupScheme K).X V ≫ p)
    (hN : affineGoodQuotient (multiplicativeGroupScheme K).X V N act p hp) (r : N ⟶ Q)
    (hpr : act.smul ≫ p ≫ r = snd (multiplicativeGroupScheme K).X V ≫ p ≫ r)
    (hQ : affineGoodQuotient (multiplicativeGroupScheme K).X V Q act (p ≫ r) hpr) : IsIso r := by
  have hpaff : IsAffineHom (p ≫ r).left := hQ.1
  have hpre : ∀ A : Q.left.Opens, IsAffineOpen A → IsAffineOpen (r.left ⁻¹ᵁ A) := by
    intro A hA
    obtain ⟨act', iY, iN, p', hp', hiY, hiN, hmod, hcomp, hleft, -⟩ :=
      modObjRestrict_openPreimage (multiplicativeGroupScheme K).X V N act p hp (r.left ⁻¹ᵁ A)
    have hgood' := affineGoodQuotient_restrict_open (multiplicativeGroupScheme K).X V N act p hp hN
      (r.left ⁻¹ᵁ A) act' iY hiY iN hiN p' hp' hmod hcomp hleft
    have h1 : IsAffine (Over.mk ((p.left ⁻¹ᵁ r.left ⁻¹ᵁ A).ι ≫ V.hom)).left :=
      hA.preimage (p ≫ r).left
    have h2 : LocallyOfFiniteType (Over.mk ((p.left ⁻¹ᵁ r.left ⁻¹ᵁ A).ι ≫ V.hom)).hom :=
      inferInstanceAs (LocallyOfFiniteType ((p.left ⁻¹ᵁ r.left ⁻¹ᵁ A).ι ≫ V.hom))
    have h3 : LocallyOfFiniteType (Over.mk ((r.left ⁻¹ᵁ A).ι ≫ N.hom)).hom :=
      inferInstanceAs (LocallyOfFiniteType ((r.left ⁻¹ᵁ A).ι ≫ N.hom))
    exact isAffine_of_affineGoodQuotient K _ _ act' p' hp' hgood'
  have hraff : IsAffineHom r.left := ⟨fun A hA => hpre A hA⟩
  have hinvp := congrArg Over.Hom.left hp
  have hinvq := congrArg Over.Hom.left hpr
  have happ : ∀ (A : Q.left.Opens) (x : Γ(Q.left, A)),
      (p ≫ r).left.app A x = p.left.app (r.left ⁻¹ᵁ A) (r.left.app A x) := fun A x =>
    ConcreteCategory.congr_hom (Scheme.Hom.comp_app p.left r.left A) x
  have hbij : ∀ A : Q.left.Opens, Function.Bijective (r.left.app A) := by
    intro A
    have h1 := affineGoodQuotient_sectionwise _ V N p hinvp hN (r.left ⁻¹ᵁ A)
    have h2 := affineGoodQuotient_sectionwise _ V Q (p ≫ r) hinvq hQ A
    refine ⟨fun x y hxy => h2.1 ?_, fun x => ?_⟩
    · rw [happ, happ, hxy]
    · obtain ⟨y, hy⟩ := h2.2 (p.left.app (r.left ⁻¹ᵁ A) x)
        (app_eq_appLE_of_comp_eq _ _ p.left hinvp (r.left ⁻¹ᵁ A) _ x)
      exact ⟨y, h1.1 ((happ A y).symm.trans hy)⟩
  have hiso : IsIso r.left := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := .isomorphisms Scheme)
      (fun A : Q.left.affineOpens => A.1) (iSup_affineOpens_eq_top Q.left) fun A => ?_
    exact (isIso_morphismRestrict_iff_isIso_app r.left A.2).2
      ((ConcreteCategory.isIso_iff_bijective _).2 (hbij A.1))
  have : IsIso ((Over.forget _).map r) := hiso
  exact isIso_of_reflects_iso r (Over.forget _)

/-- Two affine good quotients of a scheme locally of finite type by the multiplicative group, with
separated targets, are isomorphic under the scheme. -/
theorem exists_iso_of_affineGoodQuotient (V Q₁ Q₂ : Over (Spec (CommRingCat.of K)))
    [LocallyOfFiniteType V.hom] [IsSeparated Q₁.hom] [IsSeparated Q₂.hom]
    (act : ModObj (multiplicativeGroupScheme K).X V) (q₁ : V ⟶ Q₁) (q₂ : V ⟶ Q₂)
    (hq₁ : act.smul ≫ q₁ = snd (multiplicativeGroupScheme K).X V ≫ q₁)
    (hq₂ : act.smul ≫ q₂ = snd (multiplicativeGroupScheme K).X V ≫ q₂)
    (hgood₁ : affineGoodQuotient (multiplicativeGroupScheme K).X V Q₁ act q₁ hq₁)
    (hgood₂ : affineGoodQuotient (multiplicativeGroupScheme K).X V Q₂ act q₂ hq₂) :
    ∃ e : Q₁ ≅ Q₂, q₁ ≫ e.hom = q₂ := by
  have hfst : IsSeparated (fst Q₁ Q₂).left :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_overTensor Q₁ Q₂).flip
      inferInstance
  have hT : IsSeparated (Q₁ ⊗ Q₂).hom := by
    rw [← Over.w (fst Q₁ Q₂)]
    infer_instance
  have haff : IsAffineHom (lift q₁ q₂).left := by
    have : IsAffineHom ((lift q₁ q₂).left ≫ (fst Q₁ Q₂).left) := by
      rw [← Over.comp_left, lift_fst]
      exact hgood₁.1
    exact IsAffineHom.of_comp _ (fst Q₁ Q₂).left
  have hinv : act.smul ≫ lift q₁ q₂ = snd (multiplicativeGroupScheme K).X V ≫ lift q₁ q₂ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, hq₁]
    · rw [Category.assoc, Category.assoc, lift_snd, hq₂]
  obtain ⟨N, p, hp, r, hgood, hpr, hNft⟩ :=
    exists_affineGoodQuotient_of_isAffineHom K V (Q₁ ⊗ Q₂) (lift q₁ q₂) hinv
  have h₁ : p ≫ r ≫ fst Q₁ Q₂ = q₁ := by rw [← Category.assoc, hpr, lift_fst]
  have h₂ : p ≫ r ≫ snd Q₁ Q₂ = q₂ := by rw [← Category.assoc, hpr, lift_snd]
  subst h₁ h₂
  have i₁ := isIso_of_affineGoodQuotient_comp K V N Q₁ act p hp hgood _ hq₁ hgood₁
  have i₂ := isIso_of_affineGoodQuotient_comp K V N Q₂ act p hp hgood _ hq₂ hgood₂
  refine ⟨(asIso (r ≫ fst Q₁ Q₂)).symm ≪≫ asIso (r ≫ snd Q₁ Q₂), ?_⟩
  change (p ≫ r ≫ fst Q₁ Q₂) ≫ inv (r ≫ fst Q₁ Q₂) ≫ r ≫ snd Q₁ Q₂ = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

end HodgeAtoms
