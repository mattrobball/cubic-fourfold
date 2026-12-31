module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.PullbackGenericFibrePushout

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Base change of modules along a cartesian square of schemes with affine corners, with the
four rings of functions replaced by isomorphic rings and the modules by semilinearly
isomorphic ones. -/
theorem isBaseChange_of_isPullback_semilinear
    {U X V Y : Scheme.{u}} {fst : U ⟶ V} {snd : U ⟶ X} {b : V ⟶ Y} {q : X ⟶ Y}
    [IsAffine X] [IsAffine V] [IsAffine Y] (h : IsPullback fst snd b q)
    {R R' S S' P₀ P₁ N₀ N₁ : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra S S']
    [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup N₀] [AddCommGroup N₁]
    [Module R P₀] [Module R P₁] [Module R' P₁] [IsScalarTower R R' P₁]
    [Module S N₀] [Module S N₁] [Module S' N₁] [IsScalarTower S S' N₁]
    (eR : Γ(Y, ⊤) ≃+* R) (eR' : Γ(V, ⊤) ≃+* R')
    (eS : Γ(X, ⊤) ≃+* S) (eS' : Γ(U, ⊤) ≃+* S')
    (hb : ∀ t, algebraMap R R' (eR t) = eR' (b.appTop t))
    (hs : ∀ t, algebraMap S S' (eS t) = eS' (snd.appTop t))
    (φ : R →+* S) (φ' : R' →+* S')
    (hφ : ∀ t, φ (eR t) = eS (q.appTop t))
    (hφ' : ∀ t, φ' (eR' t) = eS' (fst.appTop t))
    (p : P₀ →ₗ[R] P₁) (n : N₀ →ₗ[S] N₁) (hn : IsBaseChange S' n)
    (E₀ : P₀ ≃+ N₀) (hE₀ : ∀ (r : R) x, E₀ (r • x) = φ r • E₀ x)
    (E₁ : P₁ ≃+ N₁) (hE₁ : ∀ (r : R') x, E₁ (r • x) = φ' r • E₁ x)
    (hcomm : ∀ x, E₁ (p x) = n (E₀ x)) : IsBaseChange R' p := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R' S' := φ'.toAlgebra
  letI : Algebra R S' := ((algebraMap S S').comp φ).toAlgebra
  haveI : IsScalarTower R S S' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R R' S' := by
    refine .of_algebraMap_eq (fun r => ?_)
    obtain ⟨t, rfl⟩ := eR.surjective r
    change algebraMap S S' (φ (eR t)) = φ' (algebraMap R R' (eR t))
    rw [hφ, hs, hb, hφ']
    exact congrArg eS' (congrArg (fun k : U ⟶ Y => k.appTop t) h.w).symm
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := q.appTop.hom.toAlgebra
  letI : Algebra Γ(Y, ⊤) Γ(V, ⊤) := b.appTop.hom.toAlgebra
  letI : Algebra Γ(X, ⊤) Γ(U, ⊤) := snd.appTop.hom.toAlgebra
  letI : Algebra Γ(V, ⊤) Γ(U, ⊤) := fst.appTop.hom.toAlgebra
  letI : Algebra Γ(Y, ⊤) Γ(U, ⊤) := (snd ≫ q).appTop.hom.toAlgebra
  haveI : IsScalarTower Γ(Y, ⊤) Γ(X, ⊤) Γ(U, ⊤) :=
    .of_algebraMap_eq'
      (show (snd ≫ q).appTop.hom = snd.appTop.hom.comp q.appTop.hom by
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp])
  haveI : IsScalarTower Γ(Y, ⊤) Γ(V, ⊤) Γ(U, ⊤) :=
    .of_algebraMap_eq'
      (show (snd ≫ q).appTop.hom = fst.appTop.hom.comp b.appTop.hom by
        rw [← h.w, Scheme.Hom.comp_appTop, CommRingCat.hom_comp])
  have hΓ : Algebra.IsPushout Γ(Y, ⊤) Γ(X, ⊤) Γ(V, ⊤) Γ(U, ⊤) :=
    Stacks.AlgebraicGeometry.algebraIsPushout_appTop_of_isPullback h.flip
  haveI : Algebra.IsPushout R S R' S' :=
    isPushout_of_ringEquivs eR eS eR' eS' (fun a => hφ a) (fun a => hb a) (fun c => hs c)
      (fun c => hφ' c) hΓ
  exact isBaseChange_of_pushout_semilinear p n hn E₀ hE₀ E₁ hE₁ hcomm

end HodgeAtoms.Stack
