module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_tangent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import StacksFrontier.RingTheory.PushoutTrace

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Extend a tangent vector with values in a test ring, given the
commuting square of base maps as homomorphisms of rings. -/
theorem regularSpecialization_tangentPushout
    {R A L B M : CommRingCat.{0}} (a : R ⟶ A) (l : R ⟶ L) (k : A ⟶ B) (s : L ⟶ B)
    (sq : IsPushout a l k s) (t : A ⟶ M) (v : B ⟶ M) (w : k ≫ v = t) :
    letI := a.hom.toAlgebra
    letI := t.hom.toAlgebra
    letI := (t.hom.comp a.hom).toAlgebra
    letI := s.hom.toAlgebra
    letI := v.hom.toAlgebra
    letI := (v.hom.comp s.hom).toAlgebra
    ∀ D : Derivation R A M, ∃ D' : Derivation L B M, ∀ x : A, D' (k x) = D x := by
  let := a.hom.toAlgebra
  let := t.hom.toAlgebra
  let := (t.hom.comp a.hom).toAlgebra
  let := s.hom.toAlgebra
  let := v.hom.toAlgebra
  let := (v.hom.comp s.hom).toAlgebra
  let := l.hom.toAlgebra
  let := k.hom.toAlgebra
  let := (l ≫ s).hom.toAlgebra
  have : IsScalarTower R A B := Stacks.CommRingCat.isScalarTower_K sq
  have : IsScalarTower R L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout R L A B := Stacks.CommRingCat.algebraIsPushout_of_isPushout sq
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L B M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_eq fun x =>
    ConcreteCategory.congr_hom w.symm x
  exact fun D => regularSpecialization_tangentBaseChange (L := L) (B := B) D

/-- The derivation of a test on an affine ambient scheme extends across
the pullback from an affine base, preserving the original values. -/
theorem regularSpecialization_affineTangentChange
    {R : CommRingCat.{0}} {Q V B T : Scheme.{0}} [IsAffine Q] [IsAffine V] [Q.Over (Spec R)]
    {k : B ⟶ Q} {s : B ⟶ V} {l : V ⟶ Spec R}
    (sq : IsPullback k s (Q ↘ Spec R) l) (t : T ⟶ Q) (v : T ⟶ B) (w : v ≫ k = t) :
    letI : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI := t.appTop.hom.toAlgebra
    letI : Algebra R Γ(T, ⊤) := (t.appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
    letI := s.appTop.hom.toAlgebra
    letI := v.appTop.hom.toAlgebra
    letI := (v.appTop.hom.comp s.appTop.hom).toAlgebra
    ∀ D : Derivation R Γ(Q, ⊤) Γ(T, ⊤),
      ∃ D' : Derivation Γ(V, ⊤) Γ(B, ⊤) Γ(T, ⊤), ∀ x : Γ(Q, ⊤), D' (k.appTop x) = D x := by
  have h : IsPushout ((Q.baseRingToStructurePresheaf R).app (op ⊤))
      ((Scheme.ΓSpecIso R).inv ≫ l.appTop) k.appTop s.appTop := by
    refine (isPushout_appTop_of_isPullback sq).of_iso (Scheme.ΓSpecIso R)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      change (Q ↘ Spec R).appTop ≫ (Iso.refl _).hom = (Scheme.ΓSpecIso R).hom ≫
        (Scheme.ΓSpecIso R).inv ≫ (Q ↘ Spec R).appLE ⊤ _ le_rfl
      rw [Iso.hom_inv_id_assoc,
        Iso.refl_hom, Category.comp_id]
      exact Scheme.Hom.app_eq_appLE _
    · simp
  exact regularSpecialization_tangentPushout _ _ _ _ h t.appTop v.appTop
    (by rw [← Scheme.Hom.comp_appTop, w])

end HodgeAtoms.Stack
