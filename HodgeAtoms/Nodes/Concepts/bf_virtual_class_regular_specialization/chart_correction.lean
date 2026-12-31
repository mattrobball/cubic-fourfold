module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_pushout
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_graded_point

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- Over an affine base change of an ordinary chart, lift the graded point
and its prescribed tangent correction simultaneously. -/
theorem regularSpecialization_chartCorrection
    {P P' U Q V C : Scheme.{0}} [IsAffine P'] [IsAffine Q] [IsAffine V]
    {A : CommRingCat.{0}} [Q.Over (Spec A)] [Smooth (Q ↘ Spec A)]
    {r : Q ⟶ P} [Flat r] {k : P' ⟶ P} {b : C ⟶ Q} {g : C ⟶ P'}
    {s : C ⟶ V} {a : V ⟶ Spec A}
    (sq : IsPullback b g r k) (change : IsPullback b s (Q ↘ Spec A) a)
    (z : U ⟶ Q) (y : U ⟶ P') (h : z ≫ r = y ≫ k)
    (J : Ideal Γ(P', ⊤)) (ν : J.AssociatedGraded →+* Γ(U, ⊤))
    (hν : ∀ x : Γ(P', ⊤), ν (algebraMap _ _ x) = y.appTop x) :
    letI : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
    letI := z.appTop.hom.toAlgebra
    letI : Algebra A Γ(U, ⊤) :=
      (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
    ∀ D : Derivation A Γ(Q, ⊤) Γ(U, ⊤),
    ∃ (L B : Type) (_ : CommRing L) (_ : CommRing B) (_ : Algebra L B)
      (_ : Algebra L Γ(U, ⊤)) (_ : Algebra B Γ(U, ⊤))
      (_ : IsScalarTower L B Γ(U, ⊤)) (_ : Algebra.Smooth L B)
      (K : Ideal B) (l : Γ(P', ⊤) →+* B) (hl : J ≤ K.comap l)
      (v : K.AssociatedGraded →ₐ[B] Γ(U, ⊤)) (D' : Derivation L B Γ(U, ⊤)),
      (∀ y, v (Ideal.AssociatedGraded.map l hl y) = ν y) ∧
      ∀ x : Γ(P, ⊤), D' (l (k.appTop x)) = D (r.appTop x) := by
  intro D
  have : IsAffine C := IsAffine.of_isPullback change
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) sq (show Flat r by infer_instance)
  have : Smooth s := MorphismProperty.of_isPullback (P := @Smooth) change (show Smooth (Q ↘ Spec A) by infer_instance)
  let u := sq.lift z y h
  have hu : u ≫ b = z := sq.lift_fst _ _ _
  have hg : u ≫ g = y := sq.lift_snd _ _ _
  let := s.appTop.hom.toAlgebra
  let := u.appTop.hom.toAlgebra
  let := (u.appTop.hom.comp s.appTop.hom).toAlgebra
  have tower : IsScalarTower Γ(V, ⊤) Γ(C, ⊤) Γ(U, ⊤) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have sm : Algebra.Smooth Γ(V, ⊤) Γ(C, ⊤) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp ‹Smooth s›)
  obtain ⟨D', hD⟩ := regularSpecialization_affineTangentChange change z u hu D
  let K := J.map g.appTop.hom
  have hl : J ≤ K.comap g.appTop.hom := Ideal.le_comap_map
  obtain ⟨v, hv⟩ := regularSpecialization_flatGradedPoint J K g.appTop.hom
    g.flat_appTop rfl hl ν (by
      intro x
      rw [hν, ← hg, Scheme.Hom.comp_appTop]
      rfl)
  refine ⟨Γ(V, ⊤), Γ(C, ⊤), _, _, _, _, _, tower, sm, K, g.appTop.hom, hl, v, D', hv, ?_⟩
  intro x
  refine Eq.trans ?_ (hD (r.appTop x))
  exact congrArg D' (ConcreteCategory.congr_hom
    (show k.appTop ≫ g.appTop = r.appTop ≫ b.appTop by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, sq.w]) x)

end HodgeAtoms.Stack
