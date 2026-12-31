module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.Pushout.SectionsTensorProduct
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

universe u

/-- A pushout square of rings identified by a tensor-product equivalence, with the
two factor maps as algebra structures, is an `Algebra.IsPushout`. -/
theorem masterAlgebraIsPushout_of_tensorEquiv {R A B D : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra A D] [Algebra B D] [Algebra R D]
    [IsScalarTower R A D] [IsScalarTower R B D]
    (e : D ≃+* B ⊗[R] A)
    (he1 : ∀ a : A, e (algebraMap A D a) = 1 ⊗ₜ[R] a)
    (he2 : ∀ b : B, e (algebraMap B D b) = b ⊗ₜ[R] 1) :
    letI : Algebra A (B ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra B (B ⊗[R] A) := Algebra.TensorProduct.leftAlgebra
    Algebra.IsPushout R B A D := by
  letI : Algebra A (B ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra B (B ⊗[R] A) := Algebra.TensorProduct.leftAlgebra
  have h2 : ∀ b : B, e.symm (algebraMap B (B ⊗[R] A) b) = algebraMap B D b := by
    intro b
    show e.symm (b ⊗ₜ[R] 1) = algebraMap B D b
    rw [← he2 b, RingEquiv.symm_apply_apply]
  let eB : (B ⊗[R] A) ≃ₐ[B] D :=
    { e.symm with
      map_smul' := fun b x => by
        rw [Algebra.smul_def, Algebra.smul_def,
          show algebraMap B (B ⊗[R] A) b = b ⊗ₜ[R] 1 from rfl]
        show e.symm ((b ⊗ₜ[R] 1) * x) = algebraMap B D b * e.symm x
        rw [map_mul, ← he2 b, RingEquiv.symm_apply_apply] }
  refine Algebra.IsPushout.of_equiv eB ?_
  ext a
  show e.symm (algebraMap A (B ⊗[R] A) a) = algebraMap A D a
  show e.symm (1 ⊗ₜ[R] a) = algebraMap A D a
  rw [← he1 a, RingEquiv.symm_apply_apply]

/-- Sections of the structure sheaf of an affine chart of a fibre product of schemes
over `Spec R` are the tensor product of the sections of the two charts, compatibly
with the two projections: a section pulled back from the first chart is `1 ⊗ x`,
and one pulled back from the second chart is `y ⊗ 1`. -/
theorem masterAffineSectionsTensorEquiv {R : Type u} [CommRing R]
    {X Y P : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [Y.Over (Spec (CommRingCat.of R))]
    {a : P ⟶ X} {b : P ⟶ Y}
    (hp : IsPullback a b (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R)))
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    {Q : P.Opens} (hQ : Q = a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ V) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom.toAlgebra
    letI : Algebra R Γ(Y, V) :=
      ((Y.baseRingToStructurePresheaf R).app (Opposite.op V)).hom.toAlgebra
    ∃ e : Γ(P, Q) ≃+* Γ(Y, V) ⊗[R] Γ(X, U),
      (∀ x : Γ(X, U), e ((a.appLE U Q (hQ.le.trans inf_le_left)).hom x) = 1 ⊗ₜ[R] x) ∧
      ∀ y : Γ(Y, V), e ((b.appLE V Q (hQ.le.trans inf_le_right)).hom y) = y ⊗ₜ[R] 1 := by
  letI : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom.toAlgebra
  letI : Algebra R Γ(Y, V) :=
    ((Y.baseRingToStructurePresheaf R).app (Opposite.op V)).hom.toAlgebra
  have hB : ∀ x : Γ(Spec (CommRingCat.of R), ⊤),
      (RingEquiv.refl Γ(X, U))
          (((X ↘ Spec (CommRingCat.of R)).appLE ⊤ U le_top).hom x) =
        algebraMap R Γ(X, U)
          ((Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv x) := by
    intro x
    simp only [RingEquiv.refl_apply]
    rw [RingHom.algebraMap_toAlgebra,
      AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_eq_appLE R X U]
    simp [CategoryTheory.Iso.commRingCatIsoToRingEquiv]
  have hD : ∀ x : Γ(Spec (CommRingCat.of R), ⊤),
      (RingEquiv.refl Γ(Y, V))
          (((Y ↘ Spec (CommRingCat.of R)).appLE ⊤ V le_top).hom x) =
        algebraMap R Γ(Y, V)
          ((Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv x) := by
    intro x
    simp only [RingEquiv.refl_apply]
    rw [RingHom.algebraMap_toAlgebra,
      AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_app_eq_appLE R Y V]
    simp [CategoryTheory.Iso.commRingCatIsoToRingEquiv]
  refine ⟨Stacks.AlgebraicGeometry.sectionsTensorEquiv hp le_top le_top hQ
    (isAffineOpen_top _) hV hU
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
    (RingEquiv.refl Γ(Y, V)) (RingEquiv.refl Γ(X, U)) hD hB, ?_, ?_⟩
  · intro x
    have h := Stacks.AlgebraicGeometry.sectionsTensorEquiv_appLE_left hp le_top le_top hQ
      (isAffineOpen_top _) hV hU
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
      (RingEquiv.refl Γ(Y, V)) (RingEquiv.refl Γ(X, U)) hD hB x
    simp only [RingEquiv.refl_apply, AlgHom.toRingHom_eq_coe] at h
    exact h
  · intro y
    have h := Stacks.AlgebraicGeometry.sectionsTensorEquiv_appLE_right hp le_top le_top hQ
      (isAffineOpen_top _) hV hU
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
      (RingEquiv.refl Γ(Y, V)) (RingEquiv.refl Γ(X, U)) hD hB y
    simp only [RingEquiv.refl_apply, Algebra.TensorProduct.includeLeftRingHom_apply] at h
    exact h

end HodgeAtoms
