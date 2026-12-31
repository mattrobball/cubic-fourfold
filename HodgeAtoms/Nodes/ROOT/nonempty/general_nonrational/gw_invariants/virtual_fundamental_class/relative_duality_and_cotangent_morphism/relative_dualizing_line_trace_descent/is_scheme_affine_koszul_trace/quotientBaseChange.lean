module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section
open CategoryTheory
namespace HodgeAtoms
universe u

/-- The map of quotient rings, as a map of modules over the first ring. -/
noncomputable def quotientSpanRestrictLinear {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) :
    ModuleCat.of A (ULift.{u} (A ⧸ I)) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' (ULift.{u} (A' ⧸ I'))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' (ULift.{u} (A' ⧸ I'))))
    { toFun := fun x => ULift.up (Ideal.quotientMap I' φ hI x.down)
      map_add' := fun x y => by
        apply ULift.ext; exact map_add (Ideal.quotientMap I' φ hI) x.down y.down
      map_smul' := fun s x => by
        obtain ⟨x⟩ := x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply ULift.ext
        change Ideal.quotientMap I' φ hI (Ideal.Quotient.mk I (s * x)) =
          Ideal.Quotient.mk I' (φ s) * Ideal.quotientMap I' φ hI (Ideal.Quotient.mk I x)
        rw [map_mul, map_mul]; rfl }

/-- The comparison from the extension of scalars of a quotient ring to the quotient ring over the
second ring. -/
noncomputable def quotientSpanBaseChange {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of A (ULift.{u} (A ⧸ I))) ⟶
      ModuleCat.of A' (ULift.{u} (A' ⧸ I')) :=
  ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm (quotientSpanRestrictLinear φ I I' hI)

open TensorProduct in
/-- For the extended ideal the comparison of `quotientSpanBaseChange` is an isomorphism. -/
theorem quotientSpanBaseChange_isIso {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (h : I' = I.map φ) :
    IsIso (quotientSpanBaseChange φ I I' hI) := by
  let := φ.toAlgebra
  have key (a' : A') (x : A ⧸ I) :
      (quotientSpanBaseChange φ I I' hI).hom (a' ⊗ₜ[A] (ULift.up x)) =
        a' • ULift.up (Ideal.quotientMap I' φ hI x) := by
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · let g₀ : A' →ₗ[A'] A' ⊗[A] (ULift.{u} (A ⧸ I)) :=
      LinearMap.toSpanSingleton A' _ (1 ⊗ₜ[A] ULift.up 1)
    have hg : I' ≤ LinearMap.ker g₀ := by
      rw [h, Ideal.map_le_iff_le_comap]
      intro x hx
      change φ x • ((1 : A') ⊗ₜ[A] (ULift.up (1 : A ⧸ I))) = 0
      rw [TensorProduct.smul_tmul']
      have e1 : φ x • (1 : A') = x • (1 : A') := by
        rw [Algebra.smul_def]; rfl
      rw [e1, TensorProduct.smul_tmul]
      have : x • (ULift.up (1 : A ⧸ I)) = 0 := by
        apply ULift.ext
        change Ideal.Quotient.mk I (x * 1) = 0
        rw [mul_one]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [this, TensorProduct.tmul_zero]
    let g : (A' ⧸ I') →ₗ[A'] A' ⊗[A] (ULift.{u} (A ⧸ I)) := Submodule.liftQ I' g₀ hg
    apply Function.LeftInverse.injective (g := fun x => g x.down)
    intro z
    change A' ⊗[A] (ULift.{u} (A ⧸ I)) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      have e : (quotientSpanBaseChange φ I I' hI).hom (x + y) =
        (quotientSpanBaseChange φ I I' hI).hom x + (quotientSpanBaseChange φ I I' hI).hom y :=
        map_add _ _ _
      exact (congrArg (fun w => g (ULift.down w)) e).trans
        ((map_add g _ _).trans (congrArg₂ (· + ·) hx hy))
    | tmul a' x =>
      obtain ⟨x⟩ := x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine (congrArg (fun w => g (ULift.down w)) (key a' (Ideal.Quotient.mk I x))).trans ?_
      change (a' * φ x) • ((1 : A') ⊗ₜ[A] (ULift.up (1 : A ⧸ I))) = _
      rw [TensorProduct.smul_tmul']
      have e1 : (a' * φ x) • (1 : A') = x • a' := by
        rw [smul_eq_mul, mul_one, mul_comm]; exact (Algebra.smul_def x a').symm
      rw [e1, TensorProduct.smul_tmul]
      congr 1
      apply ULift.ext
      change Ideal.Quotient.mk I (x * 1) = _
      rw [mul_one]
  · rintro ⟨y⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨y ⊗ₜ[A] ULift.up 1, (key y 1).trans ?_⟩
    apply ULift.ext
    change Ideal.Quotient.mk I' y * Ideal.quotientMap I' φ hI 1 = _
    rw [map_one, mul_one]
end HodgeAtoms
