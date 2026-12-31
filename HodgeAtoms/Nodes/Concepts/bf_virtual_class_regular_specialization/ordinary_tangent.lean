module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local

public section

namespace HodgeAtoms.Stack
open TensorProduct KaehlerDifferential

/-- Extend a tangent vector with values in a test module along a
pushout of rings. The values on the original ring remain unchanged. -/
theorem regularSpecialization_tangentBaseChange
    {k L A B M : Type*} [CommRing k] [CommRing L] [CommRing A] [CommRing B]
    [Algebra k L] [Algebra k A] [Algebra k B] [Algebra A B] [Algebra L B]
    [IsScalarTower k A B] [IsScalarTower k L B] [Algebra.IsPushout k L A B]
    [AddCommGroup M] [Module k M] [Module A M] [Module L M] [Module B M]
    [IsScalarTower k A M] [IsScalarTower A B M] [IsScalarTower L B M]
    (δ : Derivation k A M) :
    ∃ δ' : Derivation L B M, ∀ a : A, δ' (algebraMap A B a) = δ a := by
  let ℓ : B ⊗[A] Ω[A⁄k] →ₗ[B] M := δ.liftKaehlerDifferential.liftBaseChange B
  refine ⟨linearMapEquivDerivation L B (ℓ ∘ₗ (tensorKaehlerEquiv k L A B).symm.toLinearMap),
    fun a => ?_⟩
  change ℓ ((tensorKaehlerEquiv k L A B).symm (D L B (algebraMap A B a))) = δ a
  have h : (tensorKaehlerEquiv k L A B).symm (D L B (algebraMap A B a)) = 1 ⊗ₜ D k A a := by
    rw [LinearEquiv.symm_apply_eq, tensorKaehlerEquiv_tmul_D, one_smul]
  rw [h]
  simp [ℓ, LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D]

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A linear functional on the ambient cotangent module along a test
point induces a derivation with the prescribed conormal values. -/
theorem regularSpecialization_ordinaryTangent
    (R : CommRingCat.{0}) {Z Q T : Scheme.{0}} [Q.Over (Spec R)]
    (j : Z ⟶ Q) [IsClosedImmersion j] (f : T ⟶ Z)
    (t : Γ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), ⊤) →ₛₗ[f.appTop.hom] Γ(T, ⊤)) :
    letI : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Algebra Γ(Q, ⊤) Γ(T, ⊤) := (f ≫ j).appTop.hom.toAlgebra
    letI : Algebra R Γ(T, ⊤) :=
      ((f ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
    let d := (existsOrdinaryConormalDifferential (R := R) j).exists.choose
    ∃ D : Derivation R Γ(Q, ⊤) Γ(T, ⊤), ∀ x : Γ(j.ker.sheaf, ⊤),
      D (j.ker.sheafι.app ⊤ x) = t (Scheme.Modules.Hom.app d ⊤
        (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ x))) := by
  intro d
  let _ : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let _ : Algebra Γ(Q, ⊤) Γ(T, ⊤) := (f ≫ j).appTop.hom.toAlgebra
  let _ : Algebra R Γ(T, ⊤) :=
      ((f ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
  let pull : Γ(Q.relativeDifferentials R, ⊤) →ₛₗ[j.appTop.hom]
      Γ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), ⊤) :=
    j.pullbackSections (Q.relativeDifferentials R) ⊤
  let δ := Q.universalDerivation R
  let u := fun a : Γ(Q, ⊤) => t (pull (δ.d (X := op ⊤) a))
  have add (x y : Γ(Q.relativeDifferentials R, ⊤)) : t (pull (x + y)) = t (pull x) + t (pull y) :=
    (congrArg t (pull.map_add x y)).trans (t.map_add _ _)
  have mul (a : Γ(Q, ⊤)) (x : Γ(Q.relativeDifferentials R, ⊤)) :
      t (pull (a • x)) = (f ≫ j).appTop a * t (pull x) := by
    rw [Scheme.Hom.comp_appTop]
    exact (congrArg t (pull.map_smulₛₗ a x)).trans (t.map_smulₛₗ _ _)
  have hm (a b : Γ(Q, ⊤)) :
      u (a * b) = (f ≫ j).appTop a * u b + (f ≫ j).appTop b * u a :=
    (congrArg (fun x => t (pull x)) (δ.d_mul (X := op ⊤) a b)).trans
      ((add _ _).trans (congrArg₂ (· + ·) (mul a _) (mul b _)))
  have hz (r : R) : u ((Q.baseRingToStructurePresheaf R).app (op ⊤) r) = 0 :=
    (congrArg (fun x => t (pull x)) (δ.d_app (X := op ⊤) r)).trans
      ((congrArg t pull.map_zero).trans t.map_zero)
  let D : Derivation R Γ(Q, ⊤) Γ(T, ⊤) := Derivation.mk'
    { toFun := u
      map_add' := fun a b => (congrArg (fun x => t (pull x)) (map_add (δ.d (X := op ⊤)) a b)).trans (add _ _)
      map_smul' := fun r a => by
        rw [Algebra.smul_def, hm]
        erw [hz r]
        rw [mul_zero, add_zero]
        rfl } hm
  refine ⟨D, fun x => ?_⟩
  exact congrArg t (ordinaryConormalDifferential_app_pullbackSections (R := R) j ⊤ x).symm

end HodgeAtoms.Stack
