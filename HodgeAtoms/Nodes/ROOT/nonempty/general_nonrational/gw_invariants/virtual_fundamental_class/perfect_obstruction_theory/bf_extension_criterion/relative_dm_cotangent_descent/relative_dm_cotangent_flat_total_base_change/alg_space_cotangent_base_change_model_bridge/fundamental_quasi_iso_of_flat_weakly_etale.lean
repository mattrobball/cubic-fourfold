module

public import StacksFrontier.Cotangent.BaseChangeQuasiIso
public import StacksFrontier.Cotangent.Triangle.DisplayMorphisms
public import Mathlib.RingTheory.Etale.Weakly
import StacksFrontier.Cotangent.Spaces.FibreProductTorIndependent
import StacksFrontier.Cotangent.EtaleVanishing
import StacksFrontier.Cotangent.TensorProduct

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.CommAlgCat
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard in
/-- Let `R → A`, `R → B`, `A → C`, `B → C` be a commutative square of rings with `A` flat over
`R`, and let `φ : A ⊗_R B → C` be the induced map, assumed weakly étale. Then the algebraic
fundamental composite `L_{B/R} ⊗_B C ⟶ L_{C/R} ⟶ L_{C/A}` is a quasi-isomorphism
(Stacks 09DL with Tor independence from flatness). -/
theorem quasiIso_fundamentalComplexMap_of_flat_weaklyEtale
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Module.Flat R A]
    (φ : A ⊗[R] B →+* C)
    (hW : @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra)
    (hAC : ∀ a, φ (a ⊗ₜ[R] 1) = algebraMap A C a)
    (hBC : ∀ b, φ (1 ⊗ₜ[R] b) = algebraMap B C b) :
    QuasiIso
      (cotangentExtendScalarsComplexMap (A := R) (A' := R)
          (B := CommAlgCat.of R B) (B' := CommAlgCat.of R C)
          (IsScalarTower.toAlgHom R B C) ≫
        cotangentComplexBaseRingMap R A C) := by
  have hTor : Stacks.RingTheory.TorIndependence.TorIndependent R A B :=
    torIndependent_of_flat R A B
  obtain ⟨EC, b', e', hC⟩ := Pretriangulated.distinguished_cocone_triangle
    (fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C)
  have hZero : IsZero EC :=
    isZero_cone_fundamentalMor_of_ringEquiv_of_torIndependent φ hW
      (RingEquiv.refl R) (RingEquiv.refl A) (RingEquiv.refl B) (RingEquiv.refl C)
      (fun _ => rfl) (fun _ => rfl) (fun a => (hAC a).symm) (fun b => (hBC b).symm) hTor hC
  have hFundIso : IsIso (fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C) :=
    (Triangle.isZero₃_iff_isIso₁ _ hC).1 hZero
  let φm := cotangentExtendScalarsComplexMap (A := R) (A' := R)
      (B := CommAlgCat.of R B) (B' := CommAlgCat.of R C)
      (IsScalarTower.toAlgHom R B C) ≫
    cotangentComplexBaseRingMap R A C
  have hQiso : IsIso (DerivedCategory.Q.map φm) := by
    have hcomp : fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C =
        (cotangentComplexDerivedBaseChangeTermwiseIso R (CommAlgCat.of R B) C).hom ≫
          DerivedCategory.Q.map φm := by
      simp only [fundamentalMor₁, fundamentalMor₂, φm, Category.assoc]
      exact congrArg
        ((cotangentComplexDerivedBaseChangeTermwiseIso R (CommAlgCat.of R B) C).hom ≫ ·)
        (DerivedCategory.Q.map_comp
          (cotangentExtendScalarsComplexMap (A := R) (A' := R)
            (B := CommAlgCat.of R B) (B' := CommAlgCat.of R C)
            (IsScalarTower.toAlgHom R B C))
          (cotangentComplexBaseRingMap R A C)).symm
    rw [hcomp] at hFundIso
    exact IsIso.of_isIso_comp_left
      (cotangentComplexDerivedBaseChangeTermwiseIso R (CommAlgCat.of R B) C).hom
      (DerivedCategory.Q.map φm)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hHi : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) i).map
      (DerivedCategory.Q.map φm)) := inferInstance
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) i) φm).mp
    hHi

end HodgeAtoms.Stack
