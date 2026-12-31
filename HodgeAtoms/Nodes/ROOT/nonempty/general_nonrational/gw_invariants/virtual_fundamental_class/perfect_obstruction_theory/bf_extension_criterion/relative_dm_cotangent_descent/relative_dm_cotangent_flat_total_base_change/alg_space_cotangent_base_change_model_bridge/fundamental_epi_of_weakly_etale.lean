module

public import StacksFrontier.Cotangent.BaseChangeQuasiIso
public import StacksFrontier.Cotangent.Triangle.DisplayMorphisms
public import Mathlib.RingTheory.Etale.Weakly
import StacksFrontier.Cotangent.Spaces.FibreProductCornerCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.CommAlgCat
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard in
/-- Let `R → A`, `R → B`, `A → C`, `B → C` be a commutative square of rings and let
`φ : A ⊗_R B → C` be the induced map, assumed weakly étale. Then the algebraic fundamental composite
`L_{B/R} ⊗_B C ⟶ L_{C/R} ⟶ L_{C/A}` is an epimorphism on homology in every degree at least `-1`
(Stacks 09DM). No flatness is assumed. -/
theorem epi_homologyMap_fundamentalComplexMap_of_weaklyEtale
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C]
    (φ : A ⊗[R] B →+* C)
    (hW : @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra)
    (hAC : ∀ a, φ (a ⊗ₜ[R] 1) = algebraMap A C a)
    (hBC : ∀ b, φ (1 ⊗ₜ[R] b) = algebraMap B C b) (i : ℤ) (hi : -1 ≤ i) :
    Epi (HomologicalComplex.homologyMap
      (cotangentExtendScalarsComplexMap (A := R) (A' := R)
          (B := CommAlgCat.of R B) (B' := CommAlgCat.of R C)
          (IsScalarTower.toAlgHom R B C) ≫
        cotangentComplexBaseRingMap R A C) i) := by
  obtain ⟨EC, b', e', hC⟩ := Pretriangulated.distinguished_cocone_triangle
    (fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C)
  have hZero := (homology_cone_fundamentalMor_of_ringEquiv φ hW
      (RingEquiv.refl R) (RingEquiv.refl A) (RingEquiv.refl B) (RingEquiv.refl C)
      (fun _ => rfl) (fun _ => rfl) (fun a => (hAC a).symm) (fun b => (hBC b).symm) hC).1 i hi
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} C) i
  have hex := H.map_distinguished_exact _ hC
  have hFund : Epi (H.map (fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C)) :=
    hex.epi_f (hZero.eq_of_tgt _ _)
  let φm := cotangentExtendScalarsComplexMap (A := R) (A' := R)
      (B := CommAlgCat.of R B) (B' := CommAlgCat.of R C)
      (IsScalarTower.toAlgHom R B C) ≫
    cotangentComplexBaseRingMap R A C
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
  let ι := H.map (cotangentComplexDerivedBaseChangeTermwiseIso R (CommAlgCat.of R B) C).hom
  have hF : ι ≫ H.map (DerivedCategory.Q.map φm) =
      H.map (fundamentalMor₁.{u} R B C ≫ fundamentalMor₂.{u} R A C) := by
    rw [hcomp, Functor.map_comp]
  have hι : Epi (ι ≫ H.map (DerivedCategory.Q.map φm)) := hF ▸ hFund
  have hQ : Epi (H.map (DerivedCategory.Q.map φm)) :=
    epi_of_epi ι (H.map (DerivedCategory.Q.map φm))
  exact (epi_homologyFunctor_map_Q_iff φm i).mp hQ

end HodgeAtoms.Stack
