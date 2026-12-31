module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- The first homogeneous coordinate is homogeneous of degree one. -/
theorem plChartX0_mem : MvPolynomial.X (0 : Fin 2) ∈ 𝒜 1 := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X (R := ULift.{0} ℤ) (0 : Fin 2)

/-- The second homogeneous coordinate is homogeneous of degree one. -/
theorem plChartX1_mem : MvPolynomial.X (1 : Fin 2) ∈ 𝒜 1 := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X (R := ULift.{0} ℤ) (1 : Fin 2)

/-- The chart coordinate `s` in the localization. -/
theorem plChartTA_def :
    plChartTA = HomogeneousLocalization.Away.mk 𝒜 plChartX0_mem 1
      (MvPolynomial.X (1 : Fin 2)) plChartX1_mem := by rfl

/-- The chart coordinate `s` as a section is the image of `1 ⊗ s`. -/
theorem plChartS0_eq_plChartPsi :
    plChartS0 = plChartPsi (1 ⊗ₜ[ℤ] plChartTA) := by rfl

/-- The chart isomorphism to `ℂ ⊗ ℤ[X₀,X₁]₍₀₎` is compatible with the
inclusion of the localization into the tensor product and the projection to
`Proj`. -/
theorem plChartD0Iso_comp_includeRight :
    plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
        (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom) =
    (π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
      (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one).hom := by
  classical
  calc plChartD0Iso.hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)
      = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
          ((pullbackSpecIso ℤ ℂ
            (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).hom ≫
            Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)) :=
        (congrArg (· ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom))
          ((Iso.trans_hom plChartD0PullbackIso
              (plChartPullbackSpecIso ≪≫ pullbackSpecIso ℤ ℂ
                (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).trans
            (congrArg (plChartD0PullbackIso.hom ≫ ·)
              (Iso.trans_hom plChartPullbackSpecIso
                (pullbackSpecIso ℤ ℂ
                  (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))))))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (plChartD0PullbackIso.hom ≫ ·) (Category.assoc _ _ _)))
    _ = plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
            (Spec.map (CommRingCat.ofHom (algebraMap ℤ
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))))) :=
        congrArg (fun x => plChartD0PullbackIso.hom ≫ plChartPullbackSpecIso.hom ≫ x)
          (pullbackSpecIso_hom_snd ℤ ℂ
            (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))
    _ = plChartD0PullbackIso.hom ≫
          (pullback.snd (terminal.from S)
            ((Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι ≫ terminal.from (Proj 𝒜)) ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
              plChartX0_mem Nat.zero_lt_one).hom) :=
        congrArg (plChartD0PullbackIso.hom ≫ ·) (pullback.lift_snd _ _ _)
    _ = (π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).hom)
          (pullback.lift_snd _ _ _))

end HodgeAtoms
