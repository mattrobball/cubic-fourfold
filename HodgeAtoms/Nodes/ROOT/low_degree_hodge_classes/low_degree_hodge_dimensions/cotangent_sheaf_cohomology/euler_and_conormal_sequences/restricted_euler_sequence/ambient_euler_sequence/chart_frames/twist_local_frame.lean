module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
-- Unfold the coordinate isomorphism only in the proof.
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On each standard chart of `Proj (ℂ[X₀,…,X₅])`, the restriction of the local-fraction
sheaf of degree `-1` is free of rank one, and its canonical free generator is `1 / Xⱼ`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.twist_local_frame"]
theorem twistLocalFrame :
    ∀ j : Fin 6,
      ∃ e : SheafOfModules.free
          (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).ringCatSheaf.over
            (AlgebraicGeometry.Proj.basicOpen
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j))) PUnit ≅
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (-1 : ℤ)).over
            (AlgebraicGeometry.Proj.basicOpen
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)),
        ∀ (x : AlgebraicGeometry.Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j))
            [hxPrime : Ideal.IsPrime x.1.asHomogeneousIdeal.toIdeal],
          (Scheme.Modules.trivializationGenerator
            (Proj.twistingSheaf
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (-1 : ℤ)) e).1 x =
            (Localization.mk 1 ⟨MvPolynomial.X j,
              (AlgebraicGeometry.Proj.mem_basicOpen _ _ _).mp x.2⟩ :
                Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  intro j
  let f : MvPolynomial (Fin 6) ℂ := MvPolynomial.X j
  have hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := by
    exact (MvPolynomial.mem_homogeneousSubmodule 1 f).2
      (MvPolynomial.isHomogeneous_X ℂ j)
  let U := AlgebraicGeometry.Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f
  let M := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (-1 : ℤ)
  let c := Proj.twistingSheaf.chartIso (-1 : ℤ) f hf U le_rfl
  let e : SheafOfModules.free (R :=
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).ringCatSheaf.over U) PUnit ≅
      M.over U :=
    TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ c
  refine ⟨e, ?_⟩
  intro x hxPrime
  have hcoord : Scheme.Modules.trivializationCoordinateIso M e = c.symm := by
    simp [Scheme.Modules.trivializationCoordinateIso, e]
  have hgen : Scheme.Modules.trivializationGenerator M e =
      Proj.twistingSheaf.chartGenerator (-1 : ℤ) f hf U le_rfl := by
    change (Scheme.Modules.trivializationCoordinateIso M e).inv.val.app
      (op (Over.mk (𝟙 U))) (1 : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ), U)) = _
    rw [hcoord]
    change c.hom.val.app (op (Over.mk (𝟙 U))) _ = _
    rw [Proj.twistingSheaf.chartIso_hom_app_apply]
    simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]; rfl
  change (Scheme.Modules.trivializationGenerator M e).1 x = _
  rw [hgen, Proj.twistingSheaf.chartGenerator_apply]
  simp [f]

end
