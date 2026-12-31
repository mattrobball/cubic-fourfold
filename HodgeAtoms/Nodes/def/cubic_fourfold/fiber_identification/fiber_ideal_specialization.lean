module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization"]
theorem «def.cubic_fourfold.fiber_identification.fiber_ideal_specialization»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b) :
    (let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
     let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
       (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
     let U := «def.parameter_space_of_cubics.universal_hypersurface»
     let iU : U.left ⟶ pullback PV.hom P5.hom := by
       unfold U «def.parameter_space_of_cubics.universal_hypersurface»
       exact Scheme.IdealSheafData.subschemeι _
     let g : P5.left ⟶ pullback PV.hom P5.hom :=
       ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).section_
     let iF := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
     (iU.ker).comap g = iF.ker) := by
  dsimp only
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun i : Fin 6 => ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (MvPolynomial.X i), Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩)
  · let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    have hadj : Algebra.adjoin (ℬ 0)
        (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin 6))) = ⊤ := by
      rw [eq_top_iff]
      intro p hp
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a =>
        exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C (Fin 6) a)⟩ : ℬ 0)
      | add p q hp hq => exact Subalgebra.add_mem _ hp hq
      | mul_X p n hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨n, rfl⟩)
    exact Proj.iSup_basicOpen_eq_top' ℬ (MvPolynomial.X (R := ℂ) (σ := Fin 6))
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X _ _⟩) hadj
  · intro i
    exact cubicFiber_coordinateChartIdeal F hF hhom b hb i

end
