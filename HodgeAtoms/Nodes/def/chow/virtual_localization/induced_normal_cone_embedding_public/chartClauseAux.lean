module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A canonical special-fibre inclusion maps the normal cone to the deformation space so that the
composed map to the base is the normal-cone projection. -/
theorem isCanonicalDeformationSpecialFibre_hsg {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : ((Over.mk i.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left))
    (h : IsCanonicalDeformationSpecialFibre i s) :
    s ≫ ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T) ↘ T)) =
      (Over.mk i.normalConeToBase).hom ≫ i := by
  have h0 := ((isCanonicalDeformationSpecialFibre_iff i s).1 h).1
  calc
    s ≫ ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T) ↘ T)) =
        (s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom) ≫
          (𝔸(PUnit.{u + 1}; T) ↘ T) := (Category.assoc _ _ _).symm
    _ = ((Over.mk i.normalConeToBase).hom ≫ i ≫
          AffineSpace.homOfVector (𝟙 T) (fun _ => 0)) ≫
          (𝔸(PUnit.{u + 1}; T) ↘ T) := by rw [h0]
    _ = ((Over.mk i.normalConeToBase).hom ≫ i) ≫
          (AffineSpace.homOfVector (𝟙 T) (fun _ => 0) ≫
            (𝔸(PUnit.{u + 1}; T) ↘ T)) := by
      simp only [Category.assoc]
    _ = ((Over.mk i.normalConeToBase).hom ≫ i) ≫ 𝟙 T := by
      rw [AffineSpace.homOfVector_over]
    _ = (Over.mk i.normalConeToBase).hom ≫ i := by simp

end HodgeAtoms.Stack
