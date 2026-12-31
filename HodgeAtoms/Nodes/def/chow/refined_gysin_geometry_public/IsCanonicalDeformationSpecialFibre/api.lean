module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre

/-!
# The defining property of canonical special-fibre inclusions
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

universe u

/-- A map from the normal cone of `i` to the deformation space is a canonical special-fibre inclusion
exactly when it lies over the zero section and pulls `x · t⁻¹` back to the degree-one class of `x` on
every affine chart. -/
theorem isCanonicalDeformationSpecialFibre_iff {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : ((Over.mk i.normalConeToBase)).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left) :
    IsCanonicalDeformationSpecialFibre i s ↔
      let cGlue := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
      let dGlue := Scheme.AffineZariskiSite.relativeGluingData
        (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
      s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
          ((Over.mk i.normalConeToBase)).hom ≫ i ≫ AffineSpace.homOfVector (𝟙 T) (fun _ => 0) ∧
        ∀ (W : T.AffineZariskiSite) (Q : Scheme.{u})
          (q : Q ⟶ ((Over.mk i.normalConeToBase)).left)
          (χC : Q ⟶ Spec (CommRingCat.of (i.ker.ideal ⟨W.1, W.2⟩).AssociatedGraded))
          (χD : Q ⟶ Spec (CommRingCat.of (extendedReesAlgebra (i.ker.ideal ⟨W.1, W.2⟩)))),
          q ≫ HodgeAtoms.normalConeAmbientComparison i = χC ≫ cGlue.cover.f W →
          q ≫ s = χD ≫ dGlue.cover.f W →
          ∀ x : ↥(i.ker.ideal ⟨W.1, W.2⟩ ^ 1),
            let xtInv : extendedReesAlgebra (i.ker.ideal ⟨W.1, W.2⟩) :=
              ⟨AddMonoidAlgebra.single (-1) x.1, fun m => by
                rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                split_ifs with hm
                · subst hm; simpa using x.2
                · exact Ideal.zero_mem _⟩
            χD.appTop ((Scheme.ΓSpecIso _).inv xtInv) =
              χC.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) :=
  Iff.rfl

end HodgeAtoms.Stack
