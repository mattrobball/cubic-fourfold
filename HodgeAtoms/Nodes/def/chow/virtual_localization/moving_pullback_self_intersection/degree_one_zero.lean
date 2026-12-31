module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api
import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.saturation_flat

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

universe u

/-- On the special fibre of the saturated closure of a subscheme of the centre, every
degree-one coordinate vanishes, including on nonreduced test schemes. -/
theorem degreeOne_zero_of_saturated_chart {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : ((Over.mk i.normalConeToBase)).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (W : T.AffineZariskiSite) (Q : Scheme.{u})
    (q : Q ⟶ ((Over.mk i.normalConeToBase)).left)
    (χC : Q ⟶ Spec (CommRingCat.of (i.ker.ideal ⟨W.1, W.2⟩).AssociatedGraded))
    (χD : Q ⟶ Spec (CommRingCat.of (extendedReesAlgebra (i.ker.ideal ⟨W.1, W.2⟩))))
    (hc : q ≫ HodgeAtoms.normalConeAmbientComparison i = χC ≫
      (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (hd : q ≫ s = χD ≫ (Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f W)
    (K : Ideal Γ(T, W.1)) (hle : i.ker.ideal ⟨W.1, W.2⟩ ≤ K)
    (hvan : let J := i.ker.ideal ⟨W.1, W.2⟩
      ∀ z : extendedReesAlgebra J, z ∈ (⨆ n : ℕ,
        (Ideal.map (algebraMap Γ(T, W.1) (extendedReesAlgebra J)) K).colon
          {extendedReesAlgebra.param J ^ n}) →
        χD.appTop ((Scheme.ΓSpecIso _).inv z) = 0)
    (x : ↥(i.ker.ideal ⟨W.1, W.2⟩ ^ 1)) :
    χC.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) = 0 := by
  have he := ((isCanonicalDeformationSpecialFibre_iff i s).mp hs).2 W Q q χC χD hc hd x
  refine he.symm.trans (hvan _ ?_)
  apply mem_saturation_of_coeff_mem
  intro m
  change (AddMonoidAlgebra.single (-1 : ℤ) x.1).coeff m ∈ K
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact hle (by simpa only [pow_one] using x.property)
  · exact K.zero_mem

end HodgeAtoms.Stack
