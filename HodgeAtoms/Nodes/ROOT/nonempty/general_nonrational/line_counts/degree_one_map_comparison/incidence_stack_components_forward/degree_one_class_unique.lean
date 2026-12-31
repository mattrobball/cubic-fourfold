module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.cubic_smooth_hypersurface
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph
import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.Lefschetz
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Algebra.Group.ZMultiples
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Topology.Category.TopCat.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a smooth cubic fourfold `X` in `P^5(C)`, any two integral homology classes in degree two
whose Kronecker pairing with the complexified hyperplane class of `X` equals `1` are equal. -/
theorem degreeOneLineClassUnique
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    ∀ β β' : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over),
      degOne β → degOne β' → β = β' := by
  intro Y V i Ttop HQ HC P degOne β β' hβ hβ'
  let XS : SymplecticGeometry.SmoothProjectiveHypersurface 4 3 :=
    cubicSmoothHypersurface F hF hhom hSmooth
  have hSet : XS.carrier = TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    rw [cubicSmoothHypersurface_carrier F hF hhom hSmooth]
    ext L
    simp only [TauCeti.mem_complexProjectiveZeroLocus]
    constructor
    · intro h i v hv
      exact h () v hv
    · intro h i v hv
      exact h 0 v hv
  obtain ⟨eZ⟩ := zeroLocusComplexPointHomeomorph F hF hhom
  let eHomeo : XS.carrier ≃ₜ ComplexPoint Y := (Homeomorph.setCongr hSet).trans eZ
  let eTop : TopCat.of XS.carrier ≅ TopCat.of (ComplexPoint Y) := TopCat.isoOfHomeo eHomeo
  have hV : Module.finrank ℂ (Fin 6 → ℂ) = 5 + 1 := by norm_num [Module.finrank_fin_fun]
  let eP5Homeo : Projectivization ℂ (Fin 6 → ℂ) ≃ₜ TauCeti.ComplexProjectiveSpace 5 :=
    (Projectivization.complexProjectiveSpaceHomeomorph (V := Fin 6 → ℂ) (n := 5) hV).symm
  let eP5 : TopCat.of (Projectivization ℂ (Fin 6 → ℂ)) ≅
      TopCat.of (TauCeti.ComplexProjectiveSpace 5) := TopCat.isoOfHomeo eP5Homeo
  let H := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)
  have hIsoMap : IsIso (H.map (TopCat.ofHom (ContinuousMap.subtypeVal XS.carrier))) := by
    change IsIso (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (ContinuousMap.subtypeVal XS.carrier)))
    rw [TauCeti.singularHomologyFunctor_obj_map]
    exact XS.isIso_homologyMap_subtypeVal (d := 3) (by norm_num)
      (AddCommGrpCat.of ℤ) (k := 2) (by norm_num)
  let eSub : H.obj (TopCat.of XS.carrier) ≅
      H.obj (TopCat.of (Projectivization ℂ (Fin 6 → ℂ))) :=
    CategoryTheory.asIso (H.map (TopCat.ofHom (ContinuousMap.subtypeVal XS.carrier)))
  let eCP : H.obj (TopCat.of (TauCeti.ComplexProjectiveSpace 5)) ≅ AddCommGrpCat.of ℤ :=
    TauCeti.ComplexProjectiveSpace.singularHomologyIso (A := AddCommGrpCat)
      (R := AddCommGrpCat.of ℤ) (n := 5) (i := 1) (by norm_num)
  let eGZ : H.obj (TopCat.of (ComplexPoint Y)) ≅ AddCommGrpCat.of ℤ :=
    (H.mapIso eTop).symm ≪≫ eSub ≪≫ H.mapIso eP5 ≪≫ eCP
  let eInt : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y) ≃+ ℤ :=
    CategoryTheory.Iso.addCommGroupIsoToAddEquiv eGZ
  let pair :=
    ((Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom).toAddMonoidHom
  let f : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y) →+ ℂ :=
    pair.comp
      ((HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2).comp
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2).toAddMonoidHom)
  have hβ1 : f β = 1 := by
    simpa [degOne, f, pair, AddMonoidHom.comp_apply] using hβ
  have hβ1' : f β' = 1 := by
    simpa [degOne, f, pair, AddMonoidHom.comp_apply] using hβ'
  have hf : Function.Injective f :=
    AddMonoidHom.injective_of_addEquiv_int f eInt (z₀ := β)
      (by
        rw [hβ1]
        exact IsAddTorsionFree.zsmul_left_injective (by norm_num : (1 : ℂ) ≠ 0))
  exact hf (hβ1.trans hβ1'.symm)

end HodgeAtoms
