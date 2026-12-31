module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4.api

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

namespace HodgeAtoms

/-- Bridge: the cotangent chart arrow, written with arbitrary parameters
`ellOv`, `uIso` and `mulOver` that are identified with the standard chart
frame, the unit identification and multiplication by the ratio sections,
is the column `desc` with components
`uIso.hom ≫ (E.map ellOv.hom ≫ eᵢ - E.map (mulOver i) ≫ E.map ellOv.hom ≫ eⱼ)`.
This is `cotangentChartLocalArrow_eq` transported along the three
identifications, stated with the parameters explicit so that no defeq
through the chart definitions is needed at the use site. -/
theorem cotangentChartDescBridge (j : Fin 6) :
    let P : Scheme := Proj A
    let U : P.Opens := Proj.basicOpen A (MvPolynomial.X j)
    let E := Scheme.Modules.overEquiv U
    let T : P.Modules := Proj.twistingSheaf A (-1 : ℤ)
    let O_ov := SheafOfModules.unit (P.ringCatSheaf.over U)
    let frame : SheafOfModules.free (R := P.ringCatSheaf.over U) PUnit ≅ T.over U :=
      TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
        Proj.twistingSheaf.chartIso (-1 : ℤ) (MvPolynomial.X j)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) j)) U le_rfl
    let ratioSec (k : Fin 6) : O_ov.sections :=
      let awayRatio : HomogeneousLocalization.Away A (MvPolynomial.X j) :=
        if _ : k = j then 1 else
          HomogeneousLocalization.Away.mk A
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) j))
            1 (MvPolynomial.X k)
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) k))
      let ratio : P.ringCatSheaf.1.obj (op U) :=
        (Proj.awayToSection A (MvPolynomial.X j)).hom awayRatio
      O_ov.val.sectionsMk
        (fun X => (P.ringCatSheaf.1.map (op X.unop.hom)).hom ratio)
        (by
          intro X Y g
          change ((P.ringCatSheaf.1.map (op X.unop.hom) ≫ P.ringCatSheaf.1.map (op g.unop.left)).hom ratio) = _
          rw [← Functor.map_comp]; congr 1)
    ∀ (ellOv : O_ov ≅ T.over U)
      (uIso : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) ≅
        E.functor.obj O_ov)
      (mulOver : Fin 6 → (O_ov ⟶ O_ov)),
      ellOv = (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).symm ≪≫ frame →
      uIso = eqToIso (chartUnitEq j) →
      (∀ k : Fin 6, mulOver k = O_ov.unitHomEquiv.symm (ratioSec k)) →
      cotangentChartLocalArrow j =
        Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
          uIso.hom ≫
            (E.functor.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) i.1 -
            E.functor.map (mulOver i.1) ≫ E.functor.map ellOv.hom ≫
              Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) j) := by
  intro P U E T O_ov frame ratioSec ellOv uIso mulOver hEll hUiso hMul
  rw [cotangentChartLocalArrow_eq j]
  congr 1
  funext i
  rw [hEll, hUiso, hMul i.1]

end HodgeAtoms

end
