module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The evaluation chart arrow on `Uⱼ` is, under `Scheme.Modules.overEquiv`, the
row of maps `frame.inv ≫ freeHomEquiv.symm (ratioSec k)`, where `frame` is the
standard local frame of `O(-1)` on `Uⱼ` and `ratioSec k` is the ratio section
`xₖ/xⱼ` of the structure sheaf of `Uⱼ`. -/
theorem evaluationChartArrow_eq (j : Fin 6) :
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
    evaluationChartArrow j =
      E.functor.map (Sigma.desc fun k : Fin 6 =>
        frame.inv ≫ O_ov.freeHomEquiv.symm (fun _ : PUnit => ratioSec k)) := by
  intro P U E T O_ov frame ratioSec
  rfl

end
