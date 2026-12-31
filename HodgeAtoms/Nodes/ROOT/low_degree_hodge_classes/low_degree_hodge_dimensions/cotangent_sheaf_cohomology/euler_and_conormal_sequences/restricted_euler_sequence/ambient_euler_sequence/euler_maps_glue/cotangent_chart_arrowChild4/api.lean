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
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild3

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The cotangent chart arrow on `Uⱼ` is the column formula: transport along the
unit identification, then `eᵢ - uᵢⱼ eⱼ` in the chart frame `ℓⱼ`, where `uᵢⱼ`
is multiplication by the ratio section `xᵢ/xⱼ` on the structure sheaf of `Uⱼ`. -/
theorem cotangentChartLocalArrow_eq (j : Fin 6) :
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
    let ellOv : O_ov ≅ T.over U :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).symm ≪≫ frame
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
    let mulOver (k : Fin 6) : O_ov ⟶ O_ov := O_ov.unitHomEquiv.symm (ratioSec k)
    let uIso : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) ≅
        E.functor.obj O_ov := eqToIso (chartUnitEq j)
    cotangentChartLocalArrow j =
      Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        uIso.hom ≫
          (E.functor.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) i.1 -
          E.functor.map (mulOver i.1) ≫ E.functor.map ellOv.hom ≫
            Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) j) := by
  intro P U E T O_ov frame ellOv ratioSec mulOver uIso
  have hu : uIso.hom = eqToHom (chartUnitEq j) := rfl
  have hell : ellOv.hom =
      SheafOfModules.ιFree PUnit.unit ≫ frame.hom := by
    dsimp only [ellOv, Iso.trans_hom, Iso.symm_hom]
    rw [TauCeti.SheafOfModules.freePUnitIsoUnit_inv]
  apply Sigma.hom_ext; intro i
  dsimp only [cotangentChartLocalArrow, cotangentChartColumn, Sigma.ι_comp_desc]
  rw [hu, hell]

end
