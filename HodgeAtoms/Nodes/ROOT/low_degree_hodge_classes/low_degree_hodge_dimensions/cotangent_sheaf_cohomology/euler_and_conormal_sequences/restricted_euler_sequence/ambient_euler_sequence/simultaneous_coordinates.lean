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
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.cotangent_chart_desc
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow.api

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

namespace HodgeAtoms

/-- Simultaneous coordinates for the evaluation and cotangent chart arrows
on one standard open `Uⱼ`: there are an identification `ellOv` of the
structure sheaf over `Uⱼ` with the twisting sheaf over `Uⱼ`, a unit
identification `uIso`, and endomorphisms `m k` of the structure sheaf over
`Uⱼ` with `m j = 𝟙`, such that the evaluation chart arrow is the row
`E.map (Sigma.desc fun k => ellOv.inv ≫ m k)` and the cotangent chart arrow
is the column `Sigma.desc` of `cotangentChartDescBridge` for these same
witnesses. -/
theorem evaluationCotangentChartCoordinates (j : Fin 6) :
    let P : Scheme := Proj A
    let U : P.Opens := Proj.basicOpen A (MvPolynomial.X j)
    let E := Scheme.Modules.overEquiv U
    let T : P.Modules := Proj.twistingSheaf A (-1 : ℤ)
    let O_ov := SheafOfModules.unit (P.ringCatSheaf.over U)
    ∃ (ellOv : O_ov ≅ T.over U)
      (uIso : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) ≅
        E.functor.obj O_ov)
      (m : Fin 6 → (O_ov ⟶ O_ov)),
      m j = 𝟙 O_ov ∧
      evaluationChartArrow j =
        E.functor.map (Sigma.desc fun k : Fin 6 => ellOv.inv ≫ m k) ∧
      cotangentChartLocalArrow j =
        Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
          uIso.hom ≫
            (E.functor.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) i.1 -
            E.functor.map (m i.1) ≫ E.functor.map ellOv.hom ≫
              Sigma.ι (fun _ : Fin 6 => E.functor.obj (T.over U)) j) := by
  intro P U E T O_ov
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
  let mulOver (k : Fin 6) : O_ov ⟶ O_ov := O_ov.unitHomEquiv.symm (ratioSec k)
  have hmul_j : mulOver j = 𝟙 O_ov := by
    have hsec_j : ratioSec j = O_ov.unitHomEquiv (𝟙 O_ov) := by
      apply PresheafOfModules.sections_ext; intro X
      change (P.ringCatSheaf.1.map (op X.unop.hom)).hom
        ((Proj.awayToSection A (MvPolynomial.X j)).hom (if _ : j = j then 1 else _)) = 1
      simp
    dsimp only [mulOver]; rw [hsec_j, Equiv.symm_apply_apply]
  let uIso : (SheafOfModules.unit (U : Scheme).ringCatSheaf : (U : Scheme).Modules) ≅
      E.functor.obj O_ov := eqToIso (chartUnitEq j)
  have hfree_mul : ∀ k : Fin 6,
      O_ov.freeHomEquiv.symm (fun _ : PUnit => ratioSec k) =
        (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).hom ≫ mulOver k := by
    intro k
    apply (cancel_epi (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).inv).mp
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      TauCeti.SheafOfModules.freePUnitIsoUnit_inv]
    apply O_ov.unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact congrFun (O_ov.freeHomEquiv.apply_symm_apply (fun _ : PUnit => ratioSec k)) PUnit.unit
  let ellOv : O_ov ≅ T.over U :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).symm ≪≫ frame
  have hEvalDesc : evaluationChartArrow j =
      E.functor.map (Sigma.desc fun k : Fin 6 =>
        frame.inv ≫ O_ov.freeHomEquiv.symm (fun _ : PUnit => ratioSec k)) :=
      evaluationChartArrow_eq j
  have hdesc : (Sigma.desc fun k : Fin 6 =>
        frame.inv ≫ O_ov.freeHomEquiv.symm (fun _ : PUnit => ratioSec k)) =
      Sigma.desc fun k : Fin 6 => ellOv.inv ≫ mulOver k :=
    congrArg Sigma.desc (funext fun k => by
      have hell : ellOv.inv = frame.inv ≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit (P.ringCatSheaf.over U)).hom := rfl
      rw [hell, Category.assoc, hfree_mul k])
  have hloc := cotangentChartDescBridge j ellOv uIso mulOver rfl rfl (fun _ => rfl)
  exact ⟨ellOv, uIso, mulOver, hmul_j,
    hEvalDesc.trans (congrArg E.functor.map hdesc), hloc⟩

end HodgeAtoms

end
