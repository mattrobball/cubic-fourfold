module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The canonical evaluation morphism from six copies of the native local-fractions twist
on a standard Proj chart to its structure sheaf. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow"]
def evaluationChartArrow (j : Fin 6) :
    (Scheme.Modules.overEquiv
      (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
      (∐ fun (_ : Fin 6) =>
        (Proj.twistingSheaf A (-1 : ℤ)).over
          (Proj.basicOpen A (MvPolynomial.X j))) ⟶
      (Scheme.Modules.overEquiv
        (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
        (SheafOfModules.unit
          (((Proj A : Scheme).ringCatSheaf).over
            (Proj.basicOpen A (MvPolynomial.X j)))) := by
  let P : Scheme := Proj A
  let R := P.ringCatSheaf
  let U := Proj.basicOpen A (MvPolynomial.X j)
  let T := Proj.twistingSheaf A (-1 : ℤ)
  let M := SheafOfModules.unit (R.over U)
  let overEquiv := Scheme.Modules.overEquiv U
  let components : ∀ i : Fin 6, T.over U ⟶ M := fun i => by
    have hf : MvPolynomial.X j ∈ A 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
        (MvPolynomial.isHomogeneous_X _ j)
    let frame : SheafOfModules.free (R := R.over U) PUnit ≅ T.over U :=
      TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
        Proj.twistingSheaf.chartIso (-1 : ℤ) (MvPolynomial.X j) hf U le_rfl
    let awayRatio : HomogeneousLocalization.Away A (MvPolynomial.X j) :=
      if h : i = j then 1 else
        HomogeneousLocalization.Away.mk A
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X _ j))
          1 (MvPolynomial.X i)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).2
            (MvPolynomial.isHomogeneous_X _ i))
    let ratio : R.1.obj (op U) :=
      (Proj.awayToSection A (MvPolynomial.X j)).hom awayRatio
    let restrictedRatio : M.sections :=
      M.val.sectionsMk
        (fun X => (R.1.map (op X.unop.hom)).hom ratio)
        (by
          intro X Y f
          change ((R.1.map (op X.unop.hom) ≫ R.1.map (op f.unop.left)).hom ratio) = _
          rw [← Functor.map_comp]
          congr 1)
    let freeArrow : SheafOfModules.free (R := R.over U) PUnit ⟶ M :=
      M.freeHomEquiv.symm (fun _ : PUnit => restrictedRatio)
    exact frame.inv ≫ freeArrow
  -- Use the coproduct universal property directly, with the same chosen coproduct
  -- as the declaration type, rather than constructing it again via biproducts.
  let localArrow : (∐ fun (_ : Fin 6) => T.over U) ⟶ M :=
    Sigma.desc components
  exact overEquiv.functor.map localArrow

end
