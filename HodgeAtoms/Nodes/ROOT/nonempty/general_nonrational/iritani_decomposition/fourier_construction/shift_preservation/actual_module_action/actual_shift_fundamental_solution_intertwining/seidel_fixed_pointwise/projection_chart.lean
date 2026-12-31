module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.ratios

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- On either standard open of the quotient source the intrinsic
projectivization is given by the algebraic ratio morphism. -/
theorem seidelProjectionChart {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (i : Fin 2) :
    let Q := puncturedPlane ⊗ Y.over
    let U := Q.left.basicOpen (chartFun Y i)
    let inc : openScheme Q U ⟶ Q := openInclusion _ _
    let π := fun z => projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))
    ∃ r : openScheme Q U ⟶ P₁, ∀ x : ComplexPoint (openScheme Q U),
      x ≫ r = π ((x ≫ inc) ≫ E.quotient) := by
  intro Q U inc π
  let Z := openScheme Q U
  let d : Fin 2 → Γ(Z.left, ⊤) := fun j => inc.left.appTop (chartFun Y j)
  have hu : IsUnit (d i) := isUnit_appTop_of_mem U.ι (chartFun Y i) fun z => z.2
  obtain ⟨r, hr⟩ := projectiveLineRatios Z d i hu
  refine ⟨r, fun x => ?_⟩
  let p : ComplexPoint Q := x ≫ inc
  let u : ComplexPoint puncturedPlane := p ≫ fst _ _
  let y : ComplexPoint Y.over := p ≫ snd _ _
  obtain ⟨_, _, _, _, ex⟩ := exists_puncturePt
  obtain ⟨v, hv⟩ := ex u
  have hq : p ≫ E.quotient = E.points (seidelMk k v y) := by
    have h : lift u y = p := by
      dsimp only [u, y]
      simp
    exact (congrArg (· ≫ E.quotient) h.symm).trans
      (E.quotient_points u y v (fun j => (hv j).symm.trans (ptEval_coordP u j).symm))
  have hd : ∀ j, ptEval x (d j) = v.val j :=
    fun j => (ptEval_comp x inc (chartFun Y j)).symm.trans
      ((ptEval_chartFun p j).trans (hv j))
  change x ≫ r = π (p ≫ E.quotient)
  rw [hq]
  dsimp only [π]
  rw [Homeomorph.symm_apply_apply, seidelProjection_mk]
  exact hr x v.val v.property hd

end HodgeAtoms
