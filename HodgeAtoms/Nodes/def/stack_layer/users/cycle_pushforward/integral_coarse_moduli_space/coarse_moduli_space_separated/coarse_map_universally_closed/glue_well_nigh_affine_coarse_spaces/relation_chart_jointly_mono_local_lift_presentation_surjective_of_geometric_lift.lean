module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of schemes is surjective if every geometric point of the target lifts to the
source after a field extension: for every algebraically closed field `K` and every
`r : Spec K ⟶ M` there are an algebraically closed field `L`, a morphism
`ι : Spec L ⟶ Spec K` and a morphism `y : Spec L ⟶ P` with `y ≫ q = ι ≫ r`. Then `q` is
surjective. Route: a point of `M` is the image of its residue field point; passing to an
algebraic closure of the residue field and applying the hypothesis gives a point of `P` over
an extension, whose underlying point lies over the given point. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_surjective_of_geometric_lift"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_surjective_of_geometricLift
    {P M : Scheme.{u}} (q : P ⟶ M)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (r : Spec (CommRingCat.of K) ⟶ M),
      ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
        letI := instFL
        letI := instAlgL
        ∃ (ι : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (y : Spec (CommRingCat.of L) ⟶ P), y ≫ q = ι ≫ r) :
    Surjective q := by
  refine ⟨fun x => ?_⟩
  let K0 := ↥(M.residueField x)
  obtain ⟨L, instFL, instAlgL, ι, y, hy⟩ :=
    h (AlgebraicClosure K0)
      (Spec.map (CommRingCat.ofHom (algebraMap K0 (AlgebraicClosure K0))) ≫
        M.fromSpecResidueField x)
  letI := instFL
  letI := instAlgL
  refine ⟨y default, ?_⟩
  have hpt := congrFun (congrArg (fun f : Spec (CommRingCat.of L) ⟶ M => (f : ↥(Spec (CommRingCat.of L)) → ↥M)) hy) default
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at hpt
  exact hpt

end HodgeAtoms.Stack
