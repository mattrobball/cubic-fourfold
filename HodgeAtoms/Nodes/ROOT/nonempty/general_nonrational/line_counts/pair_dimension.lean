module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import Mathlib.Order.WithBotTop
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinCompletedCap
import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Dimension
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.EmbeddedPointCounterexample
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The product `P^a × P^b` over `Spec ℂ` is smooth of relative dimension `4` when `a + b = 4`. -/
@[blueprint "HodgeAtoms.pairSmooth"]
theorem pairSmooth (a b : ℕ) (hab : a + b = 4) :
    SmoothOfRelativeDimension 4 (projPairToBase a b) := by
  have hPa : SmoothOfRelativeDimension a (standardProjectiveO1 a).1.hom :=
    standardProjectiveO1_smoothOfRelativeDimension a
  have hPb : SmoothOfRelativeDimension b (standardProjectiveO1 b).1.hom :=
    standardProjectiveO1_smoothOfRelativeDimension b
  have hfst : SmoothOfRelativeDimension b
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst
      (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom b
  have hcomp : SmoothOfRelativeDimension (b + a) (projPairToBase a b) := by
    change SmoothOfRelativeDimension (b + a)
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveO1 a).1.hom)
    infer_instance
  have hba : b + a = 4 := by omega
  exact hba ▸ hcomp

/-- The delta-dimension over `Spec ℂ` of a scheme smooth of relative dimension `d` is at most
`d`. -/
@[blueprint "HodgeAtoms.deltaDim"]
theorem deltaDim (d : ℕ) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType q] [SmoothOfRelativeDimension d q] :
    Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation ℂ) q ≤ ((d : ℤ) : EInt) := by
  let C := Stacks.Chow.fieldChowSituation ℂ
  refine Stacks.Chow.schemeDeltaDimension_le_of_forall_point_le C q ?_
  have : LocallyOfFiniteType (𝟙 C.S) := inferInstance
  intro x
  have h := Stacks.Chow.SectionZeroScheme.relativeDimension_comp_le_add (C := C)
    (q := 𝟙 C.S) (π := q) (d := d)
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension d q) x
  simp only [Category.comp_id] at h
  rw [Stacks.Chow.relativeDimension_id_fieldChowSituation_eq_zero (K := ℂ) (q x)] at h
  simpa using h

end HodgeAtoms
