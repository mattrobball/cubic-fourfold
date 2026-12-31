module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_norm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_dominant_topologicalKrullDim_eq
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.fibre

public section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Points of the normalization over a divisor have codimension one. -/
theorem regularSpecialization_normalDivisor {K : Type} [Field K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (n : X ⟶ Y) [IsFinite n] [IsDominant n] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (y : Y) (hy : coheight y = 1) (z : {z : X // n z = y}) : coheight z.val = 1 := by
  let : Y.Over (Spec (.of K)) := ⟨p⟩
  let : X.Over (Spec (.of K)) := ⟨n ≫ p⟩
  have : n.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType p)
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (n ≫ p))
  exact (HodgeAtoms.AlgebraicCycle.NormPushforward.coheight_eq_one_and_height_eq_of_mem_fibre K
    (finite_dominant_topologicalKrullDim_eq (k := K) n) n hy z.property).1

set_option backward.isDefEq.respectTransparency false in
/-- The product of tame norms over a codimension-one point, evaluated
directly on its normalization fibre, commutes with smooth refinement. -/
theorem regularSpecialization_normalizedNorm {K : Type} [Field K]
    {X Y X' Y' : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral X']
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y']
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsNormalScheme X] [IsNormalScheme X']
    {n : X ⟶ Y} {n' : X' ⟶ Y'} [IsFinite n] [IsFinite n'] [IsDominant n] [IsDominant n']
    (p : Y ⟶ Spec (.of K)) (p' : Y' ⟶ Spec (.of K)) [LocallyOfFiniteType p] [LocallyOfFiniteType p']
    {h : X' ⟶ X} {g : Y' ⟶ Y} [Smooth h] [IsDominant h] [Smooth g]
    (sq : IsPullback h n' n g) (y : Y') (hy : coheight (g y) = 1) (hy' : coheight y = 1)
    (a b : X.functionFieldˣ) :
    let I := {z : X // n z = g y}
    let J := {z : X' // n' z = y}
    letI := fun z : I => ((Y.residueFieldCongr z.property).inv ≫ n.residueFieldMap z.val).hom.toAlgebra
    letI := fun z : J => ((Y'.residueFieldCongr z.property).inv ≫ n'.residueFieldMap z.val).hom.toAlgebra
    let t := fun z : I => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
      (tameResidue X z.val (regularSpecialization_normalDivisor n p _ hy z) a b)
    let s := fun z : J => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
      (tameResidue X' z.val (regularSpecialization_normalDivisor n' p' _ hy' z)
        (Units.map h.functionFieldMap.hom.toMonoidHom a) (Units.map h.functionFieldMap.hom.toMonoidHom b))
    ∀ [Fintype I] [Fintype J], Units.map (g.residueFieldMap y).hom.toMonoidHom
      (∏ z : I, Units.map (Algebra.norm (Y.residueField (g y)) :
        X.residueField z.val →* Y.residueField (g y)) (t z)) =
      ∏ z : J, Units.map (Algebra.norm (Y'.residueField y) :
        X'.residueField z.val →* Y'.residueField y) (s z) := by
  intro I J t s fi fj
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian p'
  refine regularSpecialization_commonNorm (𝟙 X) (𝟙 X') h (by simp) a b sq y
    (by simp [hy]) (hy'.trans hy.symm) t s (regularSpecialization_normalDivisor n p _ hy)
    (regularSpecialization_normalDivisor n' p' _ hy') ?_ ?_
  · intro z
    rw [Scheme.residueFieldMap_id]
    rfl
  · intro z
    rw [Scheme.residueFieldMap_id]
    rfl

end HodgeAtoms.Stack
