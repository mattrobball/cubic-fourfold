module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.PicardDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_local_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.projective_space_over_app_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_generator_neighbourhood

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- For an invertible Stacks module on `projectiveSpaceOver 1 X` whose pullback to the generic
fibre of `X` is trivial, every point of `X` has an open neighbourhood `W` such that the
structure map of the projective line induces bijections on sections over opens below `W` and
the pulled-back module admits a generating section over the preimage of `W`. This is the
local-generator step of `degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_local_generator"]
theorem degenerationBlowupPicardProductLocalGenerator
    {K : Type u} [Field K] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q]
    (L : (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).Modules)
    (hL : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L)
    (hgen : Stacks.SheafOfModules.pullbackPicardHom
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 (X.fromSpecStalk (genericPoint ↥X)))
      ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X)) L hL) = 0)
    (x : X) :
    ∃ W : X.Opens, x ∈ W ∧
      (∀ A : X.Opens, A ≤ W →
        Function.Bijective (((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X) ↘ X).app A).hom) ∧
      Nonempty (Stacks.SheafOfModules.GeneratorSections
        (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X).toRingedSpace L
        (((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X) ↘ X) ⁻¹ᵁ W)) := by
  obtain ⟨W, hxW, hgen'⟩ :=
    degenerationBlowupPicardProductGeneratorNeighbourhood q L hL hgen x
  exact ⟨W, hxW, fun A _ => projectiveSpaceOverAppBijective 1 X A, hgen'⟩

end HodgeAtoms.BlowupCoefficientRings
