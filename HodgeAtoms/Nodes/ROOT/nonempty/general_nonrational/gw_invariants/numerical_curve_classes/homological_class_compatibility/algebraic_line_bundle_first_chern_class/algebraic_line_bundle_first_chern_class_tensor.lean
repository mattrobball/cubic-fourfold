module

public meta import HodgeAtoms.Blueprint.Attr











public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor.analytic_tensor_product_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor.line_bundle_class_add_of_product_frames

@[expose] public section

open AlgebraicGeometry Bundle CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor"]
theorem algebraicLineBundleFirstChernClass_tensor
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    algebraicLineBundleFirstChernClass Y d
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
      algebraicLineBundleFirstChernClass Y d L + algebraicLineBundleFirstChernClass Y d M := by
  let N := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M
  let ZL := generalAnalyticLineBundle Y L
  let ZM := generalAnalyticLineBundle Y M
  let ZN := generalAnalyticLineBundle Y N
  have : ZL.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  have : ZM.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y M).1 d
  have : ZN.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y N).1 d
  let X := ComplexPoint Y
  let W : X → Opens X := fun b =>
    ⟨(trivializationAt ℂ ZL.Fiber b).baseSet ∩ (trivializationAt ℂ ZM.Fiber b).baseSet,
      (trivializationAt ℂ ZL.Fiber b).open_baseSet.inter
        (trivializationAt ℂ ZM.Fiber b).open_baseSet⟩
  have hL : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ ZL.Fiber b).baseSet :=
    fun _ _ hx => hx.1
  have hM : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ ZM.Fiber b).baseSet :=
    fun _ _ hx => hx.2
  have hcover : ∀ x : X, ∃ b, x ∈ W b := fun x =>
    ⟨x, mem_baseSet_trivializationAt ℂ ZL.Fiber x, mem_baseSet_trivializationAt ℂ ZM.Fiber x⟩
  obtain ⟨frames, hframes⟩ := analyticTensorProductFrames Y d L M W hL hM
  have hclass := lineBundleClass_add_of_productFrames d X ZL.Fiber ZM.Fiber ZN.Fiber
    W hL hM hcover frames hframes
  let comparison := (AddEquiv.ofBijective (SheafSingular.singularToConstantSheafCohomology d X 2)
    (SheafSingular.singularToConstantSheafCohomology_bijective d X 2)).symm
  let ι : TopCat.Sheaf.const (TopCat.of X) (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const (TopCat.of X) (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor (TopCat.of X)).map
      (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let c₁ := comparison.toAddMonoidHom.comp
    ((Sheaf.H.map.{0} ι 2).comp
      (Sheaf.H.δ.{0} (exponentialSequence_shortExact d X) 1 2 rfl))
  change c₁ (lineBundleClass d X ZN.Fiber) =
    c₁ (lineBundleClass d X ZL.Fiber) + c₁ (lineBundleClass d X ZM.Fiber)
  rw [hclass]
  exact c₁.map_add _ _

end HodgeAtoms
