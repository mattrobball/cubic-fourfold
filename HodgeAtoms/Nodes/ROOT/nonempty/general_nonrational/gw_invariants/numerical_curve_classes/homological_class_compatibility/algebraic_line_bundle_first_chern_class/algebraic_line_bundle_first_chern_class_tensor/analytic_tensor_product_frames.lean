module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor.analytic_tensor_product_frames_tensor_frames_specific
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor.analytic_tensor_product_frames_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor.analytic_tensor_product_frames_coordinate_product
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api


@[expose] public section

open AlgebraicGeometry Bundle CategoryTheory TopologicalSpace
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Tensoring the algebraic chart frames gives holomorphic frames with product transitions. -/
@[blueprint "analytic_tensor_product_frames"]
theorem analyticTensorProductFrames
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let X := ComplexPoint Y
    let A := generalAnalyticLineBundle Y L
    let B := generalAnalyticLineBundle Y M
    let N := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M
    let C := generalAnalyticLineBundle Y N
    letI : C.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y N).1 d
    ∀ (W : X → Opens X)
      (_ : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ A.Fiber b).baseSet)
      (_ : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ B.Fiber b).baseSet),
      ∃ s : ∀ b, LocalFrame d X C.Fiber (W b),
        ∀ a b (x : ↥(W a ⊓ W b)),
          (s a).toSection ⟨x.1, x.2.1⟩ =
            (chartTransition ℂ X A.Fiber a b x.1 * chartTransition ℂ X B.Fiber a b x.1) •
              (s b).toSection ⟨x.1, x.2.2⟩ := by
  dsimp only
  intro W hA hB
  classical
  letI : (generalAnalyticLineBundle Y (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y _).1 d
  let tL := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let tM := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let W₀ : ComplexPoint Y → Opens (ComplexPoint Y) :=
    fun b => ⟨Point.overOpen (tL.X ((generalAnalyticLineBundle Y L).indexAt b) ⊓ tM.X ((generalAnalyticLineBundle Y M).indexAt b)), Point.isOpen_overOpen _⟩
  have hsub : ∀ b, (W b : Set (ComplexPoint Y)) ⊆ (W₀ b : Set (ComplexPoint Y)) := by
    intro b x hx
    have hxb : x ∈ (trivializationAt ℂ (generalAnalyticLineBundle Y L).Fiber b).baseSet := hA b hx
    have hxc : x ∈ (trivializationAt ℂ (generalAnalyticLineBundle Y M).Fiber b).baseSet := hB b hx
    have h1 : x ∈ Point.overOpen (tL.X ((generalAnalyticLineBundle Y L).indexAt b)) := by
      change x ∈ (generalAnalyticLineBundle Y L).baseSet ((generalAnalyticLineBundle Y L).indexAt b) at hxb
      rw [generalAnalyticLineBundle_eq] at hxb ⊢; exact hxb
    have h2 : x ∈ Point.overOpen (tM.X ((generalAnalyticLineBundle Y M).indexAt b)) := by
      change x ∈ (generalAnalyticLineBundle Y M).baseSet ((generalAnalyticLineBundle Y M).indexAt b) at hxc
      rw [generalAnalyticLineBundle_eq] at hxc ⊢; exact hxc
    have : x ∈ Point.overOpen (tL.X ((generalAnalyticLineBundle Y L).indexAt b) ⊓ tM.X ((generalAnalyticLineBundle Y M).indexAt b)) := ⟨h1, h2⟩
    exact this
  have hle : ∀ b, W b ≤ W₀ b := fun b _ hx => hsub b hx
  let N := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M
  let C := generalAnalyticLineBundle Y N
  let U (b : ComplexPoint Y) :=
    tL.X ((generalAnalyticLineBundle Y L).indexAt b) ⊓
      tM.X ((generalAnalyticLineBundle Y M).indexAt b)
  obtain ⟨hnz, hmul⟩ := analyticTensorProductFrames_coordinateProduct Y L M
  have hframe (b : ComplexPoint Y) :=
    analyticTensorProductFrames_tensorFramesSpecific Y d N (U b) _
      (fun x => hnz b x.1 x.2)
  choose s₀ hcoords using hframe
  have hs₀ (a b : ComplexPoint Y) (x : ↥(W₀ a ⊓ W₀ b)) :
      (s₀ a).toSection ⟨x.1, x.2.1⟩ =
        (chartTransition ℂ _ (generalAnalyticLineBundle Y L).Fiber a b x.1 *
          chartTransition ℂ _ (generalAnalyticLineBundle Y M).Fiber a b x.1) •
          (s₀ b).toSection ⟨x.1, x.2.2⟩ := by
    let e := (C.localTriv (C.indexAt x.1)).linearEquivAt ℂ x.1 (C.mem_baseSet_at x.1)
    apply e.injective
    rw [map_smul, smul_eq_mul]
    exact (hcoords a ⟨x.1, x.2.1⟩).trans
      ((hmul a b x.1 x.2.1 x.2.2).trans
        (congrArg (fun z => (chartTransition ℂ _ (generalAnalyticLineBundle Y L).Fiber a b x.1 *
          chartTransition ℂ _ (generalAnalyticLineBundle Y M).Fiber a b x.1) * z)
          (hcoords b ⟨x.1, x.2.2⟩).symm))
  refine ⟨fun b => analyticTensorProductFrames_restrict d (ComplexPoint Y) (generalAnalyticLineBundle Y (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)).Fiber _ _ (hle b) (s₀ b), ?_⟩
  intro a b x
  have hx₀a : x.1 ∈ W₀ a := hle a x.2.1
  have hx₀b : x.1 ∈ W₀ b := hle b x.2.2
  have hxW₀ : x.1 ∈ W₀ a ⊓ W₀ b := ⟨hx₀a, hx₀b⟩
  have h_eq_a : (analyticTensorProductFrames_restrict d (ComplexPoint Y)
      (generalAnalyticLineBundle Y (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)).Fiber _ _
      (hle a) (s₀ a)).toSection ⟨x.1, x.2.1⟩ = (s₀ a).toSection ⟨x.1, hx₀a⟩ := rfl
  have h_eq_b : (analyticTensorProductFrames_restrict d (ComplexPoint Y)
      (generalAnalyticLineBundle Y (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)).Fiber _ _
      (hle b) (s₀ b)).toSection ⟨x.1, x.2.2⟩ = (s₀ b).toSection ⟨x.1, hx₀b⟩ := rfl
  rw [h_eq_a, h_eq_b]
  have h := hs₀ a b ⟨x.1, hxW₀⟩
  exact h

end HodgeAtoms
