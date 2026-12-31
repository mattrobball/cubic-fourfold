module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- At a complex point lying over `U` and the trivializing opens `i` and `j`, the evaluated
`j`-coordinate of a section equals the transition map of the evaluated line bundle applied to
its evaluated `i`-coordinate. -/
@[blueprint "analytic_bundle_iso_evaluation_overlap"]
theorem generalAnalyticLineBundle_evaluate_trivializationCoordinate_change
    (Y : Over (Spec ↧ℂ))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (U : Y.left.Opens) (s : Γ(N.obj, U))
    (i j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I)
    (z : ComplexPoint Y)
    (hU : z.underlying ∈ U)
    (hi : z.underlying ∈
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)
    (hj : z.underlying ∈
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j) :
    Point.evaluate
        (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)
        (Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)
          (infLERight U
            ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j))
          (N.obj.presheaf.map
            (infLELeft U
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op s))
        (Point.map (𝟙 Y) z) =
      (generalAnalyticLineBundle Y N).coordChange i j (Point.map (𝟙 Y) z)
        (Point.evaluate
          (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)
          (Scheme.Modules.trivializationCoordinate N.obj
            ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
            (infLERight U
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i))
            (N.obj.presheaf.map
              (infLELeft U
                ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)).op s))
          (Point.map (𝟙 Y) z)) := by
  -- The transition function `gij`: the `j`-coordinate of the restricted `i`-th generator.
  let gij : Γ(Y.left, (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j) :=
    Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j))
      (N.obj.presheaf.map (infLELeft ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)))
  have hg : N.obj.presheaf.map (infLELeft ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)) =
      gij • N.obj.presheaf.map (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)) :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)) _
  -- Restrict `s` to the common open `W` and read its coordinates there.
  let W : Y.left.Opens := U ⊓ ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)
  have hWU : W ≤ U := inf_le_left
  have hWi : W ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i := inf_le_right.trans inf_le_left
  have hWj : W ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j := inf_le_right.trans inf_le_right
  have hWUi : W ≤ U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i := le_inf hWU hWi
  have hWUj : W ≤ U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j := le_inf hWU hWj
  have hWij : W ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j := inf_le_right
  let sW : Γ(N.obj, W) := N.obj.presheaf.map (homOfLE hWU).op s
  let ci : Γ(Y.left, W) :=
    Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i) (homOfLE hWi) sW
  let cj : Γ(Y.left, W) :=
    Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (homOfLE hWj) sW
  let gW : Γ(Y.left, W) := Y.left.presheaf.map (homOfLE hWij).op gij
  have hgen_i : N.obj.presheaf.map (homOfLE hWi).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)) =
      gW • N.obj.presheaf.map (homOfLE hWj).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)) := by
    have hL : N.obj.presheaf.map (homOfLE hWi).op
          (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)) =
        N.obj.presheaf.map (homOfLE hWij).op
          (N.obj.presheaf.map (infLELeft ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op
            (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i))) := by
      rw [← Functor.map_comp_apply, ← op_comp]
      rfl
    have hR : N.obj.presheaf.map (homOfLE hWj).op
          (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)) =
        N.obj.presheaf.map (homOfLE hWij).op
          (N.obj.presheaf.map (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op
            (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j))) := by
      rw [← Functor.map_comp_apply, ← op_comp]
      rfl
    rw [hL, hg, Scheme.Modules.map_smul, ← hR]
  have hsW_eq : sW = (ci * gW) • N.obj.presheaf.map (homOfLE hWj).op
        (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)) := by
    calc sW = ci • N.obj.presheaf.map (homOfLE hWi).op
            (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)) :=
          Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
            N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i) (homOfLE hWi) sW
      _ = ci • (gW • N.obj.presheaf.map (homOfLE hWj).op
            (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j))) := by
          rw [hgen_i]
      _ = (ci * gW) • N.obj.presheaf.map (homOfLE hWj).op
            (Scheme.Modules.trivializationGenerator N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)) :=
          (mul_smul ci gW _).symm
  have hcj_eq : cj = ci * gW := by
    dsimp only [cj]
    conv_lhs => rw [hsW_eq]
    rw [LinearEquiv.map_smul,
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one]
  have hci_res : Y.left.presheaf.map (homOfLE hWUi).op
        (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i))
          (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)).op s)) = ci := by
    rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]
    rfl
  have hcj_res : Y.left.presheaf.map (homOfLE hWUj).op
        (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j))
          (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op s)) = cj := by
    rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]
    rfl
  have hzW : Point.map (𝟙 Y) z ∈ Point.overOpen W := by
    rw [Point.map_id]
    exact ⟨hU, hi, hj⟩
  let ev := (Point.evaluationHom W ⟨Point.map (𝟙 Y) z, hzW⟩).hom
  have hev_i : Point.evaluate (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)
        (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i))
          (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)).op s)) (Point.map (𝟙 Y) z) = ev ci := by
    rw [Point.evaluate_res hWUi _ _ hzW, hci_res, Point.evaluationHom_apply]
  have hev_j : Point.evaluate (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)
        (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j))
          (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op s)) (Point.map (𝟙 Y) z) = ev cj := by
    rw [Point.evaluate_res hWUj _ _ hzW, hcj_res, Point.evaluationHom_apply]
  have hev_g : Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j) gij (Point.map (𝟙 Y) z) = ev gW := by
    rw [Point.evaluate_res hWij _ _ hzW, Point.evaluationHom_apply]
  have hscalar : Point.evaluate (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)
        (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j))
          (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)).op s)) (Point.map (𝟙 Y) z) =
      Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j) gij (Point.map (𝟙 Y) z) *
        Point.evaluate (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)
          (Scheme.Modules.trivializationCoordinate N.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i) (infLERight U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i))
            (N.obj.presheaf.map (infLELeft U ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)).op s)) (Point.map (𝟙 Y) z) := by
    rw [hev_j, hev_i, hev_g, hcj_eq, map_mul, mul_comm]
  rw [hscalar, generalAnalyticLineBundle_coordChange_eq Y N i j (Point.map (𝟙 Y) z)]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rfl

end HodgeAtoms
