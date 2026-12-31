module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.admissible_base_coordinates
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_charts
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_square
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_geometry
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open Stack SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- An admissible model whose coordinates also lift any covering triple of functions. -/
theorem exists_admissible_model (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] [actY : ModObj (T).X Y] [mulY : MulAction ℂˣ (ComplexPoint Y)]
    [contY : ContinuousSMul ℂˣ (ComplexPoint Y)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    ∃ (U B : Over S) (V : Over B.left) (π : U ⟶ B) (cover : U ⊗ Y ⟶ (Over.map B.hom).obj V)
      (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)))
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} 2)
      (eV : ComplexPoint ((Over.map B.hom).obj V) ≃ₜ borelApproximation (ComplexPoint Y) 2)
      (functions : Fin (2 + 1) → U.left.presheaf.obj (Opposite.op ⊤)) (m n : ℕ),
      (Smooth U.hom ∧ Smooth π.left ∧ Smooth cover.left ∧ Smooth V.hom ∧
      AlgebraicGeometry.IsIntegral B.left ∧ IsProjective B.hom ∧
        SmoothOfRelativeDimension m B.hom ∧
      AlgebraicGeometry.IsIntegral ((Over.map B.hom).obj V).left ∧
        IsProjective ((Over.map B.hom).obj V).hom ∧
        SmoothOfRelativeDimension n ((Over.map B.hom).obj V).hom ∧
      (∀ (u : ComplexPoint U) (j : Fin (2 + 1)), (coordinates u).val j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (functions j))) ∧
      BorelAssociatedBundleChart 2 U Y B V π cover coordinates eB eV) ∧
      (∀ (Z : Over S) (φ : Fin (2 + 1) → Γ(Z.left, ⊤)),
        (∀ z : Z.left, ∃ j, z ∈ Z.left.basicOpen (φ j)) →
        ∃ f : Z ⟶ U, ∀ j, f.left.appTop (functions j) = φ j) := by
  obtain ⟨U, B, act, π, x, coords, hU, hsep, hiU, ht, hπ, hiB, hpB, hdB,
    heval, hscale, hx, hlift⟩ := admissibleBase_exists
  letI := act
  have hB : Smooth B.hom := SmoothOfRelativeDimension.smooth (n := 2) (f := B.hom)
  have hT : IsAffineHom (T).X.hom := splitTorus_isAffineHom (K := ℂ) 1
  have ha : IsAffineHom π.left := fppfTorsor_isAffineHom (G := (T).X) π
  obtain ⟨O, s, hO, hs⟩ := exists_sections_of_scaling π x hx (by
    intro g u j
    have e := hscale g u j
    rw [heval, heval] at e
    rw [ptEval_apply, ptEval_apply, torusPt_apply]
    exact e)
  obtain ⟨V, q, h⟩ := exists_algebraicAssociatedBundle_of_sections (G := (T).X) π Y O hO s hs
  let X : SmoothProjectiveComplexVariety :=
    { scheme := Y.left
      isIntegral := inferInstance
      structureMap := Y.hom
      smooth := inferInstance
      projective := inferInstance }
  letI : ModObj (T).X X.over := actY
  letI : MulAction ℂˣ (ComplexPoint X.over) := mulY
  haveI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    contY
  obtain ⟨hq, hv, hi, hp⟩ := associatedBundle_projective (π := π) X (q := q) h O hO
    (fun i => (s i).left) (fun i => congrArg Over.Hom.left (hs i))
  have hproj : IsProjective ((Over.map B.hom).obj V).hom := hp
  have hAct : IsRankOneTorusAction X := _action
  obtain ⟨eB, eV, hc⟩ := exists_borelAssociatedBundleChart_of_coordinates 2 U B π coords
    (by
      intro g u
      apply Subtype.ext
      funext j
      exact hscale g u j) X hAct V q h
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension (V.hom ≫ B.hom)
  exact ⟨U, B, V, π, q, coords, eB, eV, x, 2, n,
    ⟨hU, hπ, hq, hv, hiB, hpB, hdB, hi, hp, hn, heval, hc⟩, hlift⟩

end HodgeAtoms
