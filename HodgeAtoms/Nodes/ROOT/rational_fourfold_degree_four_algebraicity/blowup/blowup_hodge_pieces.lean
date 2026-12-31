module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.total_q_bijection_from_degreewise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.piece_map_eq_of_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube.FaceAlgebra

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The total blowup decomposition map, viewed as a rational linear equivalence using its
bijectivity, maps each Hodge piece of the product/Tate-twist Hodge structure onto the matching
Hodge piece of the blowup. -/
theorem blowupHodgePieces
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    letI : IsProjective YX.hom := by
      dsimp [YX]
      infer_instance
    letI : Smooth YZ.hom :=
      SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    let HX := smoothProjectiveBettiHodgeStructure YX
    let HZ := smoothProjectiveBettiHodgeStructure YZ
    let HB := smoothProjectiveBettiHodgeStructure YB
    let V (Y : Over (Spec (CommRingCat.of ℂ))) :=
      ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    let VB := V YB
    let VX := V YX
    let VZ := V YZ
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    letI : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts YX).1
    letI : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
    let DE := prodRationalHodgeStructure HX
      (piRationalHodgeStructure (fun l : Fin (r - 1) =>
        tateTwist HZ (-(((l : ℕ) : ℤ) + 1))))
    let decEquiv : (VX × (Fin (r - 1) → VZ)) ≃ₗ[ℚ] VB :=
      LinearEquiv.ofBijective (blowupDecompositionMap fX n r I hr hrn)
        (blowupDecompositionMap_bijective fX n r I hr hrn hcodim)
    ∀ pq : ℤ × ℤ,
      (DE.piece pq).map (decEquiv.toLinearMap.baseChange ℂ) = HB.piece pq := by
  intro YX YZ YB HX HZ HB V VB VX VZ DE decEquiv
  classical
  let : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
  let : IsProjective YX.hom := by
    dsimp [YX]
    infer_instance
  let : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
  let : IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
  have hFDX : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts YX).1
  have hFDZ : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  have hFDB : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  let := hFDX
  let := hFDZ
  let := hFDB
  have hdec := blowupHodgeStructureIsomorphism fX n r I hr hrn hcodim
  have hpi : ∀ {m : ℕ} {B : Type} [AddCommGroup B] [Module ℚ B]
      (ζ : ℂ ⊗[ℚ] (Fin m → B)) (j : Fin m),
      TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => B) ζ j =
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => B) j).baseChange ℂ ζ := by
    intro m B _ _ ζ j
    induction ζ using TensorProduct.inductionOn with
    | tmul c x => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hdec_le : ∀ pq : ℤ × ℤ,
      (DE.piece pq).map (decEquiv.toLinearMap.baseChange ℂ) ≤ HB.piece pq := by
    intro pq ξ hξ
    obtain ⟨η, hη, rfl⟩ := hξ
    have hy' := (prodPiRationalHodgeStructure_piece_mem HX
      (fun l : Fin (r - 1) => tateTwist HZ (-(((l : ℕ) : ℤ) + 1))) pq η).1 hη
    have hfst : (LinearMap.fst ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η ∈ HX.piece pq := by
      rw [← Stacks.Cube.prodRight_fst η]
      exact hy'.1
    have hexc : ∀ l : Fin (r - 1),
        (LinearMap.proj l ∘ₗ LinearMap.snd ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η ∈
          (tateTwist HZ (-(l.val : ℤ) - 1)).piece pq := by
      intro l
      have htwist : (-(l.val : ℤ) - 1) = -(((l : ℕ) : ℤ) + 1) := by ring
      have hstep : (LinearMap.proj l ∘ₗ LinearMap.snd ℚ VX (Fin (r - 1) → VZ)).baseChange ℂ η =
          TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => VZ)
            ((TensorProduct.prodRight ℚ ℂ ℂ VX (Fin (r - 1) → VZ) η).2) l := by
        rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ← Stacks.Cube.prodRight_snd η]
        exact (hpi _ l).symm
      rw [hstep, htwist]
      exact hy'.2 l
    have hEq : (decEquiv : VX × (Fin (r - 1) → VZ) →ₗ[ℚ] VB) =
        blowupDecompositionMap fX n r I hr hrn :=
      LinearMap.ext fun x => by simp [decEquiv, LinearEquiv.ofBijective_apply]
    rw [show decEquiv.toLinearMap.baseChange ℂ η =
        (blowupDecompositionMap fX n r I hr hrn).baseChange ℂ η by
      simp only [← hEq]]
    exact hdec.2 pq η hfst hexc
  exact rationalHodgePiece_map_eq_of_bijective DE HB decEquiv hdec_le

end HodgeAtoms
