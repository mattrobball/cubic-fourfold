module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.cycle_class_map
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.blowup_hodge_pieces
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.hodge_purity
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.exceptional_divisor_integral
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.blowup_scheme_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
import Mathlib.RingTheory.Flat.Basic

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

/-- A degree-four Hodge `(2, 2)` class on the blowup of a smooth projective complex fourfold
along a smooth irreducible proper closed subscheme decomposes as the sum of the pullback of a
degree-four Hodge `(2, 2)` class on the base and exceptional components coming from Hodge
`(1 - l, 1 - l)` classes on the center `C` in total degree `4 - 2 * l - 2` for `l < r - 1`,
and the center components with `l ≥ 2` vanish. -/
theorem blowup_hodge_decompose
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom] [Smooth V.hom]
    [SmoothOfRelativeDimension 4 V.hom]
    (C : V.left.IdealSheafData) (r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ 4)
    [AlgebraicGeometry.IsIntegral C.subscheme]
    [SmoothOfRelativeDimension (4 - r) (C.subschemeι ≫ V.hom)]
    [AlgebraicGeometry.IsIntegral (Over.mk (C.blowUpπ ≫ V.hom)).left]
    [Smooth (Over.mk (C.blowUpπ ≫ V.hom)).hom]
    [IsProjective (Over.mk (C.blowUpπ ≫ V.hom)).hom]
    [AlgebraicGeometry.IsIntegral (Over.mk (C.subschemeι ≫ V.hom)).left]
    [Smooth (Over.mk (C.subschemeι ≫ V.hom)).hom]
    [IsProjective (Over.mk (C.subschemeι ≫ V.hom)).hom]
    (x : Cohomology ℚ (TopCat.of (ComplexPoint
      (Over.mk (C.blowUpπ ≫ V.hom)))) 4)
    (hx : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4 x) ∈
      (canonicalRationalHodgeStructure
        (Over.mk (C.blowUpπ ≫ V.hom))).piece (2, 2)) :
    ∃ α : Cohomology ℚ (TopCat.of (ComplexPoint V)) 4,
      (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint V)) k : Type)) 4 α) ∈
        (canonicalRationalHodgeStructure V).piece (2, 2) ∧
      ∃ β : Fin (r - 1) → ⨁ k : ℕ,
          (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type),
        blowupDecompositionMap V.hom 4 r C hr hrn
            (DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ
                (TopCat.of (ComplexPoint V)) k : Type)) 4 α, β) =
          DirectSum.lof ℚ ℕ
            (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.blowUpπ ≫ V.hom)))) k : Type)) 4 x ∧
        ∀ l : Fin (r - 1), ∃ b : Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) (4 - 2 * (l : ℕ) - 2),
          β l = DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
              (4 - 2 * (l : ℕ) - 2) b ∧
          ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
              (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
                (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
              (4 - 2 * (l : ℕ) - 2) b) ∈
            (canonicalRationalHodgeStructure
              (Over.mk (C.subschemeι ≫ V.hom))).piece ((1 : ℤ) - (l : ℕ),
              (1 : ℤ) - (l : ℕ))) ∧
          (2 ≤ (l : ℕ) → b = 0) := by
  classical
  let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk V.hom
  let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.blowUpπ ≫ V.hom)
  let TB : TopCat := TopCat.of (ComplexPoint YB)
  -- Instances for the pieces of the blowup cohomology decomposition.
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (C.subschemeι ≫ V.hom)
  letI instYZsmooth : Smooth (YZ).hom :=
    SmoothOfRelativeDimension.smooth (n := 4 - r) (f := C.subschemeι ≫ V.hom)
  letI instYZproj : IsProjective (YZ).hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ V.hom C.subschemeι
  letI instYZint : AlgebraicGeometry.IsIntegral (YZ).left :=
    (inferInstance : AlgebraicGeometry.IsIntegral C.subscheme)
  letI instYZnoeth : IsLocallyNoetherian (YZ).left :=
    (isNoetherian_of_isProjective _).toIsLocallyNoetherian
  letI instYXproj : IsProjective (YX).hom := inferInstanceAs (IsProjective V.hom)
  letI instYXsmooth : Smooth (YX).hom := inferInstanceAs (Smooth V.hom)
  letI instYBdim : SmoothOfRelativeDimension 4 (C.blowUpπ ≫ V.hom) :=
    AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
  letI instYBdimMK : SmoothOfRelativeDimension 4 (YB).hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp V.hom 4 r C hrn
  letI instYBsmooth : Smooth (YB).hom :=
    SmoothOfRelativeDimension.smooth (n := 4) (f := C.blowUpπ ≫ V.hom)
  letI instYBproj : IsProjective (YB).hom :=
    (HodgeAtoms.blowup_projectivity (X := YX) C).2
  letI instYBint : AlgebraicGeometry.IsIntegral (YB).left :=
    blowupScheme_isIntegral V C r hr hrn
  letI instYBnoeth : IsLocallyNoetherian (YB).left :=
    (isNoetherian_of_isProjective _).toIsLocallyNoetherian
  -- Codimension count for the blowup cohomology decomposition.
  have hcodim : topologicalKrullDim V.left = topologicalKrullDim C.subscheme + r := by
    have hdimV : topologicalKrullDim V.left = (4 : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension V.hom
    have hdimZ : topologicalKrullDim C.subscheme = ((4 - r : ℕ) : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (C.subschemeι ≫ V.hom)
    rw [hdimV, hdimZ]
    have hr4 : r ≤ 4 := hrn
    norm_cast
    omega

  -- Canonical versus smooth-projective Betti Hodge pieces, in diagonal degrees.
  have hpiece_can (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] (p q : ℤ) :
      (smoothProjectiveBettiHodgeStructure Y).piece (p, q) =
        (canonicalRationalHodgeStructure Y).piece (p, q) := by
    rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
      TwistInvariance.componentwiseBettiIntegral]
  let TZ : TopCat := TopCat.of (ComplexPoint YZ)
  let VZ : Type _ := ⨁ k : ℕ, (Cohomology ℚ TZ k : Type)
  let VX : Type _ := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint (YX))) k : Type)
  let VB : Type _ := ⨁ k : ℕ, (Cohomology ℚ TB k : Type)

  have hpieces := blowupHodgePieces V.hom 4 r C hr hrn hcodim
  have hxB : (1 : ℂ) ⊗ₜ[ℚ]
      (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TB k : Type)) 4 x) ∈
        (smoothProjectiveBettiHodgeStructure (YB)).piece (2, 2) := by
    rw [hpiece_can (YB) (2 : ℤ) (2 : ℤ)]
    exact hx
  rw [← hpieces (2, 2)] at hxB
  rw [Submodule.mem_map] at hxB
  obtain ⟨w, hw, hwe⟩ := hxB
  -- The complex class `w` is the complexification of the decomposition of `x`.
  let decEquiv : (VX × (Fin (r - 1) → VZ)) ≃ₗ[ℚ] VB :=
    LinearEquiv.ofBijective (blowupDecompositionMap V.hom 4 r C hr hrn)
      (blowupDecompositionMap_bijective V.hom 4 r C hr hrn hcodim)
  let s : VX × (Fin (r - 1) → VZ) := decEquiv.symm
    (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TB k : Type)) 4 x)
  let a := s.1
  let β := s.2
  have hs2 : decEquiv (a, β) = DirectSum.lof ℚ ℕ (fun k =>
      (Cohomology ℚ TB k : Type)) 4 x := decEquiv.apply_symm_apply _
  have hinj : Function.Injective (decEquiv.toLinearMap.baseChange ℂ) := by
    rw [show decEquiv.toLinearMap.baseChange ℂ = (decEquiv.baseChange ℚ ℂ _ _).toLinearMap from
      (LinearEquiv.coe_baseChange (R := ℚ) (A := ℂ) (M := VX × (Fin (r - 1) → VZ)) (N := VB)
        decEquiv).symm]
    exact LinearEquiv.injective (decEquiv.baseChange ℚ ℂ _ _)
  have hw1 : decEquiv.toLinearMap.baseChange ℂ (1 ⊗ₜ[ℚ] s) =
      1 ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TB k : Type)) 4 x) := by
    rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, hs2]
  have hwe' : decEquiv.toLinearMap.baseChange ℂ w =
      1 ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TB k : Type)) 4 x) := hwe
  have hwz : w = 1 ⊗ₜ[ℚ] s := (hinj (hw1.trans hwe'.symm)).symm
  subst hwz
  -- Project the complexified Hodge class onto the product and the `π`-summands.
  have h1 : (TensorProduct.prodRight ℚ ℂ ℂ (⨁ k : ℕ,
        (Cohomology ℚ (TopCat.of (ComplexPoint (YX))) k : Type))
        (Fin (r - 1) → ⨁ k : ℕ,
          (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
            Type))
        ((1 : ℂ) ⊗ₜ[ℚ] s)).1 = 1 ⊗ₜ[ℚ] a :=
    congrArg Prod.fst (TensorProduct.prodRight_tmul ℚ ℂ ℂ _ _ (1 : ℂ) s)
  have h2 : ∀ l : Fin (r - 1),
      TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => ⨁ k : ℕ,
          (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
            Type))
        ((TensorProduct.prodRight ℚ ℂ ℂ (⨁ k : ℕ,
            (Cohomology ℚ (TopCat.of (ComplexPoint (YX))) k : Type))
          (Fin (r - 1) → ⨁ k : ℕ,
            (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
              Type))
          ((1 : ℂ) ⊗ₜ[ℚ] s)).2) l =
      1 ⊗ₜ[ℚ] β l := by
    intro l
    rw [TensorProduct.prodRight_tmul ℚ ℂ ℂ _ _ (1 : ℂ) s]
    show (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => ⨁ k : ℕ,
            (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
              Type))
          ((1 : ℂ) ⊗ₜ[ℚ] β)) l = 1 ⊗ₜ[ℚ] β l
    rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  -- Finiteness of the total rational cohomology of the base and of the center.
  letI instFDX : FiniteDimensional ℚ VX :=
    (componentwiseBettiHodgeFacts (YX)).1
  letI instFDZ : FiniteDimensional ℚ VZ :=
    (componentwiseBettiHodgeFacts (YZ)).1
  have hsplit : (1 : ℂ) ⊗ₜ[ℚ] s ∈
      ((prodRationalHodgeStructure (smoothProjectiveBettiHodgeStructure
            (YX))
          (piRationalHodgeStructure (fun l : Fin (r - 1) =>
            tateTwist (smoothProjectiveBettiHodgeStructure
              (YZ)) (-(((l : ℕ) : ℤ) + 1))))).piece (2, 2)) →
      (TensorProduct.prodRight ℚ ℂ ℂ (⨁ k : ℕ,
          (Cohomology ℚ (TopCat.of (ComplexPoint (YX))) k : Type))
        (Fin (r - 1) → ⨁ k : ℕ,
          (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
            Type)) ((1 : ℂ) ⊗ₜ[ℚ] s)).1 ∈
          (smoothProjectiveBettiHodgeStructure (YX)).piece (2, 2) ∧
        ∀ l : Fin (r - 1),
          TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => ⨁ k : ℕ,
              (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
                Type))
            ((TensorProduct.prodRight ℚ ℂ ℂ (⨁ k : ℕ,
                (Cohomology ℚ (TopCat.of (ComplexPoint (YX))) k : Type))
              (Fin (r - 1) → ⨁ k : ℕ,
                (Cohomology ℚ (TopCat.of (ComplexPoint (YZ))) k :
                  Type)) ((1 : ℂ) ⊗ₜ[ℚ] s)).2) l ∈
            (tateTwist (smoothProjectiveBettiHodgeStructure
              (YZ)) (-(((l : ℕ) : ℤ) + 1))).piece (2, 2) :=
    fun h => (prodPiRationalHodgeStructure_piece_mem _ _ _ _).mp h
  obtain ⟨hmem1, hmem2⟩ := hsplit hw
  rw [h1] at hmem1
  have hmem2' : ∀ l : Fin (r - 1), (1 : ℂ) ⊗ₜ[ℚ] β l ∈
      (tateTwist (smoothProjectiveBettiHodgeStructure
        (YZ)) (-(((l : ℕ) : ℤ) + 1))).piece (2, 2) := by
    intro l
    have h := hmem2 l
    rwa [h2 l] at h
  -- The base part is supported in degree `4`.
  obtain ⟨α, hαeq⟩ := hodgePurity (YX) (2 : ℤ) a hmem1
  have hαeq' : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint V)) k : Type)) 4 α) ∈
        (canonicalRationalHodgeStructure V).piece (2, 2) := by
    have hcanon : (1 : ℂ) ⊗ₜ[ℚ] a ∈
        (canonicalRationalHodgeStructure V).piece (2, 2) := by
      rw [← hpiece_can V (2 : ℤ) (2 : ℤ)]
      exact hmem1
    rw [hαeq] at hcanon
    exact hcanon
  -- Each center component is supported in degree `4 - 2 * l - 2`.
  have hβpiece : ∀ l : Fin (r - 1),
      (1 : ℂ) ⊗ₜ[ℚ] β l ∈
        (smoothProjectiveBettiHodgeStructure YZ).piece
          ((1 : ℤ) - (l : ℕ), (1 : ℤ) - (l : ℕ)) := by
    intro l
    have h := hmem2' l
    have e2 : (2 : ℤ) + -(((l : ℕ) : ℤ) + 1) = 1 - ((l : ℕ) : ℤ) := by ring
    have hp : (tateTwist (smoothProjectiveBettiHodgeStructure YZ)
          (-(((l : ℕ) : ℤ) + 1))).piece (2, 2) =
        (smoothProjectiveBettiHodgeStructure YZ).piece
          ((1 : ℤ) - (l : ℕ), (1 : ℤ) - (l : ℕ)) := by
      show (smoothProjectiveBettiHodgeStructure YZ).piece
          (2 + -(((l : ℕ) : ℤ) + 1), 2 + -(((l : ℕ) : ℤ) + 1)) =
        (smoothProjectiveBettiHodgeStructure YZ).piece
          ((1 : ℤ) - (l : ℕ), (1 : ℤ) - (l : ℕ))
      rw [e2]
    rw [hp] at h
    exact h
  have hβ : ∀ l : Fin (r - 1), ∃ b : Cohomology ℚ (TopCat.of (ComplexPoint
        (Over.mk (C.subschemeι ≫ V.hom)))) (4 - 2 * (l : ℕ) - 2),
      β l = DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
          (4 - 2 * (l : ℕ) - 2) b ∧
      ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
          (4 - 2 * (l : ℕ) - 2) b) ∈
        (canonicalRationalHodgeStructure
          (Over.mk (C.subschemeι ≫ V.hom))).piece ((1 : ℤ) - (l : ℕ),
          (1 : ℤ) - (l : ℕ))) ∧
      (2 ≤ (l : ℕ) → b = 0) := by
    intro l
    have hβl := hβpiece l
    have hcase : (2 : ℕ) ≤ (l : ℕ) ∨ (l : ℕ) < 2 := by have := l.is_lt; omega
    rcases hcase with h2 | h12
    · -- The piece index is negative, so the center class vanishes.
      have hq : (1 : ℤ) - (l : ℕ) < 0 := by
        have h2' : (2 : ℤ) ≤ (l : ℕ) := by exact_mod_cast h2
        omega
      have hz := hodgePurity_zero_of_neg YZ ((1 : ℤ) - (l : ℕ)) hq (β l) hβl
      refine ⟨0, ?_, ?_, fun _ => rfl⟩
      · rw [map_zero]
        exact hz
      · simp only [map_zero, TensorProduct.tmul_zero, Submodule.zero_mem]
    · have hl1 : (l : ℕ) ≤ 1 := by omega
      obtain ⟨v', hv'⟩ := hodgePurity YZ ((1 : ℤ) - (l : ℕ)) (β l) hβl
      have hcast : ((4 - 2 * (l : ℕ) - 2 : ℕ) : ℤ) =
          (1 : ℤ) - (l : ℕ) + (1 - (l : ℕ)) := by
        rw [show (4 - 2 * (l : ℕ) - 2 : ℕ) = 4 - (2 * (l : ℕ) + 2) by omega,
          Nat.cast_sub (by omega : (2 * (l : ℕ) + 2 : ℕ) ≤ 4)]
        push_cast
        ring
      have htoNat : (((1 : ℤ) - (l : ℕ)) + ((1 : ℤ) - (l : ℕ))).toNat =
          4 - 2 * (l : ℕ) - 2 := by
        rw [← hcast]
        exact Int.toNat_natCast _
      have hloft : ∀ {a b : ℕ} (h : a = b) (v : Cohomology ℚ (TopCat.of (ComplexPoint
          (Over.mk (C.subschemeι ≫ V.hom)))) a),
          DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type)) b (h ▸ v) =
          DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
            (Over.mk (C.subschemeι ≫ V.hom)))) k : Type)) a v := by
        intro a b h v
        cases h
        rfl
      refine ⟨htoNat ▸ v', ?_, ?_, fun h2 => absurd h2 (by omega)⟩
      · rw [hloft htoNat v']
        exact hv'
      · have hEq : (1 : ℂ) ⊗ₜ[ℚ]
            (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint
              (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
              (4 - 2 * (l : ℕ) - 2) (htoNat ▸ v')) =
            (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ
              (TopCat.of (ComplexPoint (Over.mk (C.subschemeι ≫ V.hom)))) k : Type))
              (((1 : ℤ) - (l : ℕ)) + ((1 : ℤ) - (l : ℕ))).toNat v') :=
          congrArg _ (hloft htoNat v')
        rw [hEq, ← hv']
        rw [hpiece_can YZ ((1 : ℤ) - (l : ℕ)) ((1 : ℤ) - (l : ℕ))] at hβl
        exact hβl
  -- The decomposition equation.
  have hdec : blowupDecompositionMap V.hom 4 r C hr hrn
      (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ
          (TopCat.of (ComplexPoint V)) k : Type)) 4 α, β) =
      DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint YB)) k : Type)) 4 x := by
    have hs2' : decEquiv (a, β) = DirectSum.lof ℚ ℕ (fun k =>
        (Cohomology ℚ TB k : Type)) 4 x := hs2
    rw [hαeq] at hs2'
    exact hs2'
  exact ⟨α, hαeq', β, hdec, hβ⟩

end HodgeAtoms
