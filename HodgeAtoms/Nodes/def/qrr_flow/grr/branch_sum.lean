module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.first_mark
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.ordered_sum
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

variable (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)

/-- The coefficient contributed by one homology class on one side of a node. -/
def qrrFlowGRRBranchValue (n : ℕ) (δ : H₂(F)) (k : Fin n → ℕ)
    (a : Fin n → CohomologyRing F) (i h : ℕ) : ℂ :=
  qrrFlowVirtualPairing F n δ k a h ((qrrFlowTwistingOperationTotal n δ W hW V h).coeff i).val
    (virtualFundamentalClass F n δ).classes

variable {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (n : ℕ) (w : Fin n → I) (k : Fin n → ℕ) (o : I) (q : ℕ)
    (α : W) (r s l m c : ℕ) (S : Finset (Fin n))

/-- Ordered diagonal contraction for fixed homology classes, with the
inverse twisting factor and the nodal character on the right. -/
def qrrFlowGRRBoundaryValue (δ δ₂ : H₂(F)) : ℂ :=
  let D := TopologicalSpace.dim F.over.left
  (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
  ∑ e : I, (-1 : ℤ) ^ deg e •
    let A := qrrFlowGRRBranchValue F hW V (S.card + 1) δ
      (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
      (Fin.snoc (α := fun _ => CohomologyRing F)
        (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e))
    ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
      let B := qrrFlowGRRBranchValue F hW V (Sᶜ.card + 2) δ₂
        (Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
        (Fin.cons (α := fun _ => CohomologyRing F)
          (bundleChernCharacter F (V α) l *
            (((twistExponent F V) ^ u).coeff v * dualVectors F φ e))
          (Fin.snoc (α := fun _ => CohomologyRing F)
            (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))
      if u ≤ r ∧ v ≤ s then
        ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
          ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
            A i h * B (r-u-i) (s-v-h)
      else 0

/-- Recombine ordered diagonal contractions for one numerical splitting. -/
theorem qrrFlowGRRBranchSum
    (dd : effectiveNumericalCurveClasses F.over.hom × effectiveNumericalCurveClasses F.over.hom) :
    let D := TopologicalSpace.dim F.over.left
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    (∑ δ ∈ (representedStableMapHomologyClasses_finite F dd.1).toFinset,
      ∑ δ₂ ∈ (representedStableMapHomologyClasses_finite F dd.2).toFinset,
        qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m c S δ δ₂) =
    (-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ •
    ∑ e : I, (-1 : ℤ) ^ deg e •
      let A := C (S.card + 1) dd.1
        (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
        (Fin.snoc (α := fun _ => CohomologyRing F)
          (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e))
      ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
        let B := C (Sᶜ.card + 2) dd.2
          (Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
            (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
          (Fin.cons (α := fun _ => CohomologyRing F)
            (bundleChernCharacter F (V α) l *
              (((twistExponent F V) ^ u).coeff v * dualVectors F φ e))
            (Fin.snoc (α := fun _ => CohomologyRing F)
              (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))
        if u ≤ r ∧ v ≤ s then
          ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
            ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
              ((A.coeff i).coeff h) * ((B.coeff (r-u-i)).coeff (s-v-h))
        else 0 := by
  intro D C
  let A := fun (δ : H₂(F)) (e : I) => qrrFlowGRRBranchValue F hW V (S.card + 1) δ
    (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
    (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e))
  let B := fun (δ₂ : H₂(F)) (e : I) (u v : ℕ) =>
    qrrFlowGRRBranchValue F hW V (Sᶜ.card + 2) δ₂
      (Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
        (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
      (Fin.cons (α := fun _ => CohomologyRing F)
        (bundleChernCharacter F (V α) l *
          (((twistExponent F V) ^ u).coeff v * dualVectors F φ e))
        (Fin.snoc (α := fun _ => CohomologyRing F)
          (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o)))
  simp only [C, qrrFlowGRRNumerical]
  exact qrrFlowGRRConvolutionSum
    (representedStableMapHomologyClasses_finite F dd.1).toFinset
    (representedStableMapHomologyClasses_finite F dd.2).toFinset D r s
    ((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ) deg A B

end HodgeAtoms
