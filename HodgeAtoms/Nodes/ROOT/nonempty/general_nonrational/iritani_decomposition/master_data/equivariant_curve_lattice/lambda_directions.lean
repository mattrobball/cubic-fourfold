module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.RingTheory.PicardGroup

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open coordinates_and_curve_monomials
open coordinates_and_curve_monomials.grading_of_curve_monomials
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- On a lattice element with zero curve class the grading is `4 n₀ + 2 r n₁ + 2 n₂`. -/
private theorem gradingOfCurveMonomials_zero_apply
    {k : Type} [Field k] {X : Scheme.{0}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (dimX : ℕ)
    [SmoothOfRelativeDimension dimX (X ↘ Spec (.of k))] (r : ℤ)
    (v : (oneCycleGroup X ⧸ (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (oneCyclePairing (X ↘ Spec (.of k)) A).ker)) × (Fin 3 → ℤ)) (hv : v.1 = 0) :
    gradingOfCurveMonomials dimX r v = 4 * v.2 0 + 2 * r * v.2 1 + 2 * v.2 2 := by
  change 2 * degreeOnNumericalQuotient _ _ v.1 + 4 * v.2 0 + 2 * r * v.2 1 + 2 * v.2 2 = _
  rw [hv, map_zero, mul_zero, zero_add]

/-- The weight of an element `(0, n)` in the coordinate data of the curve lattice. -/
private theorem coordinatesAndCurveMonomials_weight_zero
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    ∀ v : NX × (Fin 3 → ℤ), v.1 = 0 →
      (coordinatesAndCurveMonomials R X I r hr hcodim model g).2.2.2 v =
        4 * v.2 0 + 2 * (r : ℤ) * v.2 1 + 2 * v.2 2 := by
  intro NX v hv
  letI : X.left.Over S[K] := ⟨X.hom⟩
  haveI : IsProper (X.left ↘ S[K]) := by
    change IsProper X.hom
    infer_instance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hNotTop : topologicalKrullDim X.left ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType X.hom
  have hNotBot : topologicalKrullDim X.left ≠ ⊥ := by
    rw [topologicalKrullDim, Order.krullDim_ne_bot_iff]
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨⟨closure ({x} : Set X.left), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  let dimension := (topologicalKrullDim X.left).unbot hNotBot
  have hFinite : dimension ≠ ⊤ := by
    intro hTop
    apply hNotTop
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = ⊤
    rw [hTop]
    exact WithBot.coe_top
  let dimX := dimension.untop hFinite
  have hDim : topologicalKrullDim X.left = (dimX : WithBot ℕ∞) := by
    rw [← WithBot.coe_unbot (topologicalKrullDim X.left) hNotBot]
    change (dimension : WithBot ℕ∞) = _
    rw [← WithTop.coe_untop dimension hFinite]
    rfl
  haveI : SmoothOfRelativeDimension dimX (X.left ↘ S[K]) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom hDim
  exact gradingOfCurveMonomials_zero_apply dimX _ v hv

/-- In the equivariant curve lattice the weight of an element `(0, n)` is `4 n₀ + 2 r n₁ + 2 n₂`, and
the coordinates of a curve class of `W` have last entry `0`. -/
@[blueprint "equivariant_curve_lattice.lambda_directions"]
theorem equivariantCurveLattice_lambda_directions
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    (∀ v : NX × (Fin 3 → ℤ), v.1 = 0 →
      (equivariantCurveLattice R X I r hr hcodim model g).1.2.2.2 v =
        4 * v.2 0 + 2 * (r : ℤ) * v.2 1 + 2 * v.2 2) ∧
      ∀ δ, ((equivariantCurveLattice R X I r hr hcodim model g).1.2.1 δ).2 2 = 0 := by
  intro NX
  refine ⟨fun v hv => coordinatesAndCurveMonomials_weight_zero R X I r hr hcodim model g v hv,
    fun δ => ?_⟩
  exact congrFun (congrArg Prod.snd
    (coordinatesAndCurveMonomials_apply (K := K) R X I r hr hcodim model g δ)) 2

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
