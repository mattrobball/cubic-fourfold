module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_xi_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

variable
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

/-- The operator conclusion for `ops.curveDerivation` with the two coordinate
characters: if `χX c = expX c` and `χY c = expY c + expS c` (as complex numbers)
for `c` in the curve monoid, then the derivations with `a`-weight `0` kill `z`,
`a` and every bulk coordinate `b i`, send `Q c` to `expX c • Q c`, resp.
`(expY c + expS c) • Q c`, kill `Q cq` whenever `expX cq = 0` and
`expY cq + expS cq = 0` (in particular the `q = yS⁻¹` monomial, whose
`expY + expS` is `1 + (-1) = 0`, and every pure `Q^d` monomial), and satisfy
the Leibniz rule. This is the general `LaurentConeBulkOperators` part of
`divisor_directions_child1`, with no divisor geometry assumed. -/
theorem divisorDirections_curveDerivation_coordinate_weights
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T}
    {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (χX χY : C →+ ℂ) (expX expY expS : C → ℤ)
    (hχX : ∀ c, χX c = ((expX c : ℤ) : ℂ))
    (hχY : ∀ c, χY c = (((expY c + expS c : ℤ)) : ℂ)) :
    ops.curveDerivation χX 0 z = 0 ∧ ops.curveDerivation χX 0 a = 0 ∧
      (∀ i, ops.curveDerivation χX 0 (b i) = 0) ∧
    ops.curveDerivation χY 0 z = 0 ∧ ops.curveDerivation χY 0 a = 0 ∧
      (∀ i, ops.curveDerivation χY 0 (b i) = 0) ∧
    (∀ c, ops.curveDerivation χX 0 (Q c) = ((expX c : ℤ) : ℂ) • Q c) ∧
    (∀ c, ops.curveDerivation χY 0 (Q c) =
      (((expY c + expS c : ℤ)) : ℂ) • Q c) ∧
    (∀ cq : C, expX cq = 0 → expY cq + expS cq = 0 →
      ops.curveDerivation χX 0 (Q cq) = 0 ∧
        ops.curveDerivation χY 0 (Q cq) = 0) ∧
    (∀ f g : T, ops.curveDerivation χX 0 (f * g) =
      ops.curveDerivation χX 0 f * g + f * ops.curveDerivation χX 0 g) ∧
    (∀ f g : T, ops.curveDerivation χY 0 (f * g) =
      ops.curveDerivation χY 0 f * g + f * ops.curveDerivation χY 0 g) := by
  have hQX : ∀ c, ops.curveDerivation χX 0 (Q c) = ((expX c : ℤ) : ℂ) • Q c := by
    intro c
    rw [ops.curveDerivation_Q, hχX c]
  have hQY : ∀ c, ops.curveDerivation χY 0 (Q c) =
      (((expY c + expS c : ℤ)) : ℂ) • Q c := by
    intro c
    rw [ops.curveDerivation_Q, hχY c]
  refine ⟨ops.curveDerivation_z χX 0, ?_, fun i => ops.curveDerivation_b χX 0 i,
    ops.curveDerivation_z χY 0, ?_, fun i => ops.curveDerivation_b χY 0 i,
    hQX, hQY, ?_, fun f g => ops.curveDerivation_mul χX 0 f g,
    fun f g => ops.curveDerivation_mul χY 0 f g⟩
  · rw [ops.curveDerivation_a]; simp
  · rw [ops.curveDerivation_a]; simp
  · intro cq hcqX hcqY
    constructor
    · rw [hQX cq, hcqX]; simp
    · rw [hQY cq, hcqY]; simp

set_option cleanup.letToHave false in
/-- Divisor directions `x∂_x`, `y∂_y` in Iritani's proof of Proposition `prop:xy`
(arXiv:2307.13555v3, lines 3128-3134), on the actual master data for the pair
`X, Z = V(I)` of codimension `r ≥ 2`: `W = Bl_{Z × {0}}(X × ℙ¹)`, the lattice
`L = N₁(X) ⊕ ℤ³` and monomials `Q^d x^k y^l S^m` of `equivariantCurveLattice`
(`lat`, with `Q_W = lat.2.1.1 = c(M_W)`), `𝔮 = y S⁻¹` (the `a`-coordinate of a
presented Laurent system `ops` is a ramified root of `𝔮`), the pairing
`weight ξ = ⟨ξ, (d,k,l,m)⟩` on `L` given by `masterNumericalCharacter` composed
with the inverse of `masterCurveCoordinates` (the `divisorPairing` component of
`masterGeometricData`), and the monomial derivations `ops.curveDerivation` of
`LaurentConeBulkOperators` in the coefficient algebra `𝔸`.

There is a class `ξX = [X]` in `H_T²(W)` (the fibre `X × {∞}`, restricting to
`-λ` on the infinity component and to `0` on `X̃` and `Z`), and with
`[D̂] = classD` the equivariant first Chern class of the deformation divisor
from `hKir` and `λ = lam`, the pairings are the coordinate characters
`⟨[X], (d,k,l,m)⟩ = k` and `⟨λ - [D̂], (d,k,l,m)⟩ = l + m`; hence their
restrictions `χ` to `Q_W` (from `divisorChild4Weights`) are `k` and `l + m`,
and their `a`-weights `w` are `0`.

For every presented Laurent system `ops` on `𝔸`, put
`Dx = ops.curveDerivation (χ ξX) (w ξX)` and
`Dy = ops.curveDerivation (χ (λ - [D̂])) (w (λ - [D̂]))`. Then `Dx` and `Dy`
are the partial derivatives `x∂_x`, `y∂_y` in the coordinates `(Q, x, y, 𝔮)`
with `Q` and `𝔮` held fixed: they kill `z`, `a` (hence `𝔮`), every bulk
coordinate `b i`, and every pure `Q^d` monomial, and on `Q c` for
`c = (d,k,l,m) ∈ Q_W` they multiply by `k`, resp. `l + m`. In the
`Ŝ = (Q,x,y,S)` coordinates this is
`Dx = (0,1,0,0) · Ŝ∂_Ŝ = [X] · Ŝ∂_Ŝ` and
`Dy = (0,0,1,1) · Ŝ∂_Ŝ = (λ - [D̂]) · Ŝ∂_Ŝ`: `Dx`, resp. `Dy`, equals
`ops.curveDerivation` with the `(0,1,0,0)`, resp. `(0,0,1,1)`, coordinate
character on `Q_W` and weight `0` on `a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1"]
theorem divisor_directions_child1 :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
    let W := W[X.over,I]
    let Xt := Bl[X.over,I]
    let C := Z[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint C) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint C))
    letI := trivialTorusAction_continuousSMul (ComplexPoint C)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let Wbl : Over Base := Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
    let actBl : ModObj (Grp.X Ttor) Wbl :=
      letI := gKir.action
      letI : IsMonHom (Iso.refl (Grp.X Ttor)).hom := show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X Ttor)) (masterBlowupIso X.over I)
    letI : ModObj (Grp.X Ttor) Wbl := actBl
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
    let core := topologicalLineBundleOnPoints Wbl
      (gKir.deformationCartier.toInvertibleSheaf.dual).obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        (gKir.deformationCartier.toInvertibleSheaf.dual).obj)
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        hKir.analyticDivisor.lift hKir.analyticDivisor.lift_one hKir.analyticDivisor.lift_mul
        hKir.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X.over I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X.over I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ gKir.action.smul) ≫
          (masterBlowupIso X.over I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X.over I).hom) ≫
          ((𝟙 (Grp.X Ttor) ⊗ₘ (masterBlowupIso X.over I).inv) ≫ gKir.action.smul ≫ (masterBlowupIso X.over I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso 2)
        classDBl
    let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      (borelLambda (ComplexPoint W) ℂ) 2
    let ρrest := masterBorelRestriction (R := ℂ) X.over I gKir
    let rX := (AddMonoidHom.fst _ _).comp ρrest.toRingHom.toAddMonoidHom
    let rZ := (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let rXt := (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W ξ
        (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
        ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
    let weights := divisorChild4Weights X I r hr hcodim (masterDegenerationGeometryStandard gKir) gKir
    let χ := weights.2.1
    let w := weights.2.2
    let coordX : (NX × (Fin 3 → ℤ)) →+ ℂ :=
      { toFun := fun d => ((d.2 0 : ℤ) : ℂ)
        map_zero' := by simp
        map_add' := by intro x y; simp }
    let coordY : (NX × (Fin 3 → ℤ)) →+ ℂ :=
      { toFun := fun d => (((d.2 1 + d.2 2 : ℤ)) : ℂ)
        map_zero' := by simp
        map_add' := by intro x y; simp; ring }
    ∃ ξX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      rX (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) =
        -borelLambda (ComplexPoint X.over) ℂ ∧
      rZ (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      rXt (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      (∀ d, weight ξX d = ((d.2 0 : ℤ) : ℂ)) ∧
      (∀ d, weight (lam - classD) d = (((d.2 1 + d.2 2 : ℤ)) : ℂ)) ∧
      weight ξX = coordX ∧
      weight (lam - classD) = coordY ∧
      (∀ c : lat.2.1.1, χ ξX c = ((c.val.2 0 : ℤ) : ℂ)) ∧
      (∀ c : lat.2.1.1, χ (lam - classD) c = (((c.val.2 1 + c.val.2 2 : ℤ)) : ℂ)) ∧
      w ξX = 0 ∧
      w (lam - classD) = 0 ∧
      ∀ (τtop : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸)
        (b : {k : ℕ // 0 < k} → 𝔸)
        (ops : @LaurentConeBulkOperators 𝔸 _ _ τtop lat.2.1.1 _ db z a Q b),
        letI : TopologicalSpace 𝔸 := τtop
        let Dx := ops.curveDerivation (χ ξX) (w ξX)
        let Dy := ops.curveDerivation (χ (lam - classD)) (w (lam - classD))
        Dx = ops.curveDerivation (coordX.comp lat.2.1.1.subtype) 0 ∧
        Dy = ops.curveDerivation (coordY.comp lat.2.1.1.subtype) 0 ∧
        Dx z = 0 ∧ Dx a = 0 ∧ (∀ i, Dx (b i) = 0) ∧
        Dy z = 0 ∧ Dy a = 0 ∧ (∀ i, Dy (b i) = 0) ∧
        (∀ c : lat.2.1.1, Dx (Q c) = ((c.val.2 0 : ℤ) : ℂ) • Q c) ∧
        (∀ c : lat.2.1.1, Dy (Q c) = (((c.val.2 1 + c.val.2 2 : ℤ)) : ℂ) • Q c) ∧
        (∀ c : lat.2.1.1, c.val.2 = 0 → Dx (Q c) = 0 ∧ Dy (Q c) = 0) ∧
        (∀ c : lat.2.1.1, c.val = (0, ![0, 1, -1]) → Dx (Q c) = 0 ∧ Dy (Q c) = 0) ∧
        (∀ f g : 𝔸, Dx (f * g) = Dx f * g + f * Dx g) ∧
        (∀ f g : 𝔸, Dy (f * g) = Dy f * g + f * Dy g) := by
  intro lat W Xt C Wbl actBl core classDBl heqIso classD lam ρrest rX rZ rXt NX unpack
    weight weights χ w coordX coordY
  obtain ⟨ξX, hξXrX, hξXrZ, hξXrXt, hξXw⟩ :=
    divisorDirections_child1_xi_weight (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (gKir := gKir) (hK := hKir)
  have hlamw := divisorDirections_child1_lam_weight (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (gKir := gKir) (hKir := hKir)
  have hχwX := divisorChild4Weights_chi_w X I r hr hcodim
    (masterDegenerationGeometryStandard gKir) gKir ξX
  have hχwY := divisorChild4Weights_chi_w X I r hr hcodim
    (masterDegenerationGeometryStandard gKir) gKir (lam - classD)
  have hχξX : ∀ c : lat.2.1.1, χ ξX c = ((c.val.2 0 : ℤ) : ℂ) := by
    intro c
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.1 ξX) c = _
    rw [hχwX.1]
    exact hξXw c.val
  have hχlam : ∀ c : lat.2.1.1, χ (lam - classD) c =
      (((c.val.2 1 + c.val.2 2 : ℤ)) : ℂ) := by
    intro c
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.1 (lam - classD)) c = _
    rw [hχwY.1]
    exact hlamw c.val
  have hwξX : w ξX = 0 := by
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.2 ξX) = 0
    rw [hχwX.2]
    have h0 : weight ξX (0, ![0, -1, 1]) = 0 := by
      have h := hξXw (0, ![0, -1, 1])
      rw [show (((![0, -1, 1] (0 : Fin 3) : ℤ)) : ℂ) = 0 by simp] at h
      exact h
    exact div_eq_zero_iff.mpr (Or.inl h0)
  have hwlam : w (lam - classD) = 0 := by
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.2 (lam - classD)) = 0
    rw [hχwY.2]
    have h0 : weight (lam - classD) (0, ![0, -1, 1]) = 0 := by
      have h := hlamw (0, ![0, -1, 1])
      rw [show (((![0, -1, 1] (1 : Fin 3) + ![0, -1, 1] (2 : Fin 3) : ℤ)) : ℂ) = 0 by simp] at h
      exact h
    exact div_eq_zero_iff.mpr (Or.inl h0)
  have hweightX : weight ξX = coordX :=
    AddMonoidHom.ext fun d => hξXw d
  have hweightY : weight (lam - classD) = coordY :=
    AddMonoidHom.ext fun d => hlamw d
  refine ⟨ξX, hξXrX, hξXrZ, hξXrXt, hξXw, hlamw, hweightX, hweightY, hχξX, hχlam,
    hwξX, hwlam, ?_⟩
  intro τtop z a Q b ops Dx Dy
  have hχXeq : χ ξX = coordX.comp lat.2.1.1.subtype :=
    AddMonoidHom.ext fun c => hχξX c
  have hχYeq : χ (lam - classD) = coordY.comp lat.2.1.1.subtype :=
    AddMonoidHom.ext fun c => hχlam c
  obtain ⟨hXz, hXa, hXb, hYz, hYa, hYb, hXQ, hYQ, hkill, hXL, hYL⟩ :=
    divisorDirections_curveDerivation_coordinate_weights ops (χ ξX) (χ (lam - classD))
      (fun c => c.val.2 0) (fun c => c.val.2 1) (fun c => c.val.2 2) hχξX hχlam
  have hDx0 : Dx = ops.curveDerivation (χ ξX) 0 := by
    show ops.curveDerivation (χ ξX) (w ξX) = ops.curveDerivation (χ ξX) 0
    rw [hwξX]
  have hDy0 : Dy = ops.curveDerivation (χ (lam - classD)) 0 := by
    show ops.curveDerivation (χ (lam - classD)) (w (lam - classD)) =
      ops.curveDerivation (χ (lam - classD)) 0
    rw [hwlam]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ops.curveDerivation (χ ξX) (w ξX) =
      ops.curveDerivation (coordX.comp lat.2.1.1.subtype) 0
    rw [hχXeq, hwξX]
  · show ops.curveDerivation (χ (lam - classD)) (w (lam - classD)) =
      ops.curveDerivation (coordY.comp lat.2.1.1.subtype) 0
    rw [hχYeq, hwlam]
  · rw [hDx0]; exact hXz
  · rw [hDx0]; exact hXa
  · intro i; rw [hDx0]; exact hXb i
  · rw [hDy0]; exact hYz
  · rw [hDy0]; exact hYa
  · intro i; rw [hDy0]; exact hYb i
  · intro c; rw [hDx0]; exact hXQ c
  · intro c; rw [hDy0]; exact hYQ c
  · intro c hc
    rw [hDx0, hDy0]
    exact hkill c (by rw [hc]; rfl) (by rw [hc]; simp)
  · intro c hc
    rw [hDx0, hDy0]
    exact hkill c (by rw [hc]; rfl) (by rw [hc]; norm_num)
  · intro f g; rw [hDx0]; exact hXL f g
  · intro f g; rw [hDy0]; exact hYL f g

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions
