module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.shift_components

@[expose] public noncomputable section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry BigOperators MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A candidate output `o` in the ambient Laurent-Novikov space satisfies the pure-cocharacter
fixed-restriction formulas for `k` and the rational Givental series `f`: it lies in the offset
`x^(min 0 k)` times the image of the rational space, and its ordinary Novikov coefficients restrict
on `X`, `Z` and `X̃` to the normal Chern multipliers times translation by `k` of the shifted input
coefficients. -/
@[no_expose, blueprint "master_pure_cocharacter_fixed_restrictions_spec"]
def MasterPureCocharacterFixedRestrictionsSpec
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (k : ℤ) (f : localizedRationalGiventalSpace X I r hr hcodim g ω)
    (o : ambientLocalizedGiventalSpace X I r hr hcodim g ω) : Prop :=
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.2.2.choose_spec.unit
    let multX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX k).1.1
    let multZ : LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg k *
       iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))
        factorZPos (-k)).1.1
    let multXt : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-k)).1.1
    let input := intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω f
    let output := o
    let restriction := masterBorelRestrictionHom X I g
    let x (j : ℤ) : masterOrdinaryCoordinateSubgroup N₁[X] := ⟨(0, ![j, 0, 0]), rfl⟩
    let y (j : ℤ) : masterOrdinaryCoordinateSubgroup N₁[X] := ⟨(0, ![0, j, 0]), rfl⟩
    (∃ h : localizedRationalGiventalSpace X I r hr hcodim g ω,
      output = TauCeti.NovikovSeries.single (x (min 0 k)) 1 *
        intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h) ∧
    ∀ d : masterOrdinaryCoordinateSubgroup N₁[X],
      (restriction (output.coeff d)).1 = multX *
        localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) k
          (restriction (input.coeff (d - x k))).1 ∧
      (restriction (output.coeff d)).2.1 = multZ *
        localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) k
          (restriction (input.coeff (d - y k))).2.1 ∧
      (restriction (output.coeff d)).2.2 = multXt *
        localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k
          (restriction (input.coeff d)).2.2

/-- The pure cocharacter shift on the master blowup, tested on each ordinary
Novikov coefficient after restriction to its three actual fixed components. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions"]
theorem masterPureCocharacterFixedRestrictions
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (k : ℤ) (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    MasterPureCocharacterFixedRestrictionsSpec X I r hr hcodim g ω k f
      (iritaniGiventalShift X I r hr hcodim g ω
        ((masterCurveCoordinates X I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) f).val := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  have hβ : masterCurveCoordinates X I r hr hcodim g
      ((masterCurveCoordinates X I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) =
      MasterCurveCoordinate.mk 0 0 0 k := AddEquiv.apply_symm_apply _ _
  obtain ⟨hX, hZ, hXt, hM, -⟩ := masterSectionAndMaximalComponent_formulas X I r hr hcodim g (-k)
  have hvec (x y : ℤ) : ((0, ![x, y, 0]) : N₁[X] × (Fin 3 → ℤ)) =
      MasterCurveCoordinate.finAddEquiv _ (MasterCurveCoordinate.mk 0 0 0 k +
        MasterCurveCoordinate.mk 0 x y (-k)) := by
    rw [map_add, MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply]
    refine Prod.ext (add_zero _).symm ?_
    funext i
    fin_cases i <;> simp
  refine (iritaniGiventalShift_components X I r hr hcodim g ω _ f k (congrArg _ hβ)
    ⟨(0, ![k, 0, 0]), rfl⟩ ⟨(0, ![0, k, 0]), rfl⟩ 0 ⟨(0, ![min 0 k, 0, 0]), rfl⟩
    ?_ ?_ ?_ ?_).imp id fun h d => ?_
  · rw [hβ, hX, neg_neg]
    exact hvec k 0
  · rw [hβ, hZ, neg_neg]
    exact hvec 0 k
  · rw [hβ, hXt, ← hvec 0 0]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  · rw [hβ, hM, neg_neg, min_comm]
    exact hvec _ 0
  · have hd := h d
    rw [sub_zero] at hd
    exact hd

end HodgeAtoms

end
