module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Int.Interval
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_relative_offsets_public.giventalShift_relativeOffsets
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Abelian

import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_translation
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4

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
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "vec(" a ")" => (MasterCurveCoordinate.finAddEquiv _ (a))


/-- The fixed-component formula for the shift, with the common maximal-section monomial
removed, interpreted as an ample-energy-finite series. -/
def iritaniNormalizedShiftSeries
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (β :
      letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ)
      (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
      (masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
        ω) := by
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
  let βcoord := masterCurveCoordinates X I r hr hcodim g β
  let b := masterCocharacter βcoord
  let sections := masterSectionAndMaximalComponent X I r hr hcodim g (-b)
  let δX := βcoord + sections.sigmaX
  let δZ := βcoord + sections.sigmaZ
  let δXt := βcoord + sections.sigmaXt
  let δmax := βcoord + sections.sigmaMax
  let hrel := private_decl% (giventalShift_relativeOffsets X I r hr hcodim g βcoord)
  let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
  let eQW := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let relX : QW := ⟨vec(δX - δmax), hrel.2.2.2.2.1⟩
  let relZ : QW := ⟨vec(δZ - δmax), hrel.2.2.2.2.2.1⟩
  let relXt : QW := ⟨vec(δXt - δmax), hrel.2.2.2.2.2.2⟩
  let hId : ∃ c > (0 : ℝ), ∀ q : QW, eQW (AddMonoidHom.id QW q) = c * eQW q :=
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  let res := masterBorelRestrictionEquiv X I r hr hcodim g
  let prX : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
    (RingHom.fst _ _).comp res.toRingHom
  let prZ : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
    ((RingHom.fst _ _).comp (RingHom.snd _ _)).comp res.toRingHom
  let prXt : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
    ((RingHom.snd _ _).comp (RingHom.snd _ _)).comp res.toRingHom
  let series : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ) QW eQW :=
    localizedRationalGiventalToSeries X I r hr hcodim g ω f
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
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) factorX b).1.1
  let multZ : LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
    (iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)) factorZNeg b *
     iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ))
      factorZPos (-b)).1.1
  let multXt : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
    (iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ)) factorXt (-b)).1.1
  let transX := (localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) b).toRingHom
  let transZ := (localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) b).toRingHom
  let transXt := (localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) b).toRingHom
  let gX : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ) QW eQW :=
    TauCeti.NovikovSeries.single relX multX *
      TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
        (transX.comp prX) (AddMonoidHom.id QW) hId series
  let gZ : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ) QW eQW :=
    TauCeti.NovikovSeries.single relZ multZ *
      TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
        (transZ.comp prZ) (AddMonoidHom.id QW) hId series
  let gXt : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ) QW eQW :=
    TauCeti.NovikovSeries.single relXt multXt *
      TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
        (transXt.comp prXt) (AddMonoidHom.id QW) hId series
  -- Check support finiteness before specializing to the localized Borel rings.
  let assemble {A AX AZ AXt G : Type} [Zero A] [Zero AX] [Zero AZ] [Zero AXt]
      [AddZeroClass G] {N : G →+ ℝ} (recover : AX × AZ × AXt → A)
      (recoverZero : recover (0, 0, 0) = 0)
      (aX : TauCeti.NovikovSeries AX G N) (aZ : TauCeti.NovikovSeries AZ G N)
      (aXt : TauCeti.NovikovSeries AXt G N) : TauCeti.NovikovSeries A G N :=
    { coeff := fun q => recover (aX.coeff q, aZ.coeff q, aXt.coeff q)
      finite_lt := fun cutoff =>
        (((aX.finite_lt cutoff).union (aZ.finite_lt cutoff)).union (aXt.finite_lt cutoff)).subset
          fun q hq => by
            by_contra hmem
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and_or, not_not] at hmem
            have hx : aX.coeff q = 0 := hmem.1.1.resolve_right (not_not.mpr hq.2)
            have hz : aZ.coeff q = 0 := hmem.1.2.resolve_right (not_not.mpr hq.2)
            have hxt : aXt.coeff q = 0 := hmem.2.resolve_right (not_not.mpr hq.2)
            exact hq.1 ((congrArg recover (Prod.ext hx (Prod.ext hz hxt))).trans recoverZero) }
  exact assemble res.symm (map_zero res.symm) gX gZ gXt

/-- After restriction, each component is a translated coefficient map times one
fixed monomial. Only the existence of these monomials matters for finite support. -/
private theorem iritaniNormalizedShiftSeries_components
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (β :
      letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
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
    let βcoord := masterCurveCoordinates X I r hr hcodim g β
    let b := masterCocharacter βcoord
    let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
    let eQW := masterEffectiveEnergy X I r hr hcodim g
      (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
      ω
    let hId : ∃ c > (0 : ℝ), ∀ q : QW, eQW (AddMonoidHom.id QW q) = c * eQW q :=
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩
    let res := masterBorelRestrictionEquiv X I r hr hcodim g
    let prX : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
        LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
      (RingHom.fst _ _).comp res.toRingHom
    let prZ : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
        LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
      ((RingHom.fst _ _).comp (RingHom.snd _ _)).comp res.toRingHom
    let prXt : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
        LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
      ((RingHom.snd _ _).comp (RingHom.snd _ _)).comp res.toRingHom
    let series : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ) QW eQW :=
      localizedRationalGiventalToSeries X I r hr hcodim g ω f
    let transX := (localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) b).toRingHom
    let transZ := (localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) b).toRingHom
    let transXt := (localizedBorelTranslate (ComplexPoint Bl[X,I]) (fun _ _ => rfl) b).toRingHom
    ∃ (relX relZ relXt : QW)
      (multX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)
      (multZ : LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ)
      (multXt : LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ),
      let gX : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ) QW eQW :=
        TauCeti.NovikovSeries.single relX multX *
          TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
            (transX.comp prX) (AddMonoidHom.id QW) hId series
      let gZ : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ) QW eQW :=
        TauCeti.NovikovSeries.single relZ multZ *
          TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
            (transZ.comp prZ) (AddMonoidHom.id QW) hId series
      let gXt : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ) QW eQW :=
        TauCeti.NovikovSeries.single relXt multXt *
          TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
            (transXt.comp prXt) (AddMonoidHom.id QW) hId series
      ∀ q, res ((iritaniNormalizedShiftSeries X I r hr hcodim g ω β f).coeff q) =
        (gX.coeff q, gZ.coeff q, gXt.coeff q) := by
  exact ⟨_, _, _, _, _, _, fun q =>
    (masterBorelRestrictionEquiv X I r hr hcodim g).apply_symm_apply _⟩

/-- The normalized shift preserves the finite-total-degree locus. -/
theorem iritaniNormalizedShiftSeries_mem_range
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (β :
      letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    iritaniNormalizedShiftSeries X I r hr hcodim g ω β f ∈
      Set.range (localizedRationalGiventalToSeries X I r hr hcodim g ω) := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let βcoord := masterCurveCoordinates X I r hr hcodim g β
  let b := masterCocharacter βcoord
  let QW := (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1
  let eQW := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let hId : ∃ c > (0 : ℝ), ∀ q : QW, eQW (AddMonoidHom.id QW q) = c * eQW q :=
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  let res := masterBorelRestrictionEquiv X I r hr hcodim g
  let prX : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint X) ℂ :=
    (RingHom.fst _ _).comp res.toRingHom
  let prZ : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ :=
    ((RingHom.fst _ _).comp (RingHom.snd _ _)).comp res.toRingHom
  let prXt : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+*
      LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ :=
    ((RingHom.snd _ _).comp (RingHom.snd _ _)).comp res.toRingHom
  let series : TauCeti.NovikovSeries (LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ) QW eQW :=
    localizedRationalGiventalToSeries X I r hr hcodim g ω f
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let w : QW →+ ℤ := lattice.1.2.2.2.comp lattice.2.1.1.subtype
  let G := localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ
  let U := localizedBorelLoopDegree (ComplexPoint X) ℂ
  let V := localizedBorelLoopDegree (ComplexPoint Z[X,I]) ℂ
  let J := localizedBorelLoopDegree (ComplexPoint Bl[X,I]) ℂ
  have hrange := localizedRationalGiventalToSeries_range X I r hr hcodim g ω
  have hseries : series ∈ (totalDegreeNovikovToSeries eQW G w).range := by
    have h : series ∈ Set.range (localizedRationalGiventalToSeries X I r hr hcodim g ω) :=
      ⟨f, rfl⟩
    rw [hrange] at h
    exact h
  have graded (d : ℤ) (x : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ)
      (hx : x ∈ G d) : (res x).1 ∈ U d ∧ (res x).2.1 ∈ V d ∧ (res x).2.2 ∈ J d := by
    have he := (masterBorelRestrictionEquiv_apply X I r hr hcodim g x).trans
      (masterBorelRestrictionHom_apply X I g x)
    dsimp only [res]
    rw [he]
    exact ⟨localizedBorelPullback_mem_degree _ _ d x hx,
      localizedBorelPullback_mem_degree _ _ d x hx, localizedBorelPullback_mem_degree _ _ d x hx⟩
  -- No bound on the number of nonzero Novikov coefficients is required.
  have component (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (ht : ∀ (t : ℂˣ) (y : F), t • y = y)
      (pr : LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →+* LocalizedBorelLoopCohomology F ℂ)
      (hpr : ∀ d x, x ∈ G d → pr x ∈ localizedBorelLoopDegree F ℂ d)
      (q : QW) (m : LocalizedBorelLoopCohomology F ℂ) :
      TauCeti.NovikovSeries.single q m *
        TauCeti.NovikovSeries.mapRingHom (N := eQW) (N' := eQW)
          ((localizedBorelTranslate F ht b).toRingHom.comp pr) (AddMonoidHom.id QW) hId series ∈
        (totalDegreeNovikovToSeries eQW (localizedBorelLoopDegree F ℂ) w).range := by
    let H := localizedBorelLoopDegree F ℂ
    let φ := (localizedBorelTranslate F ht b).toRingHom.comp pr
    have hφ (d : ℤ) (x) (hx : x ∈ G d) : φ x ∈ H d :=
      localizedBorelTranslate_mem_degree F ht b d (pr x) (hpr d x hx)
    have hm := totalDegreeNovikovCompletion.single_mem_range
      (localizedBorelLoopDegree_isInternal F ℂ) eQW w q m
    have hmap := totalDegreeNovikovCompletion.map_mem_range H φ.toAddMonoidHom hφ hId hseries
    rw [TauCeti.NovikovSeries.mapRingHom_apply]
    exact mul_mem hm hmap
  obtain ⟨qX, qZ, qXt, mX, mZ, mXt, hcoeff⟩ :=
    iritaniNormalizedShiftSeries_components X I r hr hcodim g ω β f
  rw [hrange]
  change iritaniNormalizedShiftSeries X I r hr hcodim g ω β f ∈
    (totalDegreeNovikovToSeries eQW G w).range
  exact totalDegreeNovikov_recover_three w G U V J
    (localizedBorelLoopDegree_isInternal (ComplexPoint W[X,I]) ℂ)
    (localizedBorelLoopDegree_isInternal (ComplexPoint X) ℂ)
    (localizedBorelLoopDegree_isInternal (ComplexPoint Z[X,I]) ℂ)
    (localizedBorelLoopDegree_isInternal (ComplexPoint Bl[X,I]) ℂ)
    res.toRingEquiv graded (iritaniNormalizedShiftSeries X I r hr hcodim g ω β f) _ _ _ hcoeff
    (component (ComplexPoint X) (fun _ _ => rfl) prX (fun d x h => (graded d x h).1) qX mX)
    (component (ComplexPoint Z[X,I]) (fun _ _ => rfl) prZ (fun d x h => (graded d x h).2.1) qZ mZ)
    (component (ComplexPoint Bl[X,I]) (fun _ _ => rfl) prXt (fun d x h => (graded d x h).2.2) qXt mXt)

/-- Rational Givental shift operator `Ŝ^β : H_W^rat → Q^{δ_max} H_W^rat` on the localized rational
Givental space `def.iritani.localized_rational_givental_space` of the master blowup
`W = Bl_{Z × {0}}(X × ℙ¹)`.

Given an equivariant numerical curve class `β ∈ N₁^T(W)`, its coordinate image `(d, x, y, b)` under
`masterCurveCoordinates` determines the cocharacter `b` and, via `masterSectionAndMaximalComponent`
for `−b`, the ordinary offsets `δ_F = β + σ_F(−b)` on `F ∈ {X, Z, X̃}` and `δ_max = β + σ_max(−b)`,
with `δ_F − δ_max ∈ Q_W`. Under Borel localization `H^*_{T×ℂˣ}(W)_loc ≃ ∏_F H^*_{T×ℂˣ}(F)_loc`,
the operator applies on each fixed component the parameter translation `λ ↦ λ − b z`, multiplies by
the finite Chern multipliers for the normal weights (`−1` on `X`, `−1` on `N_{Z/X}` and `+1` on the
trivial line over `Z`, `+1` on `O_{X̃}(−D)` over `X̃`), multiplies by the effective relative Novikov
monomial `Q_W^{δ_F − δ_max}`, transports back through Borel localization, and attaches the common
maximal-section Novikov monomial `Q^{δ_max}`. -/
@[blueprint "iritani_givental_shift"]
def iritaniGiventalShift
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (β :
      letI : ModObj (Grp.X T) W[X,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
      EquivariantNumericalCurveGroup W[X,I])
    (f : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    let βcoord := masterCurveCoordinates X I r hr hcodim g β
    let b := masterCocharacter βcoord
    let sections := masterSectionAndMaximalComponent X I r hr hcodim g (-b)
    let δmax := βcoord + sections.sigmaMax
    let hrel := giventalShift_relativeOffsets X I r hr hcodim g βcoord
    let δmaxOrd : masterOrdinaryCoordinateSubgroup N₁[X] := ⟨vec(δmax), by
      change (vec(δmax)).2 2 = 0
      rw [MasterCurveCoordinate.finAddEquiv_apply]
      exact hrel.2.2.2.1⟩
    Set.range (fun h : localizedRationalGiventalSpace X I r hr hcodim g ω =>
      TauCeti.NovikovSeries.single δmaxOrd 1 *
        intoAmbientLocalizedGiventalSpace X I r hr hcodim g ω h) := by
  let normalized := (iritaniNormalizedShiftSeries_mem_range X I r hr hcodim g ω β f).choose
  exact Set.rangeFactorization _ normalized


end HodgeAtoms
