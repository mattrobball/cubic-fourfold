module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.section_from_core
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.kernel_from_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Existence of the coordinate isomorphism `N_1^T(W) ≃+ N_1(X) × ℤ × ℤ × ℤ` for the
equivariant numerical curve group of the master blowup `W`, identifying:
1. the last coordinate `m` with the cocharacter pairing `weightOnePairing g`;
2. the image of every fibre curve class `f : C ⟶ W` with the ordinary numerical coordinate
   `(pr₁_* φ̂_* δ, [X] · δ, -[D̂] · δ, 0)` of `numericalCurveClassOfMap w f.left`;
3. the image of a fixed-point Borel section with cocharacter `m` has zero ordinary
   pushforward to `X`. Its two divisor coordinates are the fibre weights of `O(X_∞)`
   and `O(-D̂)` at the fixed point, each multiplied by `m`.
4. the kernel of the cocharacter coordinate `m` with the ordinary subgroup `masterOrdinarySubgroup g`. -/
@[blueprint "master_curve_coordinate_equiv"]
theorem master_curve_coordinate_equiv
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let c := (blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ e : EquivariantNumericalCurveGroup W[X,I] ≃+ (NX × ℤ × ℤ × ℤ),
      (∀ β, ((e β).2.2.2 : ℂ) = weightOnePairing g β) ∧
      (∀ (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
          [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ W[X,I]),
        let δ := numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I))
        e (masterFibreCurveClass W[X,I] C f) = ((c δ).1, (c δ).2 0, (c δ).2 1, 0)) ∧
      (∀ (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p)
          (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)),
        let secMap := borelApproximationMap (ContinuousMap.const PUnit.{1} p)
          (fun t _ => (hp t).symm) 2
        let β := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map secMap).hom σ
        ∃ hβ : β ∈ borelGeneratedCurveSubgroup W[X,I],
          let coords := e (QuotientAddGroup.mk ⟨β, hβ⟩)
          let m := coords.2.2.2
          let atInfinity := p ∈ Set.range (Point.map g.infinityComponent)
          let atCenter := p ∈ Set.range (Point.map g.centerComponent)
          coords.1 = 0 ∧
            coords.2.1 = @ite ℤ atInfinity (Classical.propDecidable atInfinity) (-m) 0 ∧
            coords.2.2.1 = @ite ℤ atCenter (Classical.propDecidable atCenter) (-m) 0) ∧
      (∀ β, (e β).2.2.2 = 0 ↔ β ∈ masterOrdinarySubgroup g) := by
  obtain ⟨e, hwt, hcurve, hsection⟩ := master_curve_coordinate_equiv_section_from_core
    X I r hr hcodim g
  have hkernel := master_curve_coordinate_equiv_kernel_from_core
    X I r hr hcodim g e hwt hcurve hsection
  exact ⟨e, hwt, hcurve, hsection, hkernel⟩

end HodgeAtoms
