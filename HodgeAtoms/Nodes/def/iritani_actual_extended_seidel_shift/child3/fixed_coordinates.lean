module

public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "Tℂ" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The pushforward of an arbitrary integral Borel point class at a fixed point
has one of the three section coordinates, indexed by its own cocharacter. -/
theorem masterFixedPointSectionCoordinates
    (X : Over Sℂ) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (p : ComplexPoint W[X,I]) (hp : ∀ u : ℂˣ, u • p = p)
      (σ : Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      let secMap := borelApproximationMap (ContinuousMap.const PUnit.{1} p)
        (fun t _ => (hp t).symm) 2
      ∃ b : borelGeneratedCurveSubgroup W[X,I],
        b.val = Singular.homologyMap ℤ 2 secMap σ ∧
        let a := masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk b)
        let m := a.cocharacter
        (a = MasterCurveCoordinate.mk 0 (-m) 0 m ∨
         a = MasterCurveCoordinate.mk 0 0 (-m) m ∨
         a = MasterCurveCoordinate.mk 0 0 0 m) := by
  classical
  let _ : ModObj (Grp.X Tℂ) W[X,I] := g.action
  let _ : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
  let _ : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let _ : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let e := masterCurveCoordinates X I r hr hcodim g
  let eProd := Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g)
  have he := Classical.choose_spec (master_curve_coordinate_equiv X I r hr hcodim g)
  obtain ⟨_, _, he_sec, _⟩ := he
  intro p hp σ secMap
  obtain ⟨hb,h1,h2,h3⟩ := he_sec p hp σ
  let b : borelGeneratedCurveSubgroup W[X,I] := ⟨Singular.homologyMap ℤ 2 secMap σ, hb⟩
  refine ⟨b,rfl,?_⟩
  let β : EquivariantNumericalCurveGroup W[X,I] := QuotientAddGroup.mk b
  have hprod := congrFun (masterCurveCoordinates_prod X I r hr hcodim g) β
  have hprod : ((e β).curveDegree, (e β).infinityDegree, (e β).exceptionalDegree,
      (e β).cocharacter) = eProd β := by
    simpa only [Function.comp_apply, MasterCurveCoordinate.prodAddEquiv_apply] using hprod
  change (eProd β).1 = 0 at h1
  change (eProd β).2.1 =
    @ite ℤ (p ∈ Set.range (Point.map g.infinityComponent)) (Classical.propDecidable _)
      (-(eProd β).2.2.2) 0 at h2
  change (eProd β).2.2.1 =
    @ite ℤ (p ∈ Set.range (Point.map g.centerComponent)) (Classical.propDecidable _)
      (-(eProd β).2.2.2) 0 at h3
  rw [← hprod] at h1 h2 h3
  by_cases hi : p ∈ Set.range (Point.map g.infinityComponent)
  · have hc : p ∉ Set.range (Point.map g.centerComponent) := by
      obtain ⟨x,hx⟩ := hi
      rintro ⟨z,hz⟩
      exact masterInfinity_ne_center g x z (hx.trans hz.symm)
    rw [ite_eq_left hi] at h2
    rw [ite_eq_right hc] at h3
    exact Or.inl (MasterCurveCoordinate.ext h1 h2 h3 rfl)
  rw [ite_eq_right hi] at h2
  right
  by_cases hc : p ∈ Set.range (Point.map g.centerComponent)
  · rw [ite_eq_left hc] at h3
    exact Or.inl (MasterCurveCoordinate.ext h1 h2 h3 rfl)
  rw [ite_eq_right hc] at h3
  exact Or.inr (MasterCurveCoordinate.ext h1 h2 h3 rfl)

end HodgeAtoms
