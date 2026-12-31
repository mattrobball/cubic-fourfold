module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_outside_special_point

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Coordinates of the section class at a fixed point `p` of the master blowup, for an integral
class of the Borel construction of a point that pairs to one with the weight-one line: the class
is zero in `N₁(X)`, has cocharacter one, and its two divisor coordinates are `-1` or `0`
according to whether `p` lies on the component at infinity or on the center. -/
@[blueprint "master_section_coordinates"]
theorem masterCurveCoordinates_section
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)),
      (∀ (h1 : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (h2 : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (h3 : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1 h2 h3 σ = 1) →
      ∀ (p : ComplexPoint W[X,I]) (hp : ∀ t : ℂˣ, t • p = p),
        ∃ hβ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
              (fun t _ => (hp t).symm) 2)).hom σ ∈ borelGeneratedCurveSubgroup W[X,I],
          ((∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x = p) →
            masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk ⟨_, hβ⟩) =
              .mk 0 (-1) 0 1) ∧
          ((∃ z, Point.continuousMap g.centerComponent z = p) →
            masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk ⟨_, hβ⟩) =
              .mk 0 0 (-1) 1) ∧
          ((¬ (∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x = p) ∧
              ¬ ∃ z, Point.continuousMap g.centerComponent z = p) →
            masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk ⟨_, hβ⟩) =
              .mk 0 0 0 1) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  refine fun σ hσ p hp => ?_
  have hspec := Classical.choose_spec (master_curve_coordinate_equiv X I r hr hcodim g)
  obtain ⟨hβ, hc1, hc2, hc3⟩ := hspec.2.2.1 p hp σ
  let cv : borelGeneratedCurveSubgroup W[X,I] := ⟨_, hβ⟩
  have hw := hspec.1 (QuotientAddGroup.mk cv)
  let v := masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk cv)
  have hv := congrFun (masterCurveCoordinates_prod X I r hr hcodim g) (QuotientAddGroup.mk cv)
  have hv' : (v.curveDegree, v.infinityDegree, v.exceptionalDegree, v.cocharacter) = _ :=
    (MasterCurveCoordinate.prodAddEquiv_apply v).symm.trans hv
  -- the last coordinate is one
  obtain ⟨_, _, _, ho, hmu, hc, h⟩ := weightOnePairing_proj g cv
  have hproj : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (borelApproximationMap (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
        (fun t y => Subsingleton.elim _ _) 2)).hom cv.1 = σ := by
    have hcomp := (borelApproximationMap_const_comp_singularHomology_map_id p 2 2
      (fun t _ => (hp t).symm) (fun t y => Subsingleton.elim _ _)).2
    dsimp only [cv]
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, hcomp]
    rfl
  rw [hproj, hσ ho hmu hc] at h
  have hm : v.cocharacter = 1 := by
    have h1 := (congrArg (fun q : _ × ℤ × ℤ × ℤ => ((q.2.2.2 : ℤ) : ℂ)) hv').trans (hw.trans h)
    exact_mod_cast h1
  have hn : v.cocharacter = _ := congrArg (fun q : _ × ℤ × ℤ × ℤ => q.2.2.2) hv'
  have hd : v.curveDegree = 0 := (congrArg (fun q : _ × ℤ × ℤ × ℤ => q.1) hv').trans hc1
  have hk := (congrArg (fun q : _ × ℤ × ℤ × ℤ => q.2.1) hv').trans hc2
  have hl := (congrArg (fun q : _ × ℤ × ℤ × ℤ => q.2.2.1) hv').trans hc3
  dsimp only at hk hl
  rw [← hn, hm] at hk hl
  have hrec : ∀ a b : ℤ, v.infinityDegree = a → v.exceptionalDegree = b → v = .mk 0 a b 1 := by
    intro a b ha hb
    apply (MasterCurveCoordinate.prodAddEquiv _).injective
    rw [MasterCurveCoordinate.prodAddEquiv_apply, MasterCurveCoordinate.prodAddEquiv_apply, hd,
      hm, ha, hb]
  have hdisj : (∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x = p) →
      ¬ ∃ z, Point.continuousMap g.centerComponent z = p := by
    rintro ⟨x, hx⟩ ⟨z, hz⟩
    exact masterInfinity_ne_center g x z (hx.trans hz.symm)
  refine ⟨hβ, fun hi => ?_, fun hz => ?_, fun hn => ?_⟩
  · exact hrec _ _ (hk.trans (ite_eq_left hi)) (hl.trans (ite_eq_right (hdisj hi)))
  · exact hrec _ _ (hk.trans (ite_eq_right fun hi => hdisj hi hz)) (hl.trans (ite_eq_left hz))
  · exact hrec _ _ (hk.trans (ite_eq_right hn.1)) (hl.trans (ite_eq_right hn.2))

/-- Some complex point of the special component lies neither at infinity nor on the center. -/
@[blueprint "master_special_point_off_other_components"]
theorem exists_special_point_off_components
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∃ b : ComplexPoint Bl[X,I],
      ¬ (∃ x : ComplexPoint X, Point.continuousMap g.infinityComponent x =
        Point.continuousMap g.special b) ∧
      ¬ ∃ z, Point.continuousMap g.centerComponent z = Point.continuousMap g.special b := by
  obtain ⟨x, b, hb, hx⟩ := masterOutsideSpecialPoint X I r hr hcodim
  refine ⟨b, fun ⟨y, hy⟩ => masterInfinity_ne_special g y b hy, fun ⟨z, hz⟩ =>
    masterCenter_ne_special g z b ?_ hz⟩
  have hu : x.underlying = x.left (IsLocalRing.closedPoint ℂ) :=
    SpecToEquivOfLocalRing_apply_fst X.left (CommRingCat.of ℂ) x.left
  rw [show b ≫ (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) = x from hb, ← hu]
  exact hx

end HodgeAtoms
