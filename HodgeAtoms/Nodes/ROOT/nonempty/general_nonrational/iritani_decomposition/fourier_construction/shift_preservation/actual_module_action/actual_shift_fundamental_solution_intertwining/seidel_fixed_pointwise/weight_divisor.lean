module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.borel_point_weight_one_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- A divisor of the projected Borel homology class divides its integral
weight. This detects primitive projected classes without a sign convention. -/
theorem masterSeidelProjection_dvd {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (h : borelGeneratedCurveSubgroup W[X,I]) (k d : ℤ)
      (z : Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      equivariantWeightOnePairing W[X,I] (QuotientAddGroup.mk h) = (k : ℂ) →
      homologyMap ℤ 2 (borelApproximationMap (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
        (fun _ _ => Subsingleton.elim _ _) 2) h.val = d • z → d ∣ k := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro h k d z hw hd
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  obtain ⟨_, _, _, h1, hm, hc, hp⟩ := weightOnePairing_proj g h
  obtain ⟨m, he⟩ := borelPoint_weightOne_integral z h1 hm hc
  let p := borelApproximationMap (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
    (fun _ _ => Subsingleton.elim _ _) 2
  let χ := equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1 hm hc
  have hx : (k : ℂ) = χ (homologyMap ℤ 2 p h.val) := by
    rw [equivariantWeightOnePairing_eq_weightOnePairing g] at hw
    exact hw.symm.trans hp
  change χ z = (m : ℂ) at he
  change homologyMap ℤ 2 p h.val = d • z at hd
  rw [hd, map_zsmul, he, zsmul_eq_mul] at hx
  exact ⟨m, Int.cast_injective (α := ℂ) (by rw [Int.cast_mul]; exact hx)⟩

end HodgeAtoms
