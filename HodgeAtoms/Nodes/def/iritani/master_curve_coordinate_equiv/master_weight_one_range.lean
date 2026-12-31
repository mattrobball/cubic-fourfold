module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.borel_point_weight_one_integral
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

/-- The cocharacter pairing on the master blowup has precisely integral image. -/
@[blueprint "master_weight_one_range"]
theorem masterWeightOneRange (X : Over Base) [AlgebraicGeometry.IsIntegral X.left]
    [IsProjective X.hom] (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∀ z : ℂ, (∃ β, weightOnePairing g β = z) ↔ ∃ m : ℤ, z = (m : ℂ) := by
  let : ModObj (Grp.X Ttor) W[X,I] := g.action
  let : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro z
  constructor
  · rintro ⟨β, rfl⟩
    refine QuotientAddGroup.induction_on β ?_
    intro h
    obtain ⟨_, _, _, ho, hm, hc, hp⟩ := weightOnePairing_proj g h
    rw [hp]
    exact borelPoint_weightOne_integral _ ho hm hc
  · rintro ⟨m, rfl⟩
    obtain ⟨x⟩ : Nonempty (ComplexPoint X) := inferInstance
    let w := Point.continuousMap g.infinityComponent x
    have hfix := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
    have hw : ∀ t : ℂˣ, t • w = w := fun t => (hfix t x).symm
    obtain ⟨σ, hσ⟩ := borelPoint_weightOne_pairing_generator
    let sec := borelApproximationMap (ContinuousMap.const PUnit.{1} w) (fun t _ => (hw t).symm) 2
    let b := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map sec).hom σ
    have hb : b ∈ borelGeneratedCurveSubgroup W[X,I] := by
      apply AddSubgroup.subset_closure
      exact Or.inr ⟨w, hw, σ, rfl⟩
    let h : borelGeneratedCurveSubgroup W[X,I] := ⟨b, hb⟩
    obtain ⟨_, _, _, ho, hm, hc, hp⟩ := weightOnePairing_proj g h
    have hcomp := (borelApproximationMap_const_comp_singularHomology_map_id w 2 2
      (fun t _ => (hw t).symm) (fun t y => Subsingleton.elim _ _)).2
    have hproj : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const (ComplexPoint W[X,I]) PUnit.unit)
          (fun t y => Subsingleton.elim _ _) 2)).hom h.1 = σ := by
      dsimp only [h, b, sec]
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, hcomp]
      rfl
    rw [hproj, hσ ho hm hc] at hp
    refine ⟨m • QuotientAddGroup.mk h, ?_⟩
    rw [map_zsmul, hp, zsmul_eq_mul, mul_one]

end HodgeAtoms
