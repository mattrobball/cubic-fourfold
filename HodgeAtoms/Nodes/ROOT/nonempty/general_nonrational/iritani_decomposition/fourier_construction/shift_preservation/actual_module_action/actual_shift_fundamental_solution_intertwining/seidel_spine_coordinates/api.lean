module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_point
import HodgeAtoms.Nodes.«def».iritani.master_section_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api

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

/-- A point of the named component sends the point class pairing to k to the section class at k, for either unit weight. -/
@[blueprint "HodgeAtoms.seidelSpineCoordinates"]
theorem seidelSpineCoordinates
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (k : ℤ) (hk : k = -1 ∨ k = 1) (F : MasterFixedComponent) (hn : F ≠ .whole)
    (x : ComplexPoint (seidelMasterComponent g F).1) :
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
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1 h2 h3 σ = (k : ℂ)) →
      let p : ComplexPoint W[X,I] := x ≫ (seidelMasterComponent g F).2
      ∀ hp : ∀ t : ℂˣ, t • p = p,
        ∃ hβ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
              (fun t _ => (hp t).symm) 2)).hom σ ∈ borelGeneratedCurveSubgroup W[X,I],
          masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk ⟨_, hβ⟩) =
            masterSectionClass F k := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro σ hσ p hp
  let τ := if k = 1 then σ else -σ
  obtain ⟨hβ, hX, hZ, hXt⟩ := masterCurveCoordinates_section X I r hr hcodim g τ (by
    intro a b c
    dsimp only [τ]
    split
    · rename_i e
      rw [hσ, e, Int.cast_one]
    · rename_i ne
      rw [map_neg, hσ, hk.resolve_right ne, Int.cast_neg, Int.cast_one, neg_neg]) p hp
  have hc : masterCurveCoordinates X I r hr hcodim g (QuotientAddGroup.mk ⟨_, hβ⟩) =
      masterSectionClass F 1 := by
    cases F with
    | whole => exact (hn rfl).elim
    | X => rw [masterSectionClass_X]; exact hX ⟨x, rfl⟩
    | Z => rw [masterSectionClass_Z]; exact hZ ⟨x, rfl⟩
    | Xt =>
      rw [masterSectionClass_Xt]
      exact hXt ⟨fun ⟨y, hy⟩ => masterInfinity_ne_special g y x hy,
        fun ⟨z, hz⟩ => masterCenter_ne_special_all g z x hz⟩
  clear hX hZ hXt
  rcases hk with rfl | rfl
  · let v : borelGeneratedCurveSubgroup W[X,I] := ⟨_, hβ⟩
    have he : (-v).val = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
          (fun t _ => (hp t).symm) 2)).hom σ := by
      change -v.val = _
      simp only [v, τ, show (-1 : ℤ) ≠ 1 by decide, ite_false, map_neg, neg_neg]
    refine ⟨he ▸ (-v).property, ?_⟩
    rw [show (⟨_, _⟩ : borelGeneratedCurveSubgroup W[X,I]) = -v from Subtype.ext he.symm,
      QuotientAddGroup.mk_neg, map_neg, show masterCurveCoordinates X I r hr hcodim g
        (QuotientAddGroup.mk v) = _ from hc]
    apply (MasterCurveCoordinate.prodAddEquiv _).injective
    rw [map_neg]
    cases F <;> simp [masterSectionClass_X, masterSectionClass_Z, masterSectionClass_Xt,
      MasterCurveCoordinate.prodAddEquiv_apply]
    contradiction
  · exact ⟨hβ, hc⟩

end HodgeAtoms
