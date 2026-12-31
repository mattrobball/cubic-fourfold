module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_target_geometry_public.masterTarget_borelStage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

/-- The second integral singular homology of the degree-two finite Borel model of the master
blowup is a finitely generated abelian group. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_finite"]
theorem masterNumericalPairingKernel_kernelTorsionFinite
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X Ttor) W := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    let B := borelApproximation (ComplexPoint W) 2
    Module.Finite ℤ ↥(AlgebraicTopology.Singular.Homology ℤ B 2) := by
  intro W B
  let Xv : SmoothProjectiveComplexVariety :=
    { scheme := X.left
      structureMap := X.hom
      isIntegral := inferInstance
      smooth := inferInstance
      projective := inferInstance }
  haveI : Smooth (I.subschemeι ≫ Xv.over.hom) := by
    change Smooth (I.subschemeι ≫ X.hom)
    infer_instance
  letI : ModObj (Grp.X Ttor) (EquivariantLoop.masterTarget Xv I) := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor)
      (ComplexPoint (EquivariantLoop.masterTarget Xv I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint (EquivariantLoop.masterTarget Xv I)) :=
    EquivariantLoop.masterTorusAction Xv I g
  letI : ContinuousSMul ℂˣ (ComplexPoint (EquivariantLoop.masterTarget Xv I)) :=
    EquivariantLoop.masterTorusAction_continuousSMul Xv I g
  change Module.Finite ℤ ↥(AlgebraicTopology.Singular.Homology ℤ
    (borelApproximation (ComplexPoint (EquivariantLoop.masterTarget Xv I)) 2) 2)
  have hstage := EquivariantLoop.masterTarget_borelStage Xv I r hr hcodim g
  obtain ⟨m, _hs, hBSM⟩ := hstage
  obtain ⟨hT2, hCompact, charts, _hrest⟩ := hBSM 2
  haveI : T2Space (borelApproximation (ComplexPoint (EquivariantLoop.masterTarget Xv I)) 2) :=
    hT2
  haveI : CompactSpace (borelApproximation (ComplexPoint (EquivariantLoop.masterTarget Xv I)) 2) :=
    hCompact
  haveI : ChartedSpace (Fin (m + 2) → ℂ)
      (borelApproximation (ComplexPoint (EquivariantLoop.masterTarget Xv I)) 2) := charts
  exact compact_integral_homology_finite (d := m + 2)
    (↥(borelApproximation (ComplexPoint (EquivariantLoop.masterTarget Xv I)) 2)) 2

end HodgeAtoms
