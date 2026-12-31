module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- The lattice coordinate of a fibre curve class in the master blowup, in the product
coordinates `N₁(X) × (Fin 3 → ℤ)`. -/
theorem masterFibreCurveClass_pack
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left]
    (f : C ⟶ W[X,I]) [IsProper (masterBlowup X I).hom] :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    let w := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom
    letI : IsProper w := masterBlowup_blowUpπ_comp_hom_isProper X I
    let cδ := (equivariantCurveLattice ℂ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1
      (numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I)))
    MasterCurveCoordinate.finAddEquiv _ (masterCurveCoordinates X I r hr hcodim g
      (masterFibreCurveClass W[X,I] C f)) =
      (cδ.1, ![cδ.2 0, cδ.2 1, 0]) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let w := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom
  letI : IsProper w := masterBlowup_blowUpπ_comp_hom_isProper X I
  let cδ := (equivariantCurveLattice ℂ X I r hr hcodim
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1
    (numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I)))
  let e := Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g)
  have he := Classical.choose_spec (master_curve_coordinate_equiv X I r hr hcodim g)
  have hfib := he.2.1 C f
  have hprod' : MasterCurveCoordinate.prodAddEquiv _
      (masterCurveCoordinates X I r hr hcodim g
        (masterFibreCurveClass W[X,I] C f)) =
      e (masterFibreCurveClass W[X,I] C f) :=
    congrFun (masterCurveCoordinates_prod X I r hr hcodim g)
      (masterFibreCurveClass W[X,I] C f)
  have hcoord : masterCurveCoordinates X I r hr hcodim g
      (masterFibreCurveClass W[X,I] C f) =
      MasterCurveCoordinate.mk cδ.1 (cδ.2 0) (cδ.2 1) 0 := by
    apply (MasterCurveCoordinate.prodAddEquiv _).injective
    rw [hprod', MasterCurveCoordinate.prodAddEquiv_apply]
    change e (masterFibreCurveClass W[X,I] C f) =
      (cδ.1, cδ.2 0, cδ.2 1, 0)
    rw [hfib]
    rfl
  rw [hcoord, MasterCurveCoordinate.finAddEquiv_apply]

end HodgeAtoms
