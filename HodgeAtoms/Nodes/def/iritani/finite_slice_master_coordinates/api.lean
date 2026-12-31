module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
import all HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

@[blueprint "finite_slice_master_coordinates_def"]
theorem finiteSliceMasterCoordinates_def
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N =
    (by
      classical
      letI : IsIntegral X.over.left := X.isIntegral
      letI : Smooth X.over.hom := X.smooth
      letI : ModObj (T).X W[X.over,I] := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
      let F := ComplexPoint W[X.over,I]
      let H := BorelCohomologyRing F ℂ
      letI : Module (Polynomial ℂ) H :=
        Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
      let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
        g h bX bZ
        (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
        (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      exact fun b α => (b.repr (slice.1 α).val).sum fun i p =>
        p.sum fun n a => Finsupp.single (i, n) a
    ) := by
  rfl

end HodgeAtoms
