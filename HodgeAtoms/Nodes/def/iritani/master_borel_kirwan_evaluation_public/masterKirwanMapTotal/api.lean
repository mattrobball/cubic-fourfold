module

public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import all HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- On a pure degree-`k` Borel cohomology class, `masterKirwanMapTotal` applies `kirwanMapXTilde`
in degree `k`. -/
theorem masterKirwanMapTotal_apply_of (X : Over S) (I : X.left.IdealSheafData) (g : G[X,I])
    (h : DegenerationHyperplaneClasses g) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    ∀ (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k),
      masterKirwanMapTotal X I g h
          (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) q : Type)) k a) =
        DirectSum.of (fun q => ((TopCat.of (ComplexPoint Xt)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) k
          ((kirwanMapXTilde h k).hom a) := by
  dsimp only
  intro k a
  unfold masterKirwanMapTotal
  dsimp only
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
  rfl

end HodgeAtoms
