module

public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
import all HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- Value on a homogeneous element of a graded map assembled from components of degree two,
after a map of degree zero. -/
private theorem toModule_comp_lof {A A' B : ℕ → Type} [∀ k, AddCommGroup (A k)]
    [∀ k, Module ℂ (A k)] [∀ k, AddCommGroup (A' k)] [∀ k, Module ℂ (A' k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (G : ∀ k, A k →ₗ[ℂ] B (k + 2)) (P : DirectSum ℕ A' →ₗ[ℂ] DirectSum ℕ A) (k : ℕ) (β : A' k)
    (a : A k) (hP : P (DirectSum.lof ℂ ℕ A' k β) = DirectSum.lof ℂ ℕ A k a) :
    ((DirectSum.toModule ℂ ℕ (DirectSum ℕ B)
      fun k => (DirectSum.lof ℂ ℕ B (k + 2)).comp (G k)).comp P) (DirectSum.lof ℂ ℕ A' k β) =
      DirectSum.lof ℂ ℕ B (k + 2) (G k a) := by
  rw [LinearMap.comp_apply, hP, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The restriction along an equivariant map depends only on the map. -/
private theorem borelRestriction_congr {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f f' : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hf' : ∀ (t : ℂˣ) (y : Y), f' (t • y) = t • f' y) (h : f = f') (k : ℕ)
    (β : borelCohomology (ModuleCat.of ℂ ℂ) Y' k) :
    (borelRestriction (ModuleCat.of ℂ ℂ) f hf k).hom β =
      (borelRestriction (ModuleCat.of ℂ ℂ) f' hf' k).hom β := by
  subst h; rfl

set_option cleanup.letToHave false in
/-- Homogeneous computation of the exceptional Gysin pullback: on a pure
degree-`k` class it is the degree-`k + 2` stage Gysin pushforward of the
pullback along any exceptional projection with the defining left component. -/
theorem masterBorelExceptionalGysinPullback_lof
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (π : D̂[X,I] ⟶ Z[X,I])
    (hπleft : π.left = ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∀ (hπT : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
        Point.continuousMap π (t • y) = t • Point.continuousMap π y) (k : ℕ)
      (β : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k),
      let stage := degenerationBorelStageGeometryData X hX I r hr hcodim g h
      let data := stage.2.2.2 (k + 2)
      letI := data.1
      letI := data.2.1
      letI := data.2.2.1
      letI := data.2.2.2.1
      letI := data.2.2.2.2.1
      letI := data.2.2.2.2.2.1
      letI := data.2.2.2.2.2.2.1
      letI := data.2.2.2.2.2.2.2.1
      letI := complexChartRealCharts (stage.1 + (k + 2))
        (borelApproximation (ComplexPoint D̂[X,I]) (k + 2))
      letI := complexChartRealCharts (stage.1 + (k + 2) + 1)
        (borelApproximation (ComplexPoint W[X,I]) (k + 2))
      masterBorelExceptionalGysinPullback X hX I r hr hcodim g h
          (DirectSum.lof ℂ ℕ _ k β) =
        DirectSum.lof ℂ ℕ _ (k + 2)
          ((equivariantComplexGysinPushforward k (stage.1 + (k + 2))
            (complexChartTauOrientationData (stage.1 + (k + 2))
              (borelApproximation (ComplexPoint D̂[X,I]) (k + 2)))
            (complexChartTauOrientationData (stage.1 + (k + 2) + 1)
              (borelApproximation (ComplexPoint W[X,I]) (k + 2)))
            (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant
            (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) k (k + 2) k
              (by omega) (by omega))).hom
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap π) hπT k).hom β)) := by
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  refine fun hπT k β => ?_
  refine toModule_comp_lof
    (A' := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type))
    _ _ k β _ ?_
  refine (@borelCohomologyRingPullback_apply_of _ _ _ _ _ _ _ _ _ _ _ _ k β).trans
    (congrArg _ ?_)
  exact @borelRestriction_congr _ _ _ _ _ _ _ _ _ _ _ hπT
    (congrArg Point.continuousMap (Over.OverMorphism.ext hπleft.symm)) k β

end HodgeAtoms
