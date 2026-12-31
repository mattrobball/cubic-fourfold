module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The self-intersection of the exceptional divisor contributes one additional negative
hyperplane factor before evaluating the character of the fixed section. -/
@[blueprint "exceptional_slice_center_self_intersection"]
theorem exceptionalSliceCenterSelfIntersection
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData) [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z)
      (hcenterT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      let k := 2 * l.val + q + 2
      let B := borelApproximation (ComplexPoint Z[X,I]) k
      let pσ : Hℂ B 2 :=
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) 2 k (by omega)).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT 2).hom h.pHat)
      let φ := pull (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k) q (bZ q m)
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hcenterT k).hom
          (c.2.1 q l m) =
        -(B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
          ((singularCohomologyCupPower B pσ).val (l.val + 1)) φ) := by
  intro _ hσT hcenterT q l m
  obtain ⟨N, dT2, dCompact, wT2, wCompact, dReal, wReal, oD, oW, α, hkN, hjEmb, hcZ, hB⟩ :=
    actualSliceFamily_snd_centerRestriction_of_stageSelfIntersection X hX I r hr hcodim g h
      bX bZ hUnitX hUnitZ σ hσ hσT hcenterT q l m
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI := dT2
  letI := dCompact
  letI := wT2
  letI := wCompact
  letI := dReal
  letI := wReal
  have hA := equivariantGysin_selfIntersection_stage (2 * l.val + q) N hkN oD oW
    (Point.continuousMap (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant hjEmb
    (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
      ((2 * l.val + q) + 2) (2 * l.val + q) (by omega) (by omega)) α
  rw [hcZ]
  exact hB hA

end HodgeAtoms
