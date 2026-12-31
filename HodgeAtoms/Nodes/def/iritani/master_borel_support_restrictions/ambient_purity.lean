module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- Before restriction, the special and central support maps take the unit to
classes in degrees two and twice the codimension of the original centre. -/
theorem masterBorelSupportGysin_ambient_purity
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let P := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
    let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)
    (∃ c : A 2, P.1 1 = DirectSum.of A 2 c) ∧
      (∃ a : A (2 * r), P.2.2 1 = DirectSum.of A (2 * r) a) := by
  intro W Xt Z P A
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  have unit (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
      ∃ a : borelCohomology (ModuleCat.of ℂ ℂ) Y 0,
        (1 : BorelCohomologyRing Y ℂ) = DirectSum.lof ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 0 a := by
    refine ⟨DirectSum.component ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
      0 (1 : BorelCohomologyRing Y ℂ), ?_⟩
    rw [DirectSum.lof_eq_of, ← DirectSum.of_zero_one]
    congr 1
  constructor
  · obtain ⟨x, hx⟩ := unit (ComplexPoint Xt)
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let smooth := H.choose_spec.choose_spec.choose_spec.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    have h := finiteBorelComplexGysin_lof (R := ℂ) (d + r) (d + r + 1) (by omega)
      (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp))
      hCharts.2.1 hCharts.2.2.2 0 x
    rw [show 0 + 2 * (d + r + 1 - (d + r)) = 2 by omega] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    rw [hx]
    exact (masterBorelSupportGysin_fst_apply X I r hr hcodim g _).trans hv
  · obtain ⟨x, hx⟩ := unit (ComplexPoint Z)
    have h := masterBorelSupportGysin_snd_snd_lof (R := ℂ) X I r hr hcodim g 0 x
    rw [zero_add] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    rw [hx]
    exact hv

end HodgeAtoms
