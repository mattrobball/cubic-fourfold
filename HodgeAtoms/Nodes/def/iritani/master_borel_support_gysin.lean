module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant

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
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The `R`-linear equivariant Gysin maps of the three actual unstable supports in the
blowup chamber, for a commutative ring `R`. The third map includes pullback from `Z` to
the strict transform. -/
@[blueprint "master_borel_support_gysin"]
def masterBorelSupportGysin
    {R : Type} [CommRing R]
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
    let ZP := Z ⊗ Pline
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI := projectiveLineScalingProductAction Z
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint ZP) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul ZP
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    (BorelCohomologyRing (ComplexPoint Xt) R →ₗ[R] BorelCohomologyRing (ComplexPoint W) R) ×
    (BorelCohomologyRing (ComplexPoint X) R →ₗ[R] BorelCohomologyRing (ComplexPoint W) R) ×
    (BorelCohomologyRing (ComplexPoint Z) R →ₗ[R] BorelCohomologyRing (ComplexPoint W) R) := by
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let ZP := Z ⊗ Pline
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI := projectiveLineScalingProductAction Z
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul ZP
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  classical
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let pr1 : ZP ⟶ Z := Over.homMk maps.2 (fst Z Pline).w
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hC := H.choose_spec.choose
  have hiw := H.choose_spec.choose_spec.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let j : ZP ⟶ W := Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X I).symm)) hiw
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.1
  have hXt := hCharts.2.1
  have hZP := hCharts.2.2.1
  have hW := hCharts.2.2.2
  let q := Point.continuousMap pr1
  let eqXt := masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp)
  let eqX := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp)
  exact ⟨finiteBorelComplexGysin (d + r) (d + r + 1) (by omega) (Point.continuousMap g.special) eqXt hXt hW,
    finiteBorelComplexGysin (d + r) (d + r + 1) (by omega) (Point.continuousMap g.infinityComponent) eqX hX hW,
    (finiteBorelComplexGysin (d + 1) (d + r + 1) (by omega)
      (Point.continuousMap j) hj hZP hW).comp
      (borelCohomologyRingPullback (R := R) q hproj).toLinearMap⟩

end HodgeAtoms
