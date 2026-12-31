module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import all HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin

public section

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

/-- The third component of the supported pushforward is the finite Borel complex Gysin
pushforward along the inclusion of the strict transform `Z × ℙ¹ ↪ W`, precomposed with
pullback along the projection `Z × ℙ¹ → Z`. -/
theorem masterBorelSupportGysin_snd_snd_apply
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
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
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let p := ProjectiveSpace.toBase (Fin 2) S
    let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    letI : IsClosedImmersion zero :=
      isClosedImmersion_of_comp_eq_id p zero
        (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    let pr1 : ZP ⟶ Z := Over.homMk maps.2 (fst Z Pline).w
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let hC := H.choose_spec.choose
    let hiw := H.choose_spec.choose_spec.choose
    let hData := H.choose_spec.choose_spec.choose_spec
    let j : ZP ⟶ W := Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)) hiw
    let smooth := hData.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    ∀ c : BorelCohomologyRing (ComplexPoint Z) ℂ,
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2) c =
        ((finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
          (Point.continuousMap j) hData.1 hCharts.2.2.1 hCharts.2.2.2).comp
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1)
            hData.2.1).toLinearMap) c := by
  refine fun c => ?_
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := projectiveLineScalingProductAction Z[X,I]
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T)
      (ComplexPoint (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ
      (ComplexPoint (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let pr1 : (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ⟶ Z[X,I] :=
    Over.homMk maps.2 (fst Z[X,I] (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).w
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hC := H.choose_spec.choose
  have hiw := H.choose_spec.choose_spec.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let j : (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ⟶ W[X,I] :=
    Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm)) hiw
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  unfold masterBorelSupportGysin
  rfl

/-- The first component of the supported pushforward is the finite Borel complex Gysin
pushforward along the inclusion of the special fixed component `X̃ = Bl_Z X`. -/
theorem masterBorelSupportGysin_fst_apply
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let hData := H.choose_spec.choose_spec.choose_spec
    let smooth := hData.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    ∀ q : BorelCohomologyRing (ComplexPoint Bl[X,I]) ℂ,
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1) q =
        finiteBorelComplexGysin (R := ℂ) (d + r) (d + r + 1) (by omega)
          (Point.continuousMap g.special)
          (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
            (iF := g.special) (by simp))
          hCharts.2.1 hCharts.2.2.2 q := by
  refine fun q => ?_
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  unfold masterBorelSupportGysin
  rfl

end HodgeAtoms
