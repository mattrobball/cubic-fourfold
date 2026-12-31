module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_compatible_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_curve_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_presentation_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h3_curve_lift
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation:max "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


open TauCeti.Stack.twoFiberProduct in
/-- The canonical two successive pullbacks on each side reduce comparison
of the obstruction arrows to evaluation and the bundle unit. -/
theorem forgettingCanonicalCompatibility
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {T D : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hD : IsAlgebraicStack D)
    (base : StackInGroupoids.Hom T (schemeStack (Spec (CommRingCat.of ℂ))))
    (d : St T ⟶ St D) (E : RelativePerfectObstructionTheory d hT hD)
    (hd : IsRepresentableWith (fun _ _ _ => True) d)
    (b : St D ⟶ St (schemeStack S))
    (baseDim0 : ℤ) (M0 : StackOver S)
    {B0 C0 : StackInGroupoids.{0}}
    (p0 : St M0.X ⟶ St B0) (q0 : St C0 ⟶ St B0)
    {isTargetLift0 : StackInGroupoids.Hom C0 (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack p0 q0) (schemeStack Y) → Prop}
    (D0 : StableMapRelativePOTData (U := twoFibreProductStack p0 q0) y baseDim0 M0 p0 q0
      (fst p0 q0) (snd p0 q0) (iso p0 q0) isTargetLift0)
    (g0 : St T ⟶ St M0.X)
    (r0 : St D ⟶ St B0) (e0 : g0 ≫ p0 ≅ d ≫ r0)
    (hq0 : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q0)
    (br0 : b ≅ r0 ≫ D0.b)
    (baseDim1 : ℤ) (M1 : StackOver S)
    {B1 C1 : StackInGroupoids.{0}}
    (p1 : St M1.X ⟶ St B1) (q1 : St C1 ⟶ St B1)
    {isTargetLift1 : StackInGroupoids.Hom C1 (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack p1 q1) (schemeStack Y) → Prop}
    (D1 : StableMapRelativePOTData (U := twoFibreProductStack p1 q1) y baseDim1 M1 p1 q1
      (fst p1 q1) (snd p1 q1) (iso p1 q1) isTargetLift1)
    (g1 : St T ⟶ St M1.X)
    (r1 : St D ⟶ St B1) (e1 : g1 ≫ p1 ≅ d ≫ r1)
    (hq1 : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q1)
    (br1 : b ≅ r1 ≫ D1.b)
    (hOld : D0.pot.IsBaseChangeCompatible E g0 r0 e0) :
    let Z0 := twoFibreProductStack r0 q0
    let z0 : St Z0 ⟶ St D := fst r0 q0
    let a0 := snd r0 q0
    let V0 := twoFibreProductStack d z0
    let t0 : St V0 ⟶ St T := fst d z0
    let l0 : St V0 ⟶ St Z0 := snd d z0
    let φ0 := (α_ t0 g0 p0) ≪≫ whiskerLeftIso t0 e0 ≪≫ pullbackRightPullbackFstSquareIso r0 q0 d
    let k0 := lift p0 q0 (t0 ≫ g0) (l0 ≫ a0) φ0
    let Z1 := twoFibreProductStack r1 q1
    let z1 : St Z1 ⟶ St D := fst r1 q1
    let a1 := snd r1 q1
    let V1 := twoFibreProductStack d z1
    let t1 : St V1 ⟶ St T := fst d z1
    let l1 : St V1 ⟶ St Z1 := snd d z1
    let φ1 := (α_ t1 g1 p1) ≪≫ whiskerLeftIso t1 e1 ≪≫ pullbackRightPullbackFstSquareIso r1 q1 d
    let k1 := lift p1 q1 (t1 ≫ g1) (l1 ≫ a1) φ1
    ∀ (R : St Z1 ⟶ St Z0) (cellR : R ≫ z0 ≅ z1),
    let θ := iso d z1 ≪≫ (whiskerLeftIso l1 cellR).symm ≪≫ (α_ l1 R z0).symm
    let ρ := twoFibreProductLift d z0 t1 (l1 ≫ R) θ
    (k1 ≫ D1.F ≅ ρ ≫ k0 ≫ D0.F) →
    (∀ (hV0 : IsDeligneMumford V0) (hV1 : IsDeligneMumford V1)
      (W : Modules V0), SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[V0])) W →
      ∀ n : ℤ, IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hV0 hV1)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor (Modules V0) n).obj W))) →
    D1.pot.IsBaseChangeCompatible E g1 r1 e1 := by
  intro Z0 z0 a0 V0 t0 l0 φ0 k0 Z1 z1 a1 V1 t1 l1 φ1 k1 R cellR θ ρ top hu
  obtain ⟨hZ0,hV0,hl0,hc0⟩ := forgettingPresentationProperties d r0 q0 hT hD D0.hB D0.hC hd hq0
  obtain ⟨az0⟩ := hZ0.2
  obtain ⟨sq0,_,coh0⟩ := forgettingCurvePullback d r0 g0 p0 q0 e0
    (twoFibreProductStack p0 q0).isGroupoid M0.X.isGroupoid T.isGroupoid
  let w0 := liftCompSnd p0 q0 (t0 ≫ g0) (l0 ≫ a0) φ0
  obtain ⟨h0⟩ := D0.valid.2.1
  let bot0 : z0 ≫ b ≅ a0 ≫ D0.h := whiskerLeftIso z0 br0 ≪≫ (α_ z0 r0 D0.b).symm ≪≫
    whiskerRightIso (iso r0 q0) D0.b ≪≫ (α_ a0 q0 D0.b) ≪≫ whiskerLeftIso a0 h0
  let eg0 : (k0 ≫ D0.F) ≫ schemeStackMap y ≅ l0 ≫ z0 ≫ b :=
    (α_ k0 D0.F (schemeStackMap y)) ≪≫ whiskerLeftIso k0 D0.eF ≪≫
      (α_ k0 (snd p0 q0) D0.h).symm ≪≫ whiskerRightIso w0 D0.h ≪≫
      (α_ l0 a0 D0.h) ≪≫ whiskerLeftIso l0 bot0.symm
  obtain ⟨hZ1,hV1,hl1,hc1⟩ := forgettingPresentationProperties d r1 q1 hT hD D1.hB D1.hC hd hq1
  obtain ⟨az1⟩ := hZ1.2
  obtain ⟨sq1,_,coh1⟩ := forgettingCurvePullback d r1 g1 p1 q1 e1
    (twoFibreProductStack p1 q1).isGroupoid M1.X.isGroupoid T.isGroupoid
  let w1 := liftCompSnd p1 q1 (t1 ≫ g1) (l1 ≫ a1) φ1
  obtain ⟨h1⟩ := D1.valid.2.1
  let bot1 : z1 ≫ b ≅ a1 ≫ D1.h := whiskerLeftIso z1 br1 ≪≫ (α_ z1 r1 D1.b).symm ≪≫
    whiskerRightIso (iso r1 q1) D1.b ≪≫ (α_ a1 q1 D1.b) ≪≫ whiskerLeftIso a1 h1
  let eg1 : (k1 ≫ D1.F) ≫ schemeStackMap y ≅ l1 ≫ z1 ≫ b :=
    (α_ k1 D1.F (schemeStackMap y)) ≪≫ whiskerLeftIso k1 D1.eF ≪≫
      (α_ k1 (snd p1 q1) D1.h).symm ≪≫ whiskerRightIso w1 D1.h ≪≫
      (α_ l1 a1 D1.h) ≪≫ whiskerLeftIso l1 bot1.symm
  let e := twoFibreProductLift_fstIso d z0 t1 (l1 ≫ R) θ
  let commR := twoFibreProductLift_sndIso d z0 t1 (l1 ≫ R) θ
  let bot : z1 ≫ b ≅ R ≫ z0 ≫ b := whiskerRightIso cellR.symm b ≪≫ (α_ R z0 b)
  exact forgettingCompatibleDiagram y hT hD base d E
    baseDim0 M0 p0 q0 _ _ _ D0 g0 k0 t0 sq0 hV0 r0 e0
    baseDim1 M1 p1 q1 _ _ _ D1 g1 k1 t1 sq1 hV1 r1 e1
    ρ e hOld (hu hV0 hV1)
    hZ0 l0 z0 a0 w0 (iso d z0) (iso r0 q0).symm hl0 az0 _ _ eg0 (Iso.refl _) bot0 coh0 (hc0 _ _)
    hZ1 l1 z1 a1 w1 (iso d z1) (iso r1 q1).symm hl1 az1 _ _ eg1 (Iso.refl _) bot1 coh1 (hc1 _ _)
    R cellR commR top bot (forgettingCoherentCurveLift d z0 cellR (iso d z1))

end HodgeAtoms.Stack
