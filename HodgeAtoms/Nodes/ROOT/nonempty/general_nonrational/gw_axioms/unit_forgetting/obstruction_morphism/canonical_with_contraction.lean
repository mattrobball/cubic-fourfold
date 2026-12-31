module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_canonical_compatibility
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
/-- The curve squares and bundle unit underlying the canonical comparison. -/
theorem forgettingCanonicalWithContraction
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
    D1.pot.IsBaseChangeCompatible E g1 r1 e1 ∧
          ∃ (P Q : StackInGroupoids.{0})
            (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q)
            (k₀ : StackInGroupoids.Hom Q (twoFibreProductStack p0 q0))
            (k₁ : StackInGroupoids.Hom P (twoFibreProductStack p1 q1))
            (t₀ : StackInGroupoids.Hom Q T) (t₁ : StackInGroupoids.Hom P T)
            (ρ : StackInGroupoids.Hom P Q),
            Nonempty (TwoCartesianSquareAt (Y := Q.toSchPseudofunctor)
              (fst p0 q0) g0 k₀ t₀) ∧
            Nonempty (TwoCartesianSquareAt (Y := P.toSchPseudofunctor)
              (fst p1 q1) g1 k₁ t₁) ∧
            Nonempty Cell(P,T; t₁,ρ.vcomp t₀) ∧
            Nonempty Cell(P,schemeStack Y; k₁.vcomp D1.F,ρ.vcomp (k₀.vcomp D0.F)) ∧
            ∀ (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))),
              SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) W →
              ∀ j : ℤ, IsIso ((derivedPullbackDirectImageAdjunction _ _
                (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj.unit.app
                  ((DerivedCategory.singleFunctor _ j).obj W)) := by
  intro Z0 z0 a0 V0 t0 l0 φ0 k0 Z1 z1 a1 V1 t1 l1 φ1 k1 R cellR θ ρ top hu
  obtain ⟨_,hV0,_⟩ := forgettingPresentationProperties d r0 q0 hT hD D0.hB D0.hC hd hq0
  obtain ⟨_,hV1,_⟩ := forgettingPresentationProperties d r1 q1 hT hD D1.hB D1.hC hd hq1
  obtain ⟨sq0,_⟩ := forgettingCurvePullback d r0 g0 p0 q0 e0
    (twoFibreProductStack p0 q0).isGroupoid M0.X.isGroupoid T.isGroupoid
  obtain ⟨sq1,_⟩ := forgettingCurvePullback d r1 g1 p1 q1 e1
    (twoFibreProductStack p1 q1).isGroupoid M1.X.isGroupoid T.isGroupoid
  exact ⟨forgettingCanonicalCompatibility y hT hD base d E hd b
    baseDim0 M0 p0 q0 D0 g0 r0 e0 hq0 br0 baseDim1 M1 p1 q1 D1 g1 r1 e1 hq1 br1 hOld
    R cellR top hu, V1,V0,hV1,hV0,k0,k1,t0,t1,ρ,⟨sq0⟩,⟨sq1⟩,
    ⟨(twoFibreProductLift_fstIso d z0 t1 (l1 ≫ R) θ).symm⟩,⟨top⟩,hu hV0 hV1⟩

end HodgeAtoms.Stack
