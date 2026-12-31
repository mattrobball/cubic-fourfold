module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_square
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
local notation "Oet[" X "]" => TauCeti.SheafOfModules.ringCatSheaf (Ret[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_value"]
def dmTraceKernel_value
    {M U Y T P : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (g : StackInGroupoids.Hom T M) (r : StackInGroupoids.Hom P U) (t : StackInGroupoids.Hom P T)
    (c : Cell(P, M; r.vcomp π, t.vcomp g))
    (Ω TY : DifferentialStackModules Y) (E : Der[M])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω)]
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (hW : _root_.Flat.{1} (Ret[P]) (dmModulePullbackObj hY hP (r.vcomp F) TY))
    (J : DifferentialStackModules T) (i : ℤ) (x : dmExtGroup hM hT g E J i) :
    dmCohomGroup hY hT hP (r.vcomp F) t TY J i :=
  let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g t).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM hP c).symm ≪≫
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
  let R := dmStackDerivedPullback r hU hP
  let L := dmStackDerivedPullback t hT hP
  let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
  let W := dmModulePullbackObj hY hP (r.vcomp F) TY
  let V := (S₀[P]).obj W
  let B := (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J
  letI : ExactPairing V (R.obj A) := (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
  tensorLeftHomEquiv (𝟙_ Der[P]) V (R.obj A) (L.obj B)
    ((ρ_ (R.obj A)).hom ≫ (R.map k ≫ e.inv.app E) ≫ L.map x) ≫
      flatSingleTensorCoefficientMap (Ret[P]) W hW (-i) (dmModulePullbackObj hT hP t J)
        (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) (-i) J)

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_value_baseChange"]
theorem dmTraceKernel_value_baseChange
    {M U Y T T₁ P P₁ : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (g : StackInGroupoids.Hom T M) (u : StackInGroupoids.Hom T₁ T)
    (r : StackInGroupoids.Hom P U) (r₁ : StackInGroupoids.Hom P₁ U)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (c : Cell(P, M; r.vcomp π, t.vcomp g))
    (c₁ : Cell(P₁, M; r₁.vcomp π, t₁.vcomp (u.vcomp g)))
    (er : Cell(P₁, U; v.vcomp r, r₁))
    (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (hc : Bicategory.whiskerRight (B := SchPseudofunctor.{0}) er.hom π ≫ c₁.hom ≫
          (Pseudofunctor.StrongTrans.associator t₁ u g).inv =
        (Pseudofunctor.StrongTrans.associator v r π).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{0}) v c.hom ≫
          (Pseudofunctor.StrongTrans.associator v t g).inv ≫
          Bicategory.whiskerRight (B := SchPseudofunctor.{0}) et.hom g)
    (Ω TY : DifferentialStackModules Y) (E : Der[M])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω)]
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (hW : _root_.Flat.{1} (Ret[P]) (dmModulePullbackObj hY hP (r.vcomp F) TY))
    (hW₁ : _root_.Flat.{1} (Ret[P₁]) (dmModulePullbackObj hY hP₁ (r₁.vcomp F) TY))
    (J : DifferentialStackModules T) (i : ℤ) (x : dmExtGroup hM hT g E J i) :
    let ef := (Pseudofunctor.StrongTrans.associator v r F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F
    dmTraceKernel_value hM hU hY hT₁ hP₁ π F (u.vcomp g) r₁ t₁ c₁ Ω TY E hΩ hTY k hW₁
      (dmModulePullbackObj hT hT₁ u J) i (dmExtBaseChangeMap hM hT hT₁ g u E J i x) =
    dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u (r.vcomp F) (r₁.vcomp F) t t₁ v ef et TY J i
      (dmTraceKernel_value hM hU hY hT hP π F g r t c Ω TY E hΩ hTY k hW J i x) := by
  let ef := (Pseudofunctor.StrongTrans.associator v r F).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er F
  exact @dmTraceKernel_baseChange_of_squares M Y T T₁ P P₁
    hM hY hT hT₁ hP hP₁ g u (r.vcomp F) (r₁.vcomp F) t t₁ v ef et E TY J i x
    ((dmDerivedPullbackCompIso t v hT hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hT hP₁ et ≪≫
      dmDerivedPullbackCompIso u t₁ hT hT₁ hP₁) _ _ _ _
    (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
    (@traceKernel_test_pairing Y U P₁ F r₁ hY hU hP₁ Ω TY hΩ hTY pairY).choose
    _ _ _ _ _ _
    (dmTraceKernel_pairing_square hY hU hP hP₁ F r r₁ v er Ω TY hΩ hTY)
    (dmTraceKernel_kernel_square hM hU hT hT₁ hP hP₁ π g u r r₁ t t₁ v c c₁ er et hc E _ k)
    (dmTraceKernel_tensor_square hY hT hT₁ hP hP₁ u (r.vcomp F) (r₁.vcomp F)
      t t₁ v ef et TY J i hW hW₁)

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_formula_at"]
theorem dmTraceKernel_formula_at
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y') (E : Der[moduli.X])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π)
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY)
    (h : IsTraceKernelFamily moduli π F hU hM hY Ω TY E hΩ hTY hc k a)
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (J : DifferentialStackModules (schemeStack T.left)) (hJ : J.IsQuasicoherent) (i : ℤ)
    (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i) :
    let hT := schemeStack_isDeligneMumford T.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let r : StackInGroupoids.Hom (twoFibreProductStack π g.left) U := TauCeti.Stack.twoFiberProduct.fst π g.left
    let t : StackInGroupoids.Hom (twoFibreProductStack π g.left) (schemeStack T.left) :=
      TauCeti.Stack.twoFiberProduct.snd π g.left
    let H := dmTraceKernel_tensorComparison π F g.left hM hU hY hT TY hTY hc i
    (a.equivAt T g J hJ i) x =
      dmTraceKernel_value hM hU hY hT hP π F g.left r t (twoFibreProductComm π g.left)
        Ω TY E hΩ hTY k H.choose J i x := by
  intro hT hP r t H
  refine (h.formula T g J hJ i x).trans ?_
  exact congrArg (fun m => _ ≫ m)
    (dmTraceKernel_tensor_test_eq (inducedEtaleRingedToposMorphism t hT hP)
      (dmModulePullbackObj hY hP (r.vcomp F) TY) (-i) H J)

end HodgeAtoms.Stack
