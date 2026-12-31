module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curry

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curried_family

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

/-- The testwise kernel bijections give an additive comparison family with
the transported target duality and flat single-complex tensor comparison. -/
theorem dmTraceKernel_canonical_family
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y') (E : Der[moduli.X])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π) :
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω)
    ∀ (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E),
    (∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hD g.left t).symm ≪≫
        (dmEtaleDerivedTwoMorphism hM hD (twoFibreProductComm π g.left)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hD π r
      let Lr := dmStackDerivedPullback r hU hD
      let Lt := dmStackDerivedPullback t hT hD
      let Lg := dmStackDerivedPullback g.left hM hT
      ∀ (J : DifferentialStackModules X), J.IsQuasicoherent → ∀ i : ℤ,
        Function.Bijective (fun x : Lg.obj E ⟶
          (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J =>
            (Lr.map k ≫ e.inv.app E) ≫ Lt.map x)) →
    let pair : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ExactPairing V ((dmStackDerivedPullback r hU hD).obj A) :=
      fun T g =>
        let g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X := g.left
        let D := twoFibreProductStack π g'
        let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g'
        let hD := dmStackFibreProduct_isDeligneMumford π g' hU hM
          (schemeStack_isDeligneMumford T.left)
        (@traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY).choose
    let c : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let W := dmModulePullbackObj hY hD (r.vcomp F) TY
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj W
      let G := modulePullback (Ret[X]) (Ret[D]) (inducedEtaleRingedToposMorphism t hT hD)
      ∀ i : ℤ, (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i) ⋙
        dmStackDerivedPullback t hT hD) ⋙ tensorLeft V ≅
          G ⋙ tensorLeft W ⋙ DerivedCategory.singleFunctor (DifferentialStackModules D) (-i) :=
      fun T g i =>
        (@dmTraceKernel_tensorComparison U moduli.X Y' (schemeStack T.left)
          π F g.left hM hU hY (schemeStack_isDeligneMumford T.left) TY hTY hc i).choose_spec.choose
    ∃ a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY,
    ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hD g.left t).symm ≪≫
        (dmEtaleDerivedTwoMorphism hM hD (twoFibreProductComm π g.left)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hD π r
      let Lr := dmStackDerivedPullback r hU hD
      let Lt := dmStackDerivedPullback t hT hD
      let Lg := dmStackDerivedPullback g.left hM hT
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ∀ (J : DifferentialStackModules X) (hJ : J.IsQuasicoherent) (i : ℤ),
      let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
      let W := (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY ⊗ dmModulePullbackObj hT hD t J)
      letI : ExactPairing V (Lr.obj A) := pair T g
      ∀ x : Lg.obj E ⟶ B, (a.equivAt T g J hJ i) x =
        (show 𝟙_ Der[D] ⟶ W from tensorLeftHomEquiv (𝟙_ Der[D]) V (Lr.obj A) (Lt.obj B)
          ((ρ_ (Lr.obj A)).hom ≫ (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) ≫
            ((c T g i).app J).hom) := by
  intro A k hbij pair c
  exact dmTraceKernel_curried_family moduli π F hU hM hY TY A E k hbij pair
    (fun T g J i => (c T g i).app J)

end HodgeAtoms.Stack
