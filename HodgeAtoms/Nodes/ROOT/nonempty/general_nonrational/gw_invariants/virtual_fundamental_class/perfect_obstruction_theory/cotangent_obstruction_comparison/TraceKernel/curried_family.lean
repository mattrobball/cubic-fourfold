module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curry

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



/-- Assemble the testwise additive equivalences with a prescribed pairing and comparison. -/
theorem dmTraceKernel_curried_family
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (TY : DifferentialStackModules Y') (A : Der[U]) (E : Der[moduli.X])
    (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (hbij : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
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
            (Lr.map k ≫ e.inv.app E) ≫ Lt.map x))
    (pair : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ExactPairing V ((dmStackDerivedPullback r hU hD).obj A))
    (c : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ∀ (J : DifferentialStackModules X) (i : ℤ),
      let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
      let W := (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY ⊗ dmModulePullbackObj hT hD t J)
      V ⊗ (dmStackDerivedPullback t hT hD).obj B ≅ W) :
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
          ((ρ_ (Lr.obj A)).hom ≫ (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) ≫ (c T g J i).hom) := by
  have aux : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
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
      ∃ a : (Lg.obj E ⟶ B) ≃+ (𝟙_ Der[D] ⟶ W), ∀ x, a x =
        tensorLeftHomEquiv (𝟙_ Der[D]) V (Lr.obj A) (Lt.obj B)
          ((ρ_ (Lr.obj A)).hom ≫ (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) ≫ (c T g J i).hom := by
    intro T g X hT D hD r t e Lr Lt Lg V J hJ i B W
    letI : Lt.Additive := Stacks.CategoryTheory.ExactOnHom.additive_of_adjunction
      (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
        (Ret[X]) (Ret[D]) (inducedEtaleRingedToposMorphism t hT hD)).derivedAdj
    exact traceKernel_curry_equiv Lt (E := Lg.obj E) (B := B) (D := Lr.obj A)
      (V := V) (W := W) (Lr.map k ≫ e.inv.app E) (c T g J i) (hbij T g J hJ i)
  refine ⟨⟨fun T _ g J hJ i => (aux T g J hJ i).choose⟩, ?_⟩
  intro T _ g X hT D hD r t e Lr Lt Lg V J hJ i
  exact (aux T g J hJ i).choose_spec

end HodgeAtoms.Stack
