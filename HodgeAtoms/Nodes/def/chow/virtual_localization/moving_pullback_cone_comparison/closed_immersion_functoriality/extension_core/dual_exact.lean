module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_ends
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_lift
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
  structureSheafCommRing monoidalInternalDualComparison Sheaf.modulePullbackMonoidal in
@[blueprint "HodgeAtoms.coneSpecialization_dualExact"]
theorem coneSpecialization_dualExact
    {k : Type} [Field k] {W M : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (w : StackOver.Hom W M)
    (B : StackFiniteLocallyFreeModule M.X) (X : DifferentialStackModules M.X)
    (hX : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) X)
    (δ : (SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ X.dual)
    (Y : DifferentialStackModules W.X)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) Y)
    (N : StackFiniteLocallyFreeModule W.X)
    (P : DifferentialStackModules W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    let F := Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
    ∀ (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) (F.obj X))
      (f : F.obj X ⟶ Y)
      (g : Y ⟶ P) (zero : f ≫ g = 0)
      (_ : (ShortComplex.mk f g zero).ShortExact),
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison W.X).hom
    ∀ (A : StackFiniteLocallyFreeModule W.X)
      (a : R.obj (stackFiniteLocallyFree_toEtale A) ≅ (Y).dual),
    let Q := stackFiniteLocallyFree_pullback (Z := W.X) (Y := M.X) w.left B
    let U := stackFiniteLocallyFree_pullback (Z := W.X) (Y := W.X) (𝟙 W.X.toSchPseudofunctor) N
    let _m := Sheaf.modulePullbackMonoidal (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
    ∃ (j : U.carrier ⟶ A.carrier) (p' : A.carrier ⟶ Q.carrier) (_ : j ≫ p' = 0)
      (z : stackFiniteLocallyFree_toEtaleMap j ≫ stackFiniteLocallyFree_toEtaleMap p' = 0)
      (eN : R.obj (stackFiniteLocallyFree_toEtale U) ≅ P.dual)
      (eQ : R.obj (stackFiniteLocallyFree_toEtale Q) ≅ (F.obj X).dual),
      (ShortComplex.mk _ _ z).ShortExact ∧
      R.map (stackFiniteLocallyFree_toEtaleMap j) ≫ a.hom =
        eN.hom ≫ (MonoidalClosed.pre g).app (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))) ∧
      R.map (stackFiniteLocallyFree_toEtaleMap p') ≫ eQ.hom =
        a.hom ≫ (MonoidalClosed.pre f).app (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))) ∧
      stackFiniteLocallyFree_etalePullbackComparison w.left hM.1 hW.1 B ≫ eQ.hom =
        F.map δ.hom ≫ monoidalInternalDualComparison F X := by
  intro F h₁ f g zero hs R A a Q U _m
  have sub := coneSpecialization_dualSub (W := W.X) hW.1 N P ε
  let u := sub.2.some
  have quot := coneSpecialization_dualQuotient (W := W.X) (M := M.X) hW.1 hM.1 w.left B X hX δ
  let q' := quot.choose
  have lift := coneSpecialization_dualLift (k := k) (W := W) hW U A Q
    (ShortComplex.mk f g zero) hs h₁ hY sub.1 u a q'
  let j := lift.choose
  let p' := lift.choose_spec.choose
  have h := lift.choose_spec.choose_spec
  have rest := h.choose_spec.choose_spec
  refine ⟨j,p',h.choose,h.choose_spec.choose,u,q',rest.1,rest.2.1,rest.2.2,?_⟩
  exact quot.choose_spec
end HodgeAtoms
