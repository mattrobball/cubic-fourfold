module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.Grp.Zero

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable (S G) {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable (hX : IsDeligneMumford X)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]

/-- Reindex a derived object along equal stack morphisms. -/
noncomputable def dmStackDerivedPullbackEqualityAppIso
    {Y Z : StackInGroupoids.{u}}
    (f g : StackInGroupoids.Hom Y Z)
    (h : f = g) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (HodgeAtoms.Stack.DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (HodgeAtoms.Stack.DifferentialStackModules Y)]
    (E : DerivedCategory (HodgeAtoms.Stack.DifferentialStackModules Z)) :
    (dmStackDerivedPullback f hZ hY).obj E ≅
      (dmStackDerivedPullback g hZ hY).obj E :=
  (dmEtaleDerivedTwoMorphism hZ hY (eqToIso h)).app E

/-- The composite of the two action-groupoid face pullbacks of an isomorphism
between the projection and action pullbacks. -/
noncomputable def actionGroupoidCocycleIso
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : DerivedCategory (HodgeAtoms.Stack.DifferentialStackModules X))
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G
      ⟨X, toBase⟩).X)
    (hDerivedProd : HasDerivedCategory.{u + 1}
      (HodgeAtoms.Stack.DifferentialStackModules
        (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X))
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    (hDerivedTriple : HasDerivedCategory.{u + 1}
      (HodgeAtoms.Stack.DifferentialStackModules (tripDom (G := G) toBase)))
    (faceDropAction :
      Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul =
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
            (S := S) (G := G) ⟨X, toBase⟩))
    (descentIso :
      letI := hDerivedProd
      (dmStackDerivedPullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj E ≅
        (dmStackDerivedPullback action.smul hX hProd).obj E) :
    letI := hDerivedTriple
    (dmStackDerivedPullback action.mulWhisker hProd hTriple).obj
        ((dmStackDerivedPullback
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
            (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj E) ≅
      (dmStackDerivedPullback action.mulWhisker hProd hTriple).obj
        ((dmStackDerivedPullback action.smul hX hProd).obj E) := by
  letI := hDerivedProd
  letI := hDerivedTriple
  let p := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
    (S := S) (G := G) ⟨X, toBase⟩
  let d₀ := action.faceDrop
  let d₁ := action.mulWhisker
  let d₂ := Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker
  let c₀ := (dmDerivedPullbackCompIso p d₀ hX hProd hTriple).app E
  let c₁ := (dmDerivedPullbackCompIso p d₁ hX hProd hTriple).app E
  let c₂ := (dmDerivedPullbackCompIso p d₂ hX hProd hTriple).app E
  let a₀ := (dmDerivedPullbackCompIso action.smul d₀ hX hProd hTriple).app E
  let a₂ := (dmDerivedPullbackCompIso action.smul d₂ hX hProd hTriple).app E
  let a₁ := (dmDerivedPullbackCompIso action.smul d₁ hX hProd hTriple).app E
  let hStart :
      Pseudofunctor.StrongTrans.vcomp d₁ p =
        Pseudofunctor.StrongTrans.vcomp d₀ p :=
    action.mulWhisker_snd.trans action.faceDrop_snd.symm
  let hMiddle :
      Pseudofunctor.StrongTrans.vcomp d₀ action.smul =
        Pseudofunctor.StrongTrans.vcomp d₂ p :=
    faceDropAction
  let hEnd :
      Pseudofunctor.StrongTrans.vcomp d₂ action.smul =
        Pseudofunctor.StrongTrans.vcomp d₁ action.smul :=
    action.mul_smul.symm
  exact
    (c₁.symm ≪≫
      dmStackDerivedPullbackEqualityAppIso _ _ hStart hX hTriple E ≪≫
      c₀) ≪≫
    (dmStackDerivedPullback d₀ hProd hTriple).mapIso descentIso ≪≫
    (a₀.symm ≪≫
      dmStackDerivedPullbackEqualityAppIso _ _ hMiddle hX hTriple E ≪≫
      c₂) ≪≫
    (dmStackDerivedPullback d₂ hProd hTriple).mapIso descentIso ≪≫
    (a₂.symm ≪≫
      dmStackDerivedPullbackEqualityAppIso _ _ hEnd hX hTriple E ≪≫
      a₁)

/-- The identity comparison obtained by restricting an isomorphism between the
projection and action pullbacks along the unit section. -/
noncomputable def actionGroupoidUnitIso
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : DerivedCategory (HodgeAtoms.Stack.DifferentialStackModules X))
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G
      ⟨X, toBase⟩).X)
    (hDerivedProd : HasDerivedCategory.{u + 1}
      (HodgeAtoms.Stack.DifferentialStackModules
        (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)) :
    letI := hDerivedProd
    (dmStackDerivedPullback action.unitMap hProd hX).obj
        ((dmStackDerivedPullback
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
            (S := S) (G := G) ⟨X, toBase⟩) hX hProd).obj E) ≅
      (dmStackDerivedPullback action.unitMap hProd hX).obj
        ((dmStackDerivedPullback action.smul hX hProd).obj E) := by
  letI := hDerivedProd
  let p := HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
    (S := S) (G := G) ⟨X, toBase⟩
  let pUnit := dmDerivedPullbackCompIso p action.unitMap hX hProd hX
  let aUnit := dmDerivedPullbackCompIso action.smul action.unitMap hX hProd hX
  let pId := dmDerivedPullbackIdentityIso X hX
  let hP :
      Pseudofunctor.StrongTrans.vcomp action.unitMap p =
        Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
    action.unitMap_snd
  let hA :
      Pseudofunctor.StrongTrans.vcomp action.unitMap action.smul =
        Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
    action.one_smul
  exact
    (pUnit.app E).symm ≪≫
    dmStackDerivedPullbackEqualityAppIso _ _ hP hX hX E ≪≫
    pId.app E ≪≫
    (pId.app E).symm ≪≫
    dmStackDerivedPullbackEqualityAppIso _ _ hA.symm hX hX E ≪≫
    aUnit.app E




end HodgeAtoms
