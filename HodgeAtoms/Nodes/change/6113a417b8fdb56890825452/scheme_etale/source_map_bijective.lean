module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Étaleness makes the canonical source comparison map bijective on sections over every
affine open of the source. -/
@[blueprint "stack_relative_differential_scheme_etale_source_map_bijective"]
theorem schemeDifferentialPair_etaleSourceMap_bijectiveOnAffine
    {V W V' : Scheme.{u}} (p : V ⟶ W) (i : V' ⟶ V) [Etale i]
    (m : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ⟶
        (schemeDifferentialPair (i ≫ p)).1)
    (hm : ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
      (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U)
          ((schemeDifferentialPair p).2.d a) =
        (schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a)) :
    ∀ U : V'.affineOpens, Function.Bijective (m.val.app (op U.val)) := by
  let e : (schemeDifferentialPair p).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)).symm
  let e' : (schemeDifferentialPair (i ≫ p)).1 ≅
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p) :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (i ≫ p))).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).postcomp e.inv.val =
      (schemeDifferentialPair p).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)
  have hcompat' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).postcomp
      e'.inv.val = (schemeDifferentialPair (i ≫ p)).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (i ≫ p))
  let mS : (Scheme.Modules.pullback i).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) ⟶
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p) :=
    (Scheme.Modules.pullback i).map e.inv ≫ m ≫ e'.hom
  have hS : Stacks.AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap i p (i ≫ p) mS := by
    intro U a
    have h1 : Scheme.Modules.Hom.app e.inv U
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
        (schemeDifferentialPair p).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    have h3 : Scheme.Modules.Hom.app e'.hom (i ⁻¹ᵁ U)
        ((schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a)) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a) := by
      have hc : e'.inv.val.app (op (i ⁻¹ᵁ U))
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a)) =
          (schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a) :=
        PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' (i.c.app (op U) a)
      have hcomp : e'.hom.val.app (op (i ⁻¹ᵁ U))
          (e'.inv.val.app (op (i ⁻¹ᵁ U))
            ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a))) =
          (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a) := by
        have h := congrArg
          (fun f : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p) ⟶
              Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p) =>
            f.val.app (op (i ⁻¹ᵁ U))
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a)))
          e'.inv_hom_id
        exact h
      exact (congrArg (Scheme.Modules.Hom.app e'.hom (i ⁻¹ᵁ U)) hc.symm).trans hcomp
    have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ mS =
        e.inv ≫ ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m ≫
          (Scheme.Modules.pushforward i).map e'.hom) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_left _ _)
        (congrArg (e.inv ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_right _ _))
    have hA : (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ mS).app U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
        ((Scheme.Modules.pushforward i).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U
            (Scheme.Modules.Hom.app e.inv U
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a))) := by
      rw [hhomEq]
      rfl
    have hB : ((Scheme.Modules.pushforward i).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U
            (Scheme.Modules.Hom.app e.inv U
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a))) =
        Scheme.Modules.Hom.app e'.hom (i ⁻¹ᵁ U)
          ((schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a)) :=
      (congrArg (fun x => ((Scheme.Modules.pushforward i).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U x)) h1).trans
        ((congrArg (((Scheme.Modules.pushforward i).map e'.hom).app U) (hm U a)).trans
          (congrArg (· ((schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a)))
            (Scheme.Modules.pushforward_map_app i e'.hom U)))
    exact hA.trans (hB.trans h3)
  have hmS_eq : mS = Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap i p (i ≫ p) (𝟙 W)
      (Category.comp_id (i ≫ p)).symm :=
    (Stacks.AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_iff_eq i p (i ≫ p) (𝟙 W)
      (Category.comp_id (i ≫ p)).symm mS).mp hS
  have hIsoMS : IsIso mS := by
    rw [hmS_eq]
    exact Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_comp i p
  haveI : IsIso ((Scheme.Modules.pullback i).map e.inv ≫ m ≫ e'.hom) := hIsoMS
  haveI : IsIso ((Scheme.Modules.pullback i).map e.inv) :=
    ((Scheme.Modules.pullback i).mapIso e.symm).isIso_hom
  haveI : IsIso e'.hom := e'.isIso_hom
  haveI : IsIso (m ≫ e'.hom) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullback i).map e.inv) (m ≫ e'.hom)
  have hIsoM : IsIso m :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ m e'.hom e'.isIso_hom inferInstance
  haveI : IsIso m := hIsoM
  intro U
  haveI : IsIso (Scheme.Modules.Hom.app m U.val) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hIsoM) U.val
  exact ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app m U.val)

end HodgeAtoms
