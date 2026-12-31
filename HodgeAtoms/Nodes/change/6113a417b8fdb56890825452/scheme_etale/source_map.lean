module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import Mathlib.Data.Fintype.Order
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The adjoint of the pulled-back differential pair map sends each differential to the
 differential of the corresponding pulled-back section. -/
@[blueprint "stack_relative_differential_scheme_etale_source_map_exists"]
theorem schemeDifferentialPair_etaleSourceMap_exists {V W V' : Scheme.{u}}
    (p : V ⟶ W) (i : V' ⟶ V) :
    ∃ m : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ⟶
        (schemeDifferentialPair (i ≫ p)).1,
      ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U)
            ((schemeDifferentialPair p).2.d a) =
          (schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a) := by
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
  let c := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap i p (i ≫ p) (𝟙 W)
    (Category.comp_id (i ≫ p)).symm
  let m : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ⟶
      (schemeDifferentialPair (i ≫ p)).1 :=
    (Scheme.Modules.pullback i).map e.hom ≫ c ≫ e'.inv
  refine ⟨m, ?_⟩
  intro U a
  have h1 : Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a := by
    have hc : e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
        (schemeDifferentialPair p).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    have hcomp : e.hom.val.app (op U)
        (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a)) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a := by
      have h := congrArg
        (fun f : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p ⟶
            Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p =>
          f.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a))
        e.inv_hom_id
      exact h
    exact (congrArg (Scheme.Modules.Hom.app e.hom U) hc.symm).trans hcomp
  have h3 : Scheme.Modules.Hom.app e'.inv (i ⁻¹ᵁ U)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a)) =
      (schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a) :=
    PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' (i.c.app (op U) a)
  have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ p)) c).app U)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d (f := i) (p := p) (p' := i ≫ p) (𝟙 W)
      (Category.comp_id (i ≫ p)).symm U a
  have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m =
      e.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c ≫
        (Scheme.Modules.pushforward i).map e'.inv) :=
    Eq.trans
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_left _ _)
      (congrArg (e.hom ≫ ·)
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv_naturality_right _ _))
  have hA : (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ m).app U)
        ((schemeDifferentialPair p).2.d a) =
      ((Scheme.Modules.pushforward i).map e'.inv).app U
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U
          (Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a))) := by
    rw [hhomEq]
    rfl
  have hB : ((Scheme.Modules.pushforward i).map e'.inv).app U
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U
          (Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a))) =
      Scheme.Modules.Hom.app e'.inv (i ⁻¹ᵁ U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d (i.c.app (op U) a)) :=
    (congrArg (fun x => ((Scheme.Modules.pushforward i).map e'.inv).app U
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ c).app U x)) h1).trans
      ((congrArg (((Scheme.Modules.pushforward i).map e'.inv).app U) h2).trans
        (congrArg (· ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (i ≫ p)).d
            (i.c.app (op U) a)))
          (Scheme.Modules.pushforward_map_app i e'.inv U)))
  exact hA.trans (hB.trans h3)

end HodgeAtoms
