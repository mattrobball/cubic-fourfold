module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.api

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
/-- A relative ambient atlas lift of `q : P' ⟶ P` over the charts `x, x'` forces the square of
scheme maps `f ≫ r = r' ≫ q`. -/
theorem relativeAmbientAtlasLift_fst_eq
    {S : StackInGroupoids.{0}} {P P' T W W' : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P)
    (overS : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p')
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (r : W ⟶ P) (s : W ⟶ T)
    (er : x ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v ≅ schemeStackMap r)
    (r' : W' ⟶ P')
    (er' : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' v ≅ schemeStackMap r')
    (f : W' ⟶ W)
    (hf : IsRelativeAmbientAtlasLift p p' v x x' q f overS) :
    f ≫ r = r' ≫ q := by
  rw [IsRelativeAmbientAtlasLift_eq] at hf
  obtain ⟨eu, _ev, _hcell⟩ := hf
  let b := LocallyDiscrete.mk (op W')
  let a := (x.app b).toFunctor.obj (show ULift.{1} (Discrete (W' ⟶ W)) from ⟨⟨f⟩⟩)
  let a' := (x'.app b).toFunctor.obj
      (show ULift.{1} (Discrete (W' ⟶ W')) from ⟨⟨𝟙 W'⟩⟩)
  have h1 : ((x ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v).app b).toFunctor.obj
      (⟨⟨f⟩⟩ : ULift.{1} (Discrete (W' ⟶ W))) ⟶
      ((schemeStackMap r).app b).toFunctor.obj
        (⟨⟨f⟩⟩ : ULift.{1} (Discrete (W' ⟶ W))) :=
    (er.hom.as.app b).toNatTrans.app _
  have ha_fst : a.fst = (((x ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v).app b).toFunctor.obj
      (⟨⟨f⟩⟩ : ULift.{1} (Discrete (W' ⟶ W)))) := by
    change ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v).app b).toFunctor.obj a = _
    rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_app]
    rfl
  have hobj (z : ULift.{1} (Discrete (W' ⟶ W))) :
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op W'))
        (((schemeStackMap r).app b).toFunctor.obj z) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op W')) z ≫ r := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map r) z
  have hstep1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op W')) a.fst =
      f ≫ r := by
    rw [ha_fst]
    have h := Pseudofunctor.ofPresheaf.eq_of_hom h1
    rw [h, hobj]
    rfl
  have h2 : ((x' ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' v).app b).toFunctor.obj
      (⟨⟨𝟙 W'⟩⟩ : ULift.{1} (Discrete (W' ⟶ W'))) ⟶
      ((schemeStackMap r').app b).toFunctor.obj
        (⟨⟨𝟙 W'⟩⟩ : ULift.{1} (Discrete (W' ⟶ W'))) :=
    (er'.hom.as.app b).toNatTrans.app _
  have ha'_fst : a'.fst = (((x' ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' v).app b).toFunctor.obj
      (⟨⟨𝟙 W'⟩⟩ : ULift.{1} (Discrete (W' ⟶ W')))) := by
    change ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' v).app b).toFunctor.obj a' = _
    rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_app]
    rfl
  have hobj' (z : ULift.{1} (Discrete (W' ⟶ W'))) :
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P') (op W'))
        (((schemeStackMap r').app b).toFunctor.obj z) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W') (op W')) z ≫ r' := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map r') z
  have hstep2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P') (op W')) a'.fst =
      r' := by
    rw [ha'_fst]
    have h := Pseudofunctor.ofPresheaf.eq_of_hom h2
    rw [h, hobj']
    rfl
  have heu := congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op W')) eu
  have hrhs : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op W'))
      (((schemeStackMap q).app b).toFunctor.obj a'.fst) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P') (op W')) a'.fst ≫ q := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map q) a'.fst
  rw [hrhs, hstep2] at heu
  rw [← hstep1, heu]

end HodgeAtoms.Stack
