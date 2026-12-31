module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_map_app
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.RepresentableBaseChangeComparison
/-!
# Zariski models of étale pullbacks
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512
attribute [local irreducible] Sheaf.modulePullback Scheme.Modules.pullback
  CategoryTheory.Functor.leftAdjoint SheafOfModules.pullback

theorem nativeMate_unit_apply {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (W : P.Opens) (s : N.val.obj (op W)) :
    let L := (Scheme.Modules.pullback i).obj N
    let V := (TopologicalSpace.Opens.map i.base).obj W
    let W' := op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u+1} P.Opens).functor.obj W)
    let V' := op ((AsSmall.equiv : U.Opens ≌ AsSmall.{u+1} U.Opens).functor.obj V)
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    let m := (Sheaf.modulePullbackDirectImageAdjunction _ _ z).homEquiv
      ((nativeZariskiModuleLift P).obj N) ((nativeZariskiModuleLift U).obj L)
      ((nativeZariskiLift_pullback i).app N)
    m.val.app W' (((PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 _)).unit.app
      ((nativeZariskiPresheafLift P).obj N)).app W' (ULift.up s)) =
      ((PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 _)).unit.app
        ((nativeZariskiPresheafLift U).obj L)).app V'
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N).val.app
            (op W) s)) := by
  intro L V W' V' z m
  let c : N ⟶ (Scheme.Modules.pushforward i).obj L := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N
  have hm : m = (nativeZariskiModuleLift P).map c ≫
      (nativeZariskiModuleLift_pushforward i).choose.hom.app L := by
    have h := CategoryTheory.unit_mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction i)
      (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} i))
      (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback i)) N
    rw [nativeZariskiLift_pullback_mateEquiv] at h
    simp only [Stacks.CategoryTheory.TwoSquare.mk_natTrans_app, CategoryTheory.Functor.id_obj] at h
    dsimp only [m, z, L, c]
    erw [Adjunction.homEquiv_unit]
    with_reducible_and_instances exact h.symm
  rw [hm]
  exact nativeZariskiModuleLift_pushforward_map_app i N L c W' (ULift.up s)

end HodgeAtoms.Stack
