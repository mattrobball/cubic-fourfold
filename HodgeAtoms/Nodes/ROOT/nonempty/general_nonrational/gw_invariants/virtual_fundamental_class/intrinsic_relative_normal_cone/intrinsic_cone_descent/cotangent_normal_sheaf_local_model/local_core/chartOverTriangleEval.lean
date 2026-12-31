module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverRestrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

universe u

/-- Pulling a section around a triangle of stacks, then applying a pulled
map, agrees with pulling the image along the final leg. -/
theorem chartOver_triangle_eval {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (v : StackInGroupoids.Hom Z X)
    (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) v (g.vcomp f))
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (b : (Sheaf.modulePullback.{u+1} _ _ (inducedEtaleRingedToposMorphism f hX hY)).obj M ⟶ N)
    (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (B : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f A hX hY).obj (op B))
    (t : (sectionPairPresheaf g B hY hZ).obj (op Q)) (y : M.val.obj (op A)) :
    let c := etaleCompositeSectionPair f g hX hY hZ A B Q s t
    let d : (sectionPairPresheaf v A hX hZ).obj (op Q) :=
      ⟨c.1, c.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) Q.v l.symm⟩
    let D := Sheaf.modulePullback.{u+1} _ _ (inducedEtaleRingedToposMorphism g hY hZ)
    (D.map b).val.app (op Q)
      (((etaleModuleCompIso f g hX hY hZ).hom.app M).val.app (op Q)
        (((etaleModuleTwoIso l hX hZ).hom.app M).val.app (op Q)
          (etaleSectionPullbackPub v hX hZ M A Q d y))) =
    etaleSectionPullbackPub g hY hZ N B Q t
      (b.val.app (op B) (etaleSectionPullbackPub f hX hY M A B s y)) := by
  intro c d D
  have h1 := etaleSectionPullbackPub_twoIso_pub hX hZ l M A Q c y
  have h2 := etaleSectionPullbackPub_comp_pub f g hX hY hZ M A B Q s t y
  rw [etaleModuleTwoIso_eq, h1, etaleModuleCompIso_hom_app,
    Stacks.Root.SheafOfModules.comp_val_app_apply, etaleSectionPullbackPub_naturality_pub]
  exact congrArg ((D.map b).val.app (op Q)) h2

end HodgeAtoms.Stack.CotangentLocal
