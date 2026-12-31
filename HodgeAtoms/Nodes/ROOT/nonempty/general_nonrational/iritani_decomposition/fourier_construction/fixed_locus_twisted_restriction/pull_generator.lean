module
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Sheaf

/-- Pulling an étale generator back along any étale section pair
preserves generation throughout the slice. -/
theorem bigJFixed_pull_generator {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : (sectionPairPresheaf g V hX hY).obj (op U))
    (s : M.val.obj (op V)) :
    let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let S := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)
    let N := (modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hY)).obj M
    (∀ Z (i : Z ⟶ V), Function.Bijective (fun r : R.obj.obj (op Z) => r • M.val.map i.op s)) →
    ∀ W (j : W ⟶ U), Function.Bijective (fun r : S.obj.obj (op W) =>
      r • N.val.map j.op (etaleSectionPullback g hX hY M V U p s)) := by
  intro R S N hs W j
  let _ := etalePostcomp_isContinuous hX hY g hg
  obtain ⟨C,hC⟩ := etalePostcompPullbackIso_exists_evalForm hX hY g hg
    (etalePostcomp_isContinuous hX hY g hg)
  let F := etalePostcompFunctor g hg
  let a := etalePostcompSectionPairToHom hX hY g hg p
  let e := etalePostcompRingCatIso hX hY g hg
  let b := C.hom.app M
  have hb := Stacks.SheafOfModules.bijective_val_app_of_isIso b (op W)
  have he := ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op W))
  refine (hb.of_comp_iff' _).mp ?_
  have H := (hs _ (F.map j ≫ a)).comp he
  refine (congrArg (@Function.Bijective (S.obj.obj (op W)) (M.val.obj (op (F.obj W)))) ?_).mpr H
  funext r
  dsimp only [Function.comp_apply]
  rw [map_smul, PresheafOfModules.naturality_apply]
  unfold b
  rw [hC]
  rw [op_comp, PresheafOfModules.map_comp_apply]
  rfl
end HodgeAtoms.Stack
