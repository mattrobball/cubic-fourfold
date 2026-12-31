module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_generator
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PresentationOfSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Sheaf

/-- An étale generator pulls back to a normalized frame at the terminal test. -/
theorem bigJFixed_pull_frame {X Y : StackInGroupoids.{0}}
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
    Limits.IsTerminal U → ∃ e : SheafOfModules.unit S ≅ N,
      e.hom.val.app (op U) (1 : S.obj.obj (op U)) = etaleSectionPullback g hX hY M V U p s := by
  intro R S N hs hU
  let x := etaleSectionPullback g hX hY M V U p s
  let E := Stacks.SheafOfModules.unitHomEquivOfIsTerminal hU N
  let b := E.symm x
  have hb : b.val.app (op U) (1 : S.obj.obj (op U)) = x := E.apply_symm_apply x
  have hi : IsIso b := by
    apply Stacks.SheafOfModules.isIso_of_bijective_app
    intro W
    let i := hU.from W.unop
    have he : (fun r : S.obj.obj W => b.val.app W r) =
        (fun r : S.obj.obj W => r • N.val.map i.op x) := by
      funext r
      rw [← hb]
      exact Stacks.SheafOfModules.unit_hom_app_eq_smul S b i r
    have h := bigJFixed_pull_generator hX hY g hg M V U p s hs W.unop i
    exact (congrArg Function.Bijective he).mpr h
  exact ⟨asIso b,hb⟩
end HodgeAtoms.Stack
