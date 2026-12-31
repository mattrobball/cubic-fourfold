module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms

namespace HodgeAtoms.Stack

universe u

section
variable {Y : StackInGroupoids.{u}} (U : Scheme.{u})
  (a : StackInGroupoids.Hom (schemeStack U) Y)
  (ha : IsRepresentableWith (HoldsViaSome @Etale) a)

theorem zariskiRestriction_smul (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (V : U.Opens) (c : U.ringCatSheaf.obj.obj (op V))
    (m : ((zariskiRestriction Y.toSchPseudofunctor U a ha).obj M).val.obj (op V)) :
    c • m = (show (structureSheaf Y.toSchPseudofunctor).obj.obj
      (op ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha).obj V)) from
      zariskiRestrictionRingHom Y.toSchPseudofunctor U a ha (op V) c) •
      (show M.val.obj (op ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha).obj V))
        from m) := by
  let G := zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha
  exact congrArg (fun r : (structureSheaf Y.toSchPseudofunctor).obj.obj (op (G.obj V)) =>
    r • (show M.val.obj (op (G.obj V)) from m))
    (zariskiRestrictionRingHom_apply Y.toSchPseudofunctor U a ha (op V) c).symm

theorem zariskiRestriction_res (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {V W : U.Opens} (i : W ⟶ V)
    (m : ((zariskiRestriction Y.toSchPseudofunctor U a ha).obj M).val.obj (op V)) :
    ((zariskiRestriction Y.toSchPseudofunctor U a ha).obj M).val.map i.op m =
      M.val.map ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha).map i).op m := by
  rfl

theorem zariskiRestrictionRingHom_bijective (V : U.Opens) :
    Function.Bijective (zariskiRestrictionRingHom Y.toSchPseudofunctor U a ha (op V)) := by
  let G := zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha
  let D := (U.restrictFunctor ⋙ Over.forget U).obj V
  let η := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  have : IsIso η := isIso_toSheafify _ (structurePresheaf_isSheaf Y)
  have hη := ConcreteCategory.bijective_of_isIso (η.app (op (G.obj V)))
  have he := (representedGlobalSectionsEvaluation D).symm.bijective
  have hr := ConcreteCategory.bijective_of_isIso (U.restrictFunctorΓ.inv.app (op V))
  have heq := funext (zariskiRestrictionRingHom_apply Y.toSchPseudofunctor U a ha (op V))
  rw [heq]
  exact hη.comp (he.comp hr)

end

end HodgeAtoms.Stack
