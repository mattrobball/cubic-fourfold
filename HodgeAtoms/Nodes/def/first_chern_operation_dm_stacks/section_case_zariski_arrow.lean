module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomRegularSection

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Matching a global section on the full chart identifies the section maps
on all smaller opens, with coefficients transported by the chart ring map. -/
theorem zariskiRestriction_section_arrow
    {Y : StackInGroupoids.{u}} (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (t : SheafOfModules.unit _ ⟶ M) (L : U.Modules) (σ : Γ(L, ⊤))
    (e : uliftModulePresheaf.{u + 1} _ L.val ≅
      ((zariskiRestriction Y.toSchPseudofunctor U a ha).obj M).val)
    (he : e.hom.app (op ⊤) (ULift.up σ) = (M.unitHomEquiv t).val
      (op (zariskiRestrictionObj Y.toSchPseudofunctor U a ha ⊤)))
    (V : U.Opens) (r : Γ(U, V)) :
    e.hom.app (op V) (ULift.up ((L.unitHomEquivTop.symm σ).val.app (op V) r)) =
      t.val.app (op (zariskiRestrictionObj Y.toSchPseudofunctor U a ha V))
        (zariskiRestrictionRingHom Y.toSchPseudofunctor U a ha (op V) r) := by
  let G := zariskiRestrictionSiteFunctor Y.toSchPseudofunctor U a ha
  let Z := (zariskiRestriction Y.toSchPseudofunctor U a ha).obj M
  let m : Z.val.obj (op V) := e.hom.app (op V) (ULift.up (L.presheaf.map V.leTop.op σ))
  have hm : m = (M.unitHomEquiv t).val (op (G.obj V)) := by
    have hnat := ConcreteCategory.congr_hom (e.hom.naturality V.leTop.op) (ULift.up σ)
    refine hnat.trans ?_
    refine (zariskiRestriction_res U a ha M V.leTop (e.hom.app (op ⊤) (ULift.up σ))).trans ?_
    rw [he]
    exact Functor.sections_property (M.unitHomEquiv t) (G.map V.leTop).op
  let b := zariskiRestrictionRingHom Y.toSchPseudofunctor U a ha (op V) r
  have hmul : t.val.app (op (G.obj V)) b =
      (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op (G.obj V)) from b) •
        (show M.val.obj (op (G.obj V)) from (M.unitHomEquiv t).val (op (G.obj V))) := by
    have h := Stacks.SheafOfModules.unitHomEquiv_symm_val_app_apply M
      (M.unitHomEquiv t) (op (G.obj V)) b
    rw [Equiv.symm_apply_apply] at h
    exact h
  rw [Scheme.Modules.unitHomEquivTop_symm_val_app]
  refine ((e.hom.app (op V)).hom.map_smul (r : U.ringCatSheaf.obj.obj (op V))
    (ULift.up (L.presheaf.map V.leTop.op σ))).trans ?_
  refine (zariskiRestriction_smul U a ha M V r m).trans ?_
  exact (congrArg (fun x : M.val.obj (op (G.obj V)) =>
    (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op (G.obj V)) from b) • x) hm).trans hmul.symm

end HodgeAtoms.Stack
