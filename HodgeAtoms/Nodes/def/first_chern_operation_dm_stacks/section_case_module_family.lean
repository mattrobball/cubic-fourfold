module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- An isomorphism between the lifted module presheaf of a module on a chart and the
Zariski restriction of an étale module gives additive equivalences on sections over all
opens of the chart, compatible with restriction and scalars. -/
theorem zariskiRestriction_module_family
    {X : StackInGroupoids.{0}} {W : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack W) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (A : W.Modules)
    (M : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor))
    (e : uliftModulePresheaf.{1} W.ringCatSheaf.obj A.val ≅
      ((zariskiRestriction X.toSchPseudofunctor W u hu).obj M).val) :
    let G := zariskiRestrictionSiteFunctor X.toSchPseudofunctor W u hu
    ∃ a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U)),
      (∀ (U : W.Opens) (s : Γ(A, U)),
        a U s = e.hom.app (op U) (ULift.up s)) ∧
      (∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
        M.val.map (G.map i).op (a V s) = a U (A.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
        a U (r • s) =
          (show (structureSheaf X.toSchPseudofunctor).obj.obj (op (G.obj U)) from
            zariskiRestrictionRingHom X.toSchPseudofunctor W u hu (op U) r) • a U s) := by
  intro G
  let Z := (zariskiRestriction X.toSchPseudofunctor W u hu).obj M
  let a : ∀ U : W.Opens, Γ(A, U) ≃+ M.val.obj (op (G.obj U)) := fun U =>
    { toFun := fun s => e.hom.app (op U) (ULift.up s)
      invFun := fun m => (e.inv.app (op U) (show Z.val.obj (op U) from m)).down
      left_inv := fun s => by
        change (e.inv.app (op U) (e.hom.app (op U) (ULift.up s))).down = s
        have hpoint : e.inv.app (op U) (e.hom.app (op U) (ULift.up s)) = ULift.up s := by
          have h := congrArg (fun f : uliftModulePresheaf.{1} W.ringCatSheaf.obj A.val ⟶
              uliftModulePresheaf.{1} W.ringCatSheaf.obj A.val =>
            (f.app (op U)) (ULift.up s)) e.hom_inv_id
          rw [PresheafOfModules.comp_app, PresheafOfModules.id_app] at h
          exact h
        exact (congrArg ULift.down hpoint).trans (ULift.down_up.{0, 1} s)
      right_inv := fun m => by
        let mZ : Z.val.obj (op U) := m
        change e.hom.app (op U) (ULift.up ((e.inv.app (op U) mZ).down)) = mZ
        have hpoint : e.hom.app (op U) (e.inv.app (op U) mZ) = mZ := by
          have h := congrArg (fun f : Z.val ⟶ Z.val => (f.app (op U)) mZ) e.inv_hom_id
          rw [PresheafOfModules.comp_app, PresheafOfModules.id_app] at h
          exact h
        exact (congrArg (fun x => e.hom.app (op U) x) (ULift.up_down.{0, 1} _)).trans hpoint
      map_add' := fun s t =>
        (e.hom.app (op U)).hom.map_add (ULift.up s) (ULift.up t) }
  refine ⟨a, ?_, ?_, ?_⟩
  · intro U s
    rfl
  · intro U V i s
    have hnat := (PresheafOfModules.naturality_apply e.hom i.op (ULift.up s)).symm
    have hmap : (uliftModulePresheaf.{1} W.ringCatSheaf.obj A.val).map i.op (ULift.up s) =
        ULift.up (A.presheaf.map i.op s) := rfl
    rw [hmap] at hnat
    exact (zariskiRestriction_res W u hu M i (a V s)).symm.trans hnat
  · intro U r s
    refine ((e.hom.app (op U)).hom.map_smul (r : W.ringCatSheaf.obj.obj (op U))
      (ULift.up s)).trans ?_
    exact zariskiRestriction_smul W u hu M U r (a U s)

end HodgeAtoms.Stack
