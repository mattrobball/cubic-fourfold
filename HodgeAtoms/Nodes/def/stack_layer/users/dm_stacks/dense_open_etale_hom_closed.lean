module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Lying over a subset of the point space is inherited along morphisms of the étale site
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a stack in groupoids and `A` a subset of its point space `|X|`. If `f : W ⟶ V` is a
morphism of the small étale site `X_et` and every scheme point of `V` lands in `A` (for every
scheme `T`, morphism `g : T ⟶ V` and point `t` of `T`, the point of `X` given by `t` and
`h_T ⟶ V ⟶ X` lies in `A`), then every scheme point of `W` lands in `A`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dense_open_etale_hom_closed"]
theorem denseOpenEtale_mem_of_hom {X : StackInGroupoids.{u}}
    (A : Set (dmFiniteTypeProperStacks.points X))
    {W V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : W ⟶ V)
    (hV : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ A) :
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ A := by
  intro T g t
  let g' : AlgSpace.ofScheme.obj T ⟶ V.V := g ≫ EtaleSiteHom.φ f
  have hV' := hV T g' t
  have hg' : g' = g ≫ EtaleSiteHom.φ f := rfl
  have heq : dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t =
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g'.hom) V.v) t := by
    -- the section of `W` given by `g`
    let x : W.V.obj.obj (op T) := g.hom.app (op T) (𝟙 T)
    -- the pointwise iso from `f`
    have hα := EtaleSiteHom.α f (op T) x
    -- the two `ofObj` points are equal because their objects are isomorphic
    have hobj : StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t =
        StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g'.hom) V.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t := by
      apply coarseGenericPoint_eq_of_iso
      have eW : ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
          (W.v.app (.mk (op T))).toFunctor.obj (ULift.up (Discrete.mk x)) := rfl
      have eV : ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g'.hom) V.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
          (V.v.app (.mk (op T))).toFunctor.obj
            (ULift.up (Discrete.mk ((EtaleSiteHom.φ f).hom.app (op T) x))) := by
        rw [hg']
        rfl
      rw [eW, eV]
      exact hα
    -- `pointOfScheme` is `ofScheme`, which is `ofObj` at the identity object
    have hW : dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t =
        StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t := rfl
    have hV2 : dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g'.hom) V.v) t =
        StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g'.hom) V.v).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t := rfl
    rw [hW, hV2]
    exact hobj
  rw [heq]
  exact hV'

end HodgeAtoms.Stack
