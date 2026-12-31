module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import Mathlib.CategoryTheory.Yoneda

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A point of a 2-fibre product lifts to the source of an étale presentation after an étale
surjective base change of the test scheme. -/
theorem exists_cover_lift_spaceRep
    {F G : SchPseudofunctor.{u}} {T₀ T : Scheme.{u}}
    {f : F ⟶ G} {t : (schemeStack T₀).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) (π : EtalePresentation R.space)
    (c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj ⟨op T⟩) :
    ∃ (V : Scheme.{u}) (q : V ⟶ T) (v : V ⟶ π.U),
      Etale q ∧ Surjective q ∧
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t q.op).obj c ≅
        (((HodgeAtoms.Stack.ofPresheafHom π.a).vcomp
          R.bicategoricalEquivalence.hom).app ⟨op V⟩).toFunctor.obj (schemePt v)) := by
  classical
  have hschemePt : ∀ {V' V : Scheme.{u}} (v : V ⟶ V'),
      (schemePt v : (schemeStack V').toSchPseudofunctor.obj ⟨op V⟩) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V') (X := op V)).symm v := by
    intro V' V v
    let e := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V') (X := op V)
    apply e.injective
    rw [e.apply_symm_apply]
    exact objEquiv_schemePt (T := V') (d := op V) v
  have hmap : ∀ {F' : SchemePresheaf.{u}} {V' V : Scheme.{u}}
      (a : yoneda.obj V' ⟶ F') (v : V ⟶ V'),
      ((Pseudofunctor.ofPresheafMap.{u + 1} a).app ⟨op V⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V') (X := op V)).symm v) =
        (show (Pseudofunctor.ofPresheaf.{u + 1} F').obj ⟨op V⟩ from
          ULift.up (Discrete.mk (a.app (op V) v))) := by
    intro F' V' V a v
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := F') (X := op V)).injective
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    rfl
  have hvcomp : ∀ {F' G' : SchPseudofunctor.{u}} {T₀' : Scheme.{u}}
      {f' : F' ⟶ G'} {t' : (schemeStack T₀').toSchPseudofunctor ⟶ G'}
      (R' : SpaceRep f' t') (π' : EtalePresentation R'.space) {V : Scheme.{u}} (v : V ⟶ π'.U),
      (((HodgeAtoms.Stack.ofPresheafHom π'.a).vcomp
          R'.bicategoricalEquivalence.hom).app ⟨op V⟩).toFunctor.obj (schemePt v) =
        R'.objOf (π'.a.app (op V) v) := by
    intro F' G' T₀' f' t' R' π' V v
    rw [hschemePt v]
    change (R'.bicategoricalEquivalence.hom.app ⟨op V⟩).toFunctor.obj
      (((Pseudofunctor.ofPresheafMap.{u + 1} π'.a).app ⟨op V⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj π'.U) (X := op V)).symm v)) = _
    rw [hmap π'.a v]
    rw [SpaceRep.bicategoricalEquivalence_hom_app_obj]
    exact (SpaceRep.objOf_eq R' (π'.a.app (op V) v)).symm
  let z : R.space.obj (op T) := R.pointOf c
  let s : yoneda.obj T ⟶ R.space := (CategoryTheory.yonedaEquiv (X := T) (F := R.space)).symm z
  obtain ⟨V, q, v, hqet, hqsurj, hv⟩ := π.exists_etale_surjective_lift s
  refine ⟨V, q, v, hqet, hqsurj, ?_⟩
  have hπv : π.a.app (op V) v = R.space.map q.op z := by
    have h := congrArg (fun m : yoneda.obj V ⟶ R.space => m.app (op V) (𝟙 V)) hv
    have h' : π.a.app (op V) v = s.app (op V) q := by simpa using h
    have h'' : s.app (op V) q = R.space.map q.op z := by
      change ((CategoryTheory.yonedaEquiv (X := T) (F := R.space)).symm z).app (op V) q = _
      simp
    exact h'.trans h''
  have hpoint :
      R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t q.op).obj c) =
        π.a.app (op V) v := by
    rw [SpaceRep.pointOf_restrict R q.op c]
    exact hπv.symm
  have hiso : Nonempty
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t q.op).obj c ≅
        R.objOf (π.a.app (op V) v)) := by
    refine (R.pointOf_eq_iff (c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t q.op).obj c)
      (d := R.objOf (π.a.app (op V) v))).mp ?_
    rw [hpoint, R.pointOf_objOf]
  obtain ⟨e⟩ := hiso
  refine ⟨e.trans (eqToIso ?_)⟩
  exact (hvcomp R π v).symm

end HodgeAtoms.Stack
