module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_injective
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

/-! # Unramifiedness of a scheme test from lifting arrows -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

theorem spaceRep_unramified_of_lifts {M B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom M B)
    (lift : ∀ {X Y : Scheme.{u}} (i : X ⟶ Y), Surjective i →
      ∀ (x y : M.toSchPseudofunctor.obj ⟨op Y⟩)
        (b : (f.app ⟨op Y⟩).toFunctor.obj x ⟶ (f.app ⟨op Y⟩).toFunctor.obj y)
        (g : (M.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x ⟶
          (M.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y),
        (f.app ⟨op X⟩).toFunctor.map g ≫ (f.naturality i.op.toLoc).hom.toNatTrans.app y =
          (f.naturality i.op.toLoc).hom.toNatTrans.app x ≫
            (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.map b →
        ∃ k : x ⟶ y, (f.app ⟨op Y⟩).toFunctor.map k = b)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) B) (R : SpaceRep f t)
    (hft : HoldsViaSome @LocallyOfFiniteType R.toBase) :
    HoldsViaSome @Unramified R.toBase := by
  refine holdsViaSome_unramified_of_injective R.toBase hft ?_
  intro X Y i hi a b hab he
  rw [R.toBase_app, R.toBase_app] at he
  have h := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op Y)).injective he
  rw [← R.pointOf_objOf a, ← R.pointOf_objOf b, ← R.pointOf_restrict, ← R.pointOf_restrict] at hab
  rw [← R.pointOf_objOf a, ← R.pointOf_objOf b, R.pointOf_eq_iff]
  obtain ⟨e⟩ := R.pointOf_eq_iff.mp hab
  generalize R.objOf a = v, R.objOf b = w at h e ⊢
  rcases v with ⟨x, z, p⟩
  rcases w with ⟨y, z', q⟩
  change z = z' at h
  subst z'
  let F := (f.app ⟨op X⟩).toFunctor
  let G := (B.toSchPseudofunctor.map i.op.toLoc).toFunctor
  let H := (t.app ⟨op X⟩).toFunctor
  let u := Cat.Hom.toNatIso (f.naturality i.op.toLoc)
  let v := Cat.Hom.toNatIso (t.naturality i.op.toLoc)
  let z₀ : ULift.{u+1} (Discrete (X ⟶ T)) :=
    ((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z
  have he' : e.hom.snd = 𝟙 _ := Subsingleton.elim (α := z₀.down ⟶ z₀.down) _ _
  have hw := e.hom.w
  rw [he', CategoryTheory.Functor.map_id, Category.comp_id] at hw
  change F.map e.hom.fst ≫ u.hom.app y ≫ G.map q.hom ≫ v.inv.app z =
    u.hom.app x ≫ G.map p.hom ≫ v.inv.app z at hw
  have comm : F.map e.hom.fst ≫ u.hom.app y =
      u.hom.app x ≫ G.map (p.hom ≫ q.inv) := by
    apply (cancel_mono (G.map q.hom ≫ v.inv.app z)).mp
    rw [Category.assoc, hw, Category.assoc, G.map_comp, Category.assoc,
      ← G.map_comp_assoc q.inv q.hom, q.inv_hom_id, G.map_id, Category.id_comp]
  obtain ⟨k,hk⟩ := lift i hi x y (p.hom ≫ q.inv) e.hom.fst comm
  have : IsGroupoid (M.toSchPseudofunctor.obj ⟨op Y⟩) := M.isGroupoid _
  refine ⟨CategoricalPullback.mkIso (asIso k) (Iso.refl _) ?_⟩
  change (f.app ⟨op Y⟩).toFunctor.map k ≫ q.hom = p.hom ≫ (t.app ⟨op Y⟩).toFunctor.map (𝟙 z)
  rw [hk, Category.assoc, q.inv_hom_id, CategoryTheory.Functor.map_id]

end HodgeAtoms.Stack
