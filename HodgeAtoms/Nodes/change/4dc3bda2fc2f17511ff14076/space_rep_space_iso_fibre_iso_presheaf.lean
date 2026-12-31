module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The representing algebraic space of a 2-fibre product of scheme stacks is isomorphic, as a
presheaf, to the presheaf of isomorphism classes of its fibres: the comparison equivalence
identifies points of the space with isomorphism classes of pullback objects. -/
@[blueprint "space_rep_space_iso_fibre_iso_presheaf"]
theorem spaceRep_space_iso_coproductFibreIsoPresheaf {S T : Scheme.{u}}
    {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (R : SpaceRep a t) :
    Nonempty (R.space ≅ coproductFibreIsoPresheaf a t) := by
  classical
  let classOf {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (coproductFibreIsoPresheaf a t).obj b :=
    isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
      (fun b => twoFibreProductMapId a t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl) c
  let φapp (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b) :
      (coproductFibreIsoPresheaf a t).obj b :=
    classOf (R.objOf x)
  let ψapp (b : Scheme.{u}ᵒᵖ) (y : (coproductFibreIsoPresheaf a t).obj b) :
      R.space.obj b :=
    R.pointOf (coproductFibreObjOfIsoClass a t y)
  have hφψ : ∀ (b : Scheme.{u}ᵒᵖ) (y : (coproductFibreIsoPresheaf a t).obj b),
      φapp b (ψapp b y) = y := by
    intro b y
    have hiso : Nonempty (R.objOf (R.pointOf (coproductFibreObjOfIsoClass a t y)) ≅
        coproductFibreObjOfIsoClass a t y) :=
      (R.pointOf_eq_iff).mp (R.pointOf_objOf _)
    have h1 : φapp b (ψapp b y) =
        classOf (coproductFibreObjOfIsoClass a t y) :=
      (isoClass_eq_iff _ _ _).mpr hiso
    rw [h1]
    exact isoClass_coproductFibreObjOfIsoClass a t y
  have hψφ : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b), ψapp b (φapp b x) = x := by
    intro b x
    have hclass : classOf (coproductFibreObjOfIsoClass a t (φapp b x)) = φapp b x :=
      isoClass_coproductFibreObjOfIsoClass a t (φapp b x)
    have hiso : Nonempty (coproductFibreObjOfIsoClass a t (φapp b x) ≅ R.objOf x) :=
      (isoClass_eq_iff _ _ _).mp hclass
    exact ((R.pointOf_eq_iff).mpr hiso).trans (R.pointOf_objOf x)
  have hφnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : R.space.obj b),
      (coproductFibreIsoPresheaf a t).map w (φapp b x) =
        φapp b' ((R.space.map w) x) := by
    intro b b' w x
    have hmap : (coproductFibreIsoPresheaf a t).map w (φapp b x) =
        classOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (R.objOf x)) :=
      map_isoClass _ _ _ w _
    rw [hmap]
    have hiso : Nonempty
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (R.objOf x) ≅
          R.objOf ((R.space.map w) x)) := by
      apply (R.pointOf_eq_iff).mp
      rw [R.pointOf_restrict, R.pointOf_objOf, R.pointOf_objOf]
    exact (isoClass_eq_iff _ _ _).mpr hiso
  refine ⟨NatIso.ofComponents (fun b => ?_) ?_⟩
  · refine ⟨TypeCat.ofHom (φapp b), TypeCat.ofHom (ψapp b), ?_, ?_⟩
    · ext x
      change ψapp b (φapp b x) = x
      exact hψφ b x
    · ext y
      change φapp b (ψapp b y) = y
      exact hφψ b y
  · intro b b' w
    apply ConcreteCategory.hom_ext
    intro x
    change φapp b' ((R.space.map w) x) =
      (coproductFibreIsoPresheaf a t).map w (φapp b x)
    exact (hφnat w x).symm

end HodgeAtoms.Stack
