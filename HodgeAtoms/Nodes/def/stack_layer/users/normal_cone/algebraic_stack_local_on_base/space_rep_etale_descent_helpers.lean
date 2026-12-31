module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_thin_descends_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_small_descends_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_alg_space_descends_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_local_alg
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Limits

namespace HodgeAtoms.Stack

universe u

theorem spaceRepFibresThin_of_etaleLocal
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, Nonempty (SpaceRep f ((q i).vcomp t))) :
    ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) := by
  have hlocalThin : ∀ i (b : Scheme.{u}ᵒᵖ),
      Quiver.IsThin (CategoricalPullback (f.app ⟨b⟩).toFunctor
        (((q i).vcomp t).app ⟨b⟩).toFunctor) := by
    intro i b
    obtain ⟨R⟩ := hlocal i
    exact fun _ _ => R.subsingleton_hom b _ _
  exact space_rep_thin_descends_etale_local f t U q hq_etale hq_joint hlocalThin

theorem spaceRepIsoClassesSmall_of_etaleLocal
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, Nonempty (SpaceRep f ((q i).vcomp t))) :
    ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  have hlocalSmall : ∀ i (b : Scheme.{u}ᵒᵖ),
      Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor
          (((q i).vcomp t).app ⟨b⟩).toFunctor))) := by
    intro i b
    obtain ⟨R⟩ := hlocal i
    exact space_rep_local_small f ((q i).vcomp t) R b
  exact space_rep_small_descends_etale_local f t U q hq_etale hq_joint hlocalSmall

theorem spaceRepIsoClassesAlgSpace_of_etaleLocal
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, Nonempty (SpaceRep f ((q i).vcomp t)))
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))] :
    IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) := by
  have hlocalSmall : ∀ i (b : Scheme.{u}ᵒᵖ),
      Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor
          (((q i).vcomp t).app ⟨b⟩).toFunctor))) := by
    intro i b
    obtain ⟨R⟩ := hlocal i
    exact space_rep_local_small f ((q i).vcomp t) R b
  haveI := hlocalSmall
  have hlocalAlg : ∀ i, IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor
          (((q i).vcomp t).app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f ((q i).vcomp t) v)
      (fun b => twoFibreProductMapId.{u, u + 1} f ((q i).vcomp t) b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f ((q i).vcomp t) v w (v ≫ w) rfl)) := by
    intro i
    obtain ⟨R⟩ := hlocal i
    haveI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor
        (((q i).vcomp t).app ⟨b⟩).toFunctor))) := fun b => hlocalSmall i b
    exact space_rep_local_alg f ((q i).vcomp t) R
  exact space_rep_alg_space_descends_etale_local f t U q hq_etale hq_joint hlocal hlocalAlg

end HodgeAtoms.Stack
