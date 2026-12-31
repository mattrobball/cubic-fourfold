module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_thin_descends_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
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

/-- For stacks in groupoids `F` and `G`, a morphism of stacks `f : F ⟶ G`, a scheme `T` and a map
`t : h_T ⟶ G`, suppose the isomorphism-class sets of `F ×_G h_T` are small and the pullback
of `f` along each member of a jointly surjective representable étale family over `T` is represented
by an algebraic space. Then the presheaf of isomorphism classes in the fibres of `F ×_G h_T` is an
fppf sheaf. -/
@[blueprint "iso_class_presheaf_two_fibre_product_isSheaf"]
theorem iso_class_presheaf_two_fibre_product_isSheaf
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
    Presieve.IsSheaf Scheme.fppfTopology (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) := by
  have hlocalThin : ∀ i (b : Scheme.{u}ᵒᵖ),
      Quiver.IsThin (CategoricalPullback (f.app ⟨b⟩).toFunctor
        (((q i).vcomp t).app ⟨b⟩).toFunctor) := by
    intro i b
    obtain ⟨R⟩ := hlocal i
    exact fun _ _ => R.subsingleton_hom b _ _
  have hglobalThin :=
    space_rep_thin_descends_etale_local f t U q hq_etale hq_joint hlocalThin
  exact iso_class_presheaf_two_fibre_product_isSheaf_of_thin
    (F := F) (G := G) (f := f) (T := T) (t := t) hglobalThin

end HodgeAtoms.Stack
