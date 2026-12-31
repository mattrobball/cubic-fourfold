module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
set_option hygiene false in
local notation "comm[" f ", " g "]" => twoFibreProductComm.{u, u + 1} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_poset_forward"]
theorem closedSubstack_etale_descent_poset_forward {S : Scheme.{u}}
    {X Z : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type u} (U : I → Scheme.{u}) (s : ∀ i, U i ⟶ S)
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hvOver : ∀ i, v i ≫ p ≅ HodgeAtoms.schemeStackMap (s i))
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hvSurj : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (SmoothArtin.localClosure Scheme.etaleTopology
        (⟨fun T ↦ ⨆ i : I, (saturatedImage (v i)).prop T⟩ :
          X.toSchPseudofunctor.ObjectProperty)).prop ⟨op T⟩ x) :

    let Zᵢ := fun i ↦ twoFibreProductStack π (v i)
    let r := fun i ↦ fst[π, v i]
    let Compatible := { D : ∀ i, ClosedSubstack (Zᵢ i) //
      ∀ i j, inverseImage (fst[r i, r j]) (D i).objects =
        inverseImage (snd[r i, r j]) (D j).objects }
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    let chartImage := fun (D : Compatible) ↦
      (⟨fun T ↦ ⨆ i : I, (saturatedImage (inclusion (D.val i) ≫ r i)).prop T⟩ :
        Z.toSchPseudofunctor.ObjectProperty)
    let localMembership := fun (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T))
        (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T) ↦
      ∀ a : R.I₀, ∃ i : I,
        (saturatedImage (inclusion (D.val i) ≫ r i)).prop ⟨op (R.X a)⟩
          (restrict(Z, R.f a, z))
    ∃ F : ClosedSubstack Z → Compatible, ∀ (D : ClosedSubstack Z) (i : I),
      (((F D).val i).objects : (Zᵢ i).toSchPseudofunctor.ObjectProperty) =
        inverseImage (r i) D.objects := by
  intro Zᵢ r Compatible inclusion chartImage localMembership
  have hobj : ∀ {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
      (P Q : F.ObjectProperty),
      (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj T),
        P.prop T x ↔ Q.prop T x) → P = Q := by
    intro F P Q h
    obtain ⟨p⟩ := P
    obtain ⟨q⟩ := Q
    congr 1
    funext T
    ext x
    exact h T x
  refine ⟨fun D ↦ ⟨fun i ↦ D.inverseImage (r i), ?_⟩, fun D i ↦ ?_⟩
  · intro i j
    apply hobj
    intro T x
    haveI : D.objects.IsClosedUnderIsomorphisms := D.isClosedUnderIsomorphisms
    have eiso : (((r i).app T).toFunctor.obj (((fst[r i, r j]).app T).toFunctor.obj x) ≅
        ((r j).app T).toFunctor.obj (((snd[r i, r j]).app T).toFunctor.obj x)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        comm[r i, r j] T)).app x
    have h1 : (inverseImage (fst[r i, r j])
        ((D.inverseImage (r i) : ClosedSubstack (Zᵢ i)).objects)).prop T x ↔
        D.objects.prop T (((r i).app T).toFunctor.obj
          (((fst[r i, r j]).app T).toFunctor.obj x)) :=
      (inverseImage_prop_iff (fst[r i, r j])
        ((D.inverseImage (r i) : ClosedSubstack (Zᵢ i)).objects) T x).trans
        (ClosedSubstack.mem_inverseImage_iff (X := Zᵢ i) D (r i) T
          (((fst[r i, r j]).app T).toFunctor.obj x))
    have h2 : (inverseImage (snd[r i, r j])
        ((D.inverseImage (r j) : ClosedSubstack (Zᵢ j)).objects)).prop T x ↔
        D.objects.prop T (((r j).app T).toFunctor.obj
          (((snd[r i, r j]).app T).toFunctor.obj x)) :=
      (inverseImage_prop_iff (snd[r i, r j])
        ((D.inverseImage (r j) : ClosedSubstack (Zᵢ j)).objects) T x).trans
        (ClosedSubstack.mem_inverseImage_iff (X := Zᵢ j) D (r j) T
          (((snd[r i, r j]).app T).toFunctor.obj x))
    exact h1.trans ((ObjectProperty.prop_iff_of_iso _ eiso).trans h2.symm)
  · apply hobj
    intro T x
    exact (ClosedSubstack.mem_inverseImage_iff D (r i) T x).trans
      (inverseImage_prop_iff (r i) D.objects T x).symm

end HodgeAtoms.IntrinsicConeDescent
