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
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc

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
@[blueprint "closed_substack_etale_descent_poset_descend_inv"]
theorem closedSubstack_etale_descent_poset_descend_inv {S : Scheme.{u}}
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
    ∀ (D : Compatible) (i : I),
      inverseImage (r i)
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)) =
        (D.val i).objects := by
  intro Zᵢ r Compatible inclusion chartImage D i
  -- The chart image is saturated and restriction-stable: each saturated image is, and
  -- suprema of such properties are.
  have hchartIso : (chartImage D).IsClosedUnderIsomorphisms := by
    refine ⟨fun X ↦ ⟨fun {x x'} e0 hx ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hx
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨w, ⟨e ≪≫ e0⟩⟩
  have hchartMap : (chartImage D).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} {M} hM f ↦ ?_⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hM
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨((D.val j).toStack.toSchPseudofunctor.map f).toFunctor.obj w,
      ⟨(inclusion (D.val j) ≫ r j).naturalityObjIso f w ≪≫
        (Z.toSchPseudofunctor.map f).toFunctor.mapIso e⟩⟩
  haveI : (chartImage D).IsClosedUnderIsomorphisms := hchartIso
  haveI : (chartImage D).IsClosedUnderMapObj := hchartMap
  haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
  haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcommZ⟩ :=
    SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
  -- Key transfer (as in the membership step): a point of a chart whose projection lies
  -- in some chart image lies in that chart's own closed substack, by overlap compatibility.
  have key1 : ∀ {j : I} {T' : Scheme.{u}} (q : (Zᵢ j).toSchPseudofunctor.obj ⟨op T'⟩),
      (chartImage D).prop ⟨op T'⟩ (((r j).app ⟨op T'⟩).toFunctor.obj q) →
      (D.val j).objects.prop ⟨op T'⟩ q := by
    intro j T' q hq
    obtain ⟨k, hk⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hq
    rw [saturatedImage_prop_iff] at hk
    obtain ⟨d, ⟨e⟩⟩ := hk
    have hd : (D.val k).objects.prop ⟨op T'⟩
        (((inclusion (D.val k)).app ⟨op T'⟩).toFunctor.obj d) := d.property
    let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (r j) (r k)).obj ⟨op T'⟩ :=
      ⟨q, ((inclusion (D.val k)).app ⟨op T'⟩).toFunctor.obj d, e.symm⟩
    have hcomp := congrArg (fun P ↦ P.prop ⟨op T'⟩ w) (D.property j k)
    have hiff : (D.val j).objects.prop ⟨op T'⟩
        (((fst[r j, r k]).app ⟨op T'⟩).toFunctor.obj w) ↔
        (D.val k).objects.prop ⟨op T'⟩
        (((snd[r j, r k]).app ⟨op T'⟩).toFunctor.obj w) :=
      (inverseImage_prop_iff _ _ _ _).symm.trans
        ((iff_of_eq hcomp).trans (inverseImage_prop_iff _ _ _ _))
    exact hiff.mpr hd
  -- `D i` is étale-local on its chart.
  haveI : (D.val i).objects.IsClosedUnderIsomorphisms := (D.val i).isClosedUnderIsomorphisms
  haveI : (D.val i).objects.IsClosedUnderMapObj := (D.val i).isClosedUnderMapObj
  haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.fppfTopology := (Zᵢ i).isStack
  haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  haveI : (D.val i).objects.fullsubcategory.IsStack Scheme.fppfTopology :=
    (D.val i).isStack
  haveI : (D.val i).objects.fullsubcategory.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  have hlocDi : SmoothArtin.IsLocalObjectProperty Scheme.etaleTopology
      (D.val i).objects :=
    (SmoothArtin.fullsubcategory_isStack_iff Scheme.etaleTopology
      (fun S ↦ (Zᵢ i).isGroupoid S.unop) (D.val i).objects).mp inferInstance
  -- Extensionality for object properties, pointwise.
  show Pseudofunctor.ObjectProperty.mk _ = Pseudofunctor.ObjectProperty.mk _
  congr 1
  funext T
  ext y
  constructor
  · -- Pullback of the local closure is the local closure of the pullback; that local
    -- closure is contained in `D i` by key1 and étale-locality of `D i`.
    intro hy
    have hy' : (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop T
        (((r i).app T).toFunctor.obj y) := hy
    obtain ⟨R, hR, hRQ⟩ := hy'
    refine hlocDi y _ hR ?_
    intro T' f hf
    have h1 : (chartImage D).prop ⟨op T'⟩
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((r i).app ⟨op T.as.unop⟩).toFunctor.obj y))) := hRQ f hf
    have hnat : ((r i).app ⟨op T'⟩).toFunctor.obj
          (((Zᵢ i).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y) ≅
          ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((r i).app ⟨op T.as.unop⟩).toFunctor.obj y)) :=
      (Cat.Hom.toNatIso ((r i).naturality f.op.toLoc)).app y
    have h2 : (chartImage D).prop ⟨op T'⟩
        (((r i).app ⟨op T'⟩).toFunctor.obj
          (((Zᵢ i).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)) := by
      haveI := hchartIso.isClosedUnderIsomorphisms ⟨op T'⟩
      exact ((chartImage D).prop ⟨op T'⟩).prop_of_iso hnat.symm h1
    haveI : (D.val i).objects.IsClosedUnderIsomorphisms :=
      (D.val i).isClosedUnderIsomorphisms
    exact key1 _ h2
  · -- A point of `D i` maps into the `i`-th chart image, hence into its local closure.
    intro hy
    show (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop T
      (((r i).app T).toFunctor.obj y)
    obtain ⟨_, _, _, _, hcontains, _, _, _, _, _, _⟩ :=
      SmoothArtin.local_saturated_predicates Scheme.etaleTopology
        (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
    apply hcontains
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨i, ?_⟩
    rw [saturatedImage_prop_iff]
    exact ⟨⟨y, hy⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms.IntrinsicConeDescent
