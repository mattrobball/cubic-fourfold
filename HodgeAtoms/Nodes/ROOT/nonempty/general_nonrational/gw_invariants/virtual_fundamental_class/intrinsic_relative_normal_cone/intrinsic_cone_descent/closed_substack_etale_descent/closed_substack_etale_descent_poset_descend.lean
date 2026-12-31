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
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_fppf_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend_closed_immersion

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
@[blueprint "closed_substack_etale_descent_poset_descend"]
theorem closedSubstack_etale_descent_poset_descend {S : Scheme.{u}}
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
    ∀ D : Compatible, ∃ E : ClosedSubstack Z,
      (∀ i : I, inverseImage (r i) E.objects = (D.val i).objects) ∧
      (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
        E.objects.prop ⟨op T⟩ z ↔
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z) := by
  intro Zᵢ r Compatible inclusion chartImage localMembership D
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
  obtain ⟨_, hPmap, hPiso, _, _, _, _, _, _, _, _⟩ :=
    SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
  haveI : (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).IsClosedUnderMapObj :=
    hPmap
  haveI : (SmoothArtin.localClosure Scheme.etaleTopology
      (chartImage D)).IsClosedUnderIsomorphisms := hPiso
  have hA : ∀ i : I, inverseImage (r i)
      (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)) =
      (D.val i).objects :=
    closedSubstack_etale_descent_poset_descend_inv
      hX hZ p π U s v hvOver hvEtale hvSurj D
  have hisStack : (SmoothArtin.localClosure Scheme.etaleTopology
      (chartImage D)).fullsubcategory.IsStack Scheme.fppfTopology :=
    (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S ↦ Z.isGroupoid S.unop)
      (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D))).mpr
      (closedSubstack_etale_descent_poset_descend_fppf_local
        hX hZ p π U s v hvOver hvEtale hvSurj D)
  refine ⟨⟨_, hPiso, hPmap, hisStack, ?_⟩, fun i ↦ hA i, fun T z ↦ Iff.rfl⟩
  exact (HodgeAtoms.Stack.isClosedImmersion_iff_isRepresentableWith _).mpr
    (closedSubstack_etale_descent_poset_descend_closed_immersion
      hX hZ p π U s v hvOver hvEtale hvSurj D hA)

end HodgeAtoms.IntrinsicConeDescent
