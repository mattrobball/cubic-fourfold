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
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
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
@[blueprint "closed_substack_etale_descent_poset_monotone"]
theorem closedSubstack_etale_descent_poset_monotone {S : Scheme.{u}}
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
    ∀ (D D' : Compatible) (E E' : ClosedSubstack Z),
      (∀ i : I, inverseImage (r i) E.objects = (D.val i).objects) →
      (∀ i : I, inverseImage (r i) E'.objects = (D'.val i).objects) →
      (∀ i : I, (D.val i) ≤ (D'.val i)) →
      E ≤ E' := by
  intro Zi r Comp incl chartImg locMemb D D' E E' hE hE' hle
  have hE2 : ∀ i : I, inverseImage (fst[π, v i]) E.objects = (D.val i).objects := hE
  have hE'2 : ∀ i : I, inverseImage (fst[π, v i]) E'.objects = (D'.val i).objects := hE'
  rw [ClosedSubstack.le_iff]
  intro X0 x hx
  obtain ⟨R, hR⟩ := (SmoothArtin.localClosure_saturatedImages_iff v
    ((π.app X0).toFunctor.obj x)).mp
    (hvSurj X0.as.unop ((π.app X0).toFunctor.obj x))
  haveI : E'.objects.IsClosedUnderIsomorphisms := E'.isClosedUnderIsomorphisms
  haveI : E'.objects.IsClosedUnderMapObj := E'.isClosedUnderMapObj
  haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology := by
    haveI := Z.isStack
    exact Pseudofunctor.IsStack.of_le Scheme.etaleTopology_le_fppfTopology
  haveI : E'.objects.fullsubcategory.IsStack Scheme.etaleTopology := by
    haveI := E'.isStack
    exact Pseudofunctor.IsStack.of_le Scheme.etaleTopology_le_fppfTopology
  have hlocal : SmoothArtin.IsLocalObjectProperty Scheme.etaleTopology E'.objects :=
    (SmoothArtin.fullsubcategory_isStack_iff Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) E'.objects).mp inferInstance
  have hcover : ∀ a : R.I₀, E'.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, x)) := by
    intro a
    obtain ⟨i, hi⟩ := hR a
    rw [Stack.saturatedImage_prop] at hi
    obtain ⟨y, ⟨e0⟩⟩ := hi
    have enat : ((π.app ⟨op (R.X a)⟩).toFunctor.obj (restrict(Z, R.f a, x))) ≅
        ((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj
          ((π.app X0).toFunctor.obj x)) :=
      (Cat.Hom.toNatIso (π.naturality (R.f a).op.toLoc)).app x
    let w : fibre(twoFibreProductStack π (v i), R.X a) :=
      ⟨restrict(Z, R.f a, x), y, enat ≪≫ e0.symm⟩
    have hrw : ((fst[π, v i]).app ⟨op (R.X a)⟩).toFunctor.obj w =
        restrict(Z, R.f a, x) := rfl
    have hxE : E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, x)) :=
      E.isClosedUnderMapObj.map_obj hx (R.f a).op.toLoc
    have hDi : (D.val i).objects.prop ⟨op (R.X a)⟩ w := by
      have h1 : (inverseImage (fst[π, v i]) E.objects).prop ⟨op (R.X a)⟩ w :=
        (Stack.inverseImage_prop_iff (fst[π, v i]) E.objects ⟨op (R.X a)⟩ w).mpr
          (by rw [hrw]; exact hxE)
      rwa [hE2 i] at h1
    have hDi' : (D'.val i).objects.prop ⟨op (R.X a)⟩ w :=
      ClosedSubstack.le_iff.mp (hle i) _ w hDi
    have h2 : (inverseImage (fst[π, v i]) E'.objects).prop ⟨op (R.X a)⟩ w := by
      rw [hE'2 i]
      exact hDi'
    have h2' := (Stack.inverseImage_prop_iff (fst[π, v i]) E'.objects
      ⟨op (R.X a)⟩ w).mp h2
    rwa [hrw] at h2'
  refine hlocal x (Sieve.generate (Presieve.ofArrows R.X R.f)) ?_ ?_
  · exact (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨R, Sieve.le_generate _⟩
  · rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
    have key : E'.objects.prop ⟨op T'⟩
        ((Z.toSchPseudofunctor.map (g ≫ R.f a).op.toLoc).toFunctor.obj x) ↔
        E'.objects.prop ⟨op T'⟩
          ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((Z.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj x)) :=
      (E'.objects.prop _).prop_iff_of_iso
        ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
          g.op.toLoc)).app x)
    refine key.mpr ?_
    exact E'.isClosedUnderMapObj.map_obj (hcover a) g.op.toLoc

end HodgeAtoms.IntrinsicConeDescent
