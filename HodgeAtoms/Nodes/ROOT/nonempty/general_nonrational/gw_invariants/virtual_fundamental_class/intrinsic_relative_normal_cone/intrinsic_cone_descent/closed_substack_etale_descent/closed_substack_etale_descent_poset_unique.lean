module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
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
@[blueprint "closed_substack_etale_descent_poset_unique"]
theorem closedSubstack_etale_descent_poset_unique {S : Scheme.{u}}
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
    ∀ (D : Compatible) (E E' : ClosedSubstack Z),
      (∀ i : I, inverseImage (r i) E.objects = (D.val i).objects) →
      (∀ i : I, inverseImage (r i) E'.objects = (D.val i).objects) →
      E = E' := by
  intro Zi r Compat incl chartIm locMem D E E' hE hE'
  -- A closed substack is étale-local: its full subpseudofunctor is an fppf stack,
  -- hence an étale stack since the étale topology is below the fppf topology.
  have hloc : ∀ Q : ClosedSubstack Z,
      SmoothArtin.IsLocalObjectProperty Scheme.etaleTopology Q.objects := by
    intro Q
    haveI : Q.objects.IsClosedUnderIsomorphisms := Q.isClosedUnderIsomorphisms
    haveI : Q.objects.IsClosedUnderMapObj := Q.isClosedUnderMapObj
    haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
    haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    haveI : Q.objects.fullsubcategory.IsStack Scheme.fppfTopology := Q.isStack
    haveI : Q.objects.fullsubcategory.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    exact (SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S => Z.isGroupoid S.unop) Q.objects).1.mp inferInstance
  haveI : E.objects.IsClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms
  haveI : E.objects.IsClosedUnderMapObj := E.isClosedUnderMapObj
  haveI : E'.objects.IsClosedUnderIsomorphisms := E'.isClosedUnderIsomorphisms
  haveI : E'.objects.IsClosedUnderMapObj := E'.isClosedUnderMapObj
  have key : ∀ (T : Scheme.{u}) (z : fibre(Z, T)),
      E.objects.prop ⟨op T⟩ z ↔ E'.objects.prop ⟨op T⟩ z := by
    intro T z
    obtain ⟨R, hR⟩ := (SmoothArtin.localClosure_saturatedImages_iff v
      ((π.app ⟨op T⟩).toFunctor.obj z)).mp
      (hvSurj T ((π.app ⟨op T⟩).toFunctor.obj z))
    -- On each member of the cover, both memberships are the `D i` membership of the
    -- corresponding point of `Zᵢ i`.
    have hpt : ∀ a : R.I₀,
        E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) ↔
          E'.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := by
      intro a
      obtain ⟨i, hi⟩ := hR a
      obtain ⟨y, ⟨e⟩⟩ := (Stack.saturatedImage_prop_iff (v i) _ _).mp hi
      have e' : (π.app ⟨op (R.X a)⟩).toFunctor.obj (restrict(Z, R.f a, z)) ≅
          ((v i).app ⟨op (R.X a)⟩).toFunctor.obj y :=
        ((Cat.Hom.toNatIso (π.naturality (R.f a).op.toLoc)).app z) ≪≫ e.symm
      have h1 : (D.val i).objects.prop ⟨op (R.X a)⟩
            ⟨restrict(Z, R.f a, z), y, e'⟩ ↔
          E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := by
        rw [← hE i]
        exact Stack.inverseImage_prop_iff (r i) E.objects _ _
      have h2 : (D.val i).objects.prop ⟨op (R.X a)⟩
            ⟨restrict(Z, R.f a, z), y, e'⟩ ↔
          E'.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := by
        rw [← hE' i]
        exact Stack.inverseImage_prop_iff (r i) E'.objects _ _
      exact h1.symm.trans h2
    have hS : Sieve.generate (Presieve.ofArrows R.X R.f) ∈ Scheme.etaleTopology T :=
      (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨R, Sieve.le_generate _⟩
    constructor
    · intro hz
      refine hloc E' z _ hS ?_
      rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
      have h1 : E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) :=
        E.objects.map_obj hz (R.f a).op.toLoc
      have h2 : E'.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := (hpt a).mp h1
      have h3 := E'.objects.map_obj h2 g.op.toLoc
      exact (E'.objects.prop _).prop_of_iso
        (((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
          g.op.toLoc)).app z).symm) h3
    · intro hz
      refine hloc E z _ hS ?_
      rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
      have h1 : E'.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) :=
        E'.objects.map_obj hz (R.f a).op.toLoc
      have h2 : E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := (hpt a).mpr h1
      have h3 := E.objects.map_obj h2 g.op.toLoc
      exact (E.objects.prop _).prop_of_iso
        (((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
          g.op.toLoc)).app z).symm) h3
  apply le_antisymm
  · intro X x hx
    exact (key X.as.unop x).mp hx
  · intro X x hx
    exact (key X.as.unop x).mpr hx

end HodgeAtoms.IntrinsicConeDescent
