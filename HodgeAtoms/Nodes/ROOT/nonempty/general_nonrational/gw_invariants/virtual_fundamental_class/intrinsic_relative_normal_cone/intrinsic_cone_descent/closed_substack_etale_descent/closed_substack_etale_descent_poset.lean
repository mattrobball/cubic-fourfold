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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_descend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_monotone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_membership
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_unique_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset_identifies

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
@[blueprint "closed_substack_etale_descent_poset"]
theorem closedSubstack_etale_descent_poset {S : Scheme.{u}}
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
    ∃ descend : ClosedSubstack Z ≃o Compatible,
      (∀ (D : ClosedSubstack Z) (i : I),
        (((descend D).val i).objects : (Zᵢ i).toSchPseudofunctor.ObjectProperty) =
          inverseImage (r i) D.objects) ∧
      (∀ (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T)),
        (descend.symm D).objects.prop ⟨op T⟩ z ↔
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z) ∧
      (∀ (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T))
        (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T),
        (∀ a : R.I₀, ∃ i : I,
          (saturatedImage (v i)).prop ⟨op (R.X a)⟩
            ((atTest(π, R.X a)).obj (restrict(Z, R.f a, z)))) →
          ((descend.symm D).objects.prop ⟨op T⟩ z ↔ localMembership D T z R)) ∧
      (∀ (D : Compatible) (E : ClosedSubstack Z),
        (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
          ∃ R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ a : R.I₀,
            ∃ (i : I) (y : fibre(schemeStack (U i), R.X a))
              (e : (atTest(π, R.X a)).obj (restrict(Z, R.f a, z)) ≅
                (atTest(v i, R.X a)).obj y),
              (D.val i).objects.prop ⟨op (R.X a)⟩ ⟨restrict(Z, R.f a, z), y, e⟩ ↔
                E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z))) →
        E = descend.symm D) ∧
      (∀ (D : Compatible) (i : I),
        let d := inclusion (descend.symm D)
        IsAlgebraicStack (D.val i).toStack ∧
        morphismIdentifies (inclusion (D.val i)) (snd[d, r i])) := by
  obtain ⟨F, hF⟩ := closedSubstack_etale_descent_poset_forward
    hX hZ p π U s v hvOver hvEtale hvSurj
  have hdesc := closedSubstack_etale_descent_poset_descend
    hX hZ p π U s v hvOver hvEtale hvSurj
  choose G0 hG0 using hdesc
  have hL : ∀ D : ClosedSubstack Z, G0 (F D) = D := fun D ↦
    closedSubstack_etale_descent_poset_unique
      hX hZ p π U s v hvOver hvEtale hvSurj
      (F D) (G0 (F D)) D (fun i ↦ (hG0 (F D)).1 i) (fun i ↦ (hF D i).symm)
  have hR : ∀ D, F (G0 D) = D := by
    intro D
    apply Subtype.ext
    funext i
    apply ClosedSubstack.ext
    exact (hF (G0 D) i).trans ((hG0 D).1 i)
  have hrel : ∀ {a b : ClosedSubstack Z}, F a ≤ F b ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      have hcomp : ∀ i, ((F a).val i) ≤ ((F b).val i) := fun i ↦ h i
      have hmono := closedSubstack_etale_descent_poset_monotone
        hX hZ p π U s v hvOver hvEtale hvSurj
        (F a) (F b) (G0 (F a)) (G0 (F b))
        (fun i ↦ (hG0 (F a)).1 i) (fun i ↦ (hG0 (F b)).1 i) hcomp
      rwa [hL a, hL b] at hmono
    · intro h i T x hx
      rw [hF a i] at hx
      rw [hF b i]
      exact h _ _ hx
  refine ⟨⟨⟨F, G0, hL, hR⟩, hrel⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun D i ↦ hF D i
  · exact fun D T z ↦ (hG0 D).2 T z
  · exact fun D T z R hR ↦ closedSubstack_etale_descent_poset_membership
      hX hZ p π U s v hvOver hvEtale hvSurj D (G0 D) (hG0 D).2 T z R hR
  · exact fun D E hE ↦ closedSubstack_etale_descent_poset_unique_local
      hX hZ p π U s v hvOver hvEtale hvSurj D E (G0 D) (hG0 D).2 hE
  · exact fun D i ↦
      ⟨(closedSubstack_etale_descent_poset_identifies
        hX hZ p π U s v hvOver hvEtale hvSurj D i).1,
      (closedSubstack_etale_descent_poset_identifies
        hX hZ p π U s v hvOver hvEtale hvSurj D i).2 (G0 D) (hG0 D).1⟩

end HodgeAtoms.IntrinsicConeDescent
