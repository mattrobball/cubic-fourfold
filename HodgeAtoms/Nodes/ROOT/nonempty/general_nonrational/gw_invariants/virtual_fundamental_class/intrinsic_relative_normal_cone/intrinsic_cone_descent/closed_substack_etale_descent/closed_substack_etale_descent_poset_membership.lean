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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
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
@[blueprint "closed_substack_etale_descent_poset_membership"]
theorem closedSubstack_etale_descent_poset_membership {S : Scheme.{u}}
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
    ∀ (D : Compatible) (E : ClosedSubstack Z),
      (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
        E.objects.prop ⟨op T⟩ z ↔
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z) →
      ∀ (T : Scheme.{u}) (z : fibre(Z, T))
        (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T),
        (∀ a : R.I₀, ∃ i : I,
          (saturatedImage (v i)).prop ⟨op (R.X a)⟩
            ((atTest(π, R.X a)).obj (restrict(Z, R.f a, z)))) →
        (E.objects.prop ⟨op T⟩ z ↔ localMembership D T z R) := by
  intro Zᵢ r Compatible inclusion chartImage localMembership D E hE T z R hRcov
  -- Key transfer: a point of `Zᵢ i` whose `r i`-image lies in some chart `D j`
  -- already lies in `D i`, by the compatibility of `D` on the overlap.
  have key1 : ∀ {i : I} {T' : Scheme.{u}} (p : (Zᵢ i).toSchPseudofunctor.obj ⟨op T'⟩),
      (chartImage D).prop ⟨op T'⟩ (((r i).app ⟨op T'⟩).toFunctor.obj p) →
      (D.val i).objects.prop ⟨op T'⟩ p := by
    intro i T' p hp
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hp
    rw [saturatedImage_prop_iff] at hj
    obtain ⟨d, ⟨e⟩⟩ := hj
    have hq : (D.val j).objects.prop ⟨op T'⟩
        (((inclusion (D.val j)).app ⟨op T'⟩).toFunctor.obj d) := d.property
    let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (r i) (r j)).obj ⟨op T'⟩ :=
      ⟨p, ((inclusion (D.val j)).app ⟨op T'⟩).toFunctor.obj d, e.symm⟩
    have hcomp := congrArg (fun P ↦ P.prop ⟨op T'⟩ w) (D.property i j)
    have hiff : (D.val i).objects.prop ⟨op T'⟩
        (((fst[r i, r j]).app ⟨op T'⟩).toFunctor.obj w) ↔
        (D.val j).objects.prop ⟨op T'⟩
        (((snd[r i, r j]).app ⟨op T'⟩).toFunctor.obj w) := by
      exact (inverseImage_prop_iff _ _ _ _).symm.trans
        ((iff_of_eq hcomp).trans (inverseImage_prop_iff _ _ _ _))
    exact hiff.mpr hq
  constructor
  · intro hzE a
    obtain ⟨i, hi⟩ := hRcov a
    refine ⟨i, ?_⟩
    rw [saturatedImage_prop_iff] at hi
    obtain ⟨y, ⟨e⟩⟩ := hi
    set za := restrict(Z, R.f a, z) with hza
    -- the point of `Zᵢ i` over `R.X a` determined by `z` and the chosen chart lift
    let pa : (Zᵢ i).toSchPseudofunctor.obj ⟨op (R.X a)⟩ := ⟨za, y, e.symm⟩
    obtain ⟨S, hS, hQS⟩ := (hE T z).mp hzE
    have hQiso : ∀ {T' : Scheme.{u}} {w w' : fibre(Z, T')} (e : w ≅ w'),
        (chartImage D).prop ⟨op T'⟩ w → (chartImage D).prop ⟨op T'⟩ w' := by
      intro T' w w' e hw
      obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hw
      refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
      rw [saturatedImage_prop_iff] at hj ⊢
      obtain ⟨d, ⟨ed⟩⟩ := hj
      exact ⟨d, ⟨ed ≪≫ e⟩⟩
    haveI : (D.val i).objects.IsClosedUnderIsomorphisms :=
      (D.val i).isClosedUnderIsomorphisms
    haveI : (D.val i).objects.IsClosedUnderMapObj := (D.val i).isClosedUnderMapObj
    haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.fppfTopology := (Zᵢ i).isStack
    have hloc : SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology (D.val i).objects :=
      (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
        (fun S ↦ (Zᵢ i).isGroupoid S.unop) (D.val i).objects).mp (D.val i).isStack
    have hpa : (D.val i).objects.prop ⟨op (R.X a)⟩ pa := by
      refine hloc pa (S.pullback (R.f a)) ?_ ?_
      · exact Scheme.fppfTopology.pullback_stable _
          (AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology T hS)
      · intro T'' g hg
        have hcomp := hQS (g ≫ R.f a) hg
        have hiso : ((Z.toSchPseudofunctor.map (g ≫ R.f a).op.toLoc).toFunctor.obj z) ≅
            ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj za) :=
          (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
            g.op.toLoc)).app z
        have hQg : (chartImage D).prop ⟨op T''⟩
            (((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj za)) :=
          hQiso hiso hcomp
        have hnat : ((r i).app ⟨op T''⟩).toFunctor.obj
              (((Zᵢ i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj pa) ≅
            ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj za) :=
          (Cat.Hom.toNatIso ((r i).naturality g.op.toLoc)).app pa
        have hQr : (chartImage D).prop ⟨op T''⟩
            (((r i).app ⟨op T''⟩).toFunctor.obj
              (((Zᵢ i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj pa)) :=
          hQiso hnat.symm hQg
        exact key1 _ hQr
    rw [saturatedImage_prop_iff]
    exact ⟨⟨pa, hpa⟩, ⟨Iso.refl _⟩⟩
  · intro hloc
    apply (hE T z).2
    exact (SmoothArtin.localClosure_saturatedImages_iff
      (fun i ↦ inclusion (D.val i) ≫ r i) z).2 ⟨R, hloc⟩

end HodgeAtoms.IntrinsicConeDescent
