module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

set_option maxRecDepth 2048 in
/-- Membership in a descended closed substack is the local membership condition over
an étale cover, when the charts jointly cover the base in the étale-local sense of
saturated images: after restriction to each piece of the cover, the point lies in the
saturated image, in the target stack, of some chart inclusion followed by projection. -/
@[blueprint "closed_substack_etale_descent_effectivity_local_membership"]
theorem closedSubstack_etale_descent_effectivity_local_membership
    {X Z : StackInGroupoids.{u}}
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type u} (U : I → Scheme.{u})
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    let jointlyCovers := fun {J : Type u} {W : J → Scheme.{u}}
        (w : ∀ j, (schemeStack (W j)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ↦
      ∀ (T : Scheme.{u}) (x : fibre(X, T)),
        ∃ R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ a : R.I₀,
          ∃ j : J, (saturatedImage (w j)).prop ⟨op (R.X a)⟩ (restrict(X, R.f a, x))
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
    let localMembership := fun (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T))
        (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T) ↦
      ∀ a : R.I₀, ∃ i : I,
        (saturatedImage (inclusion (D.val i) ≫ r i)).prop ⟨op (R.X a)⟩
          (restrict(Z, R.f a, z))
    let descendType := ClosedSubstack Z ≃o Compatible
    (descend : descendType) →
    (∀ (D : ClosedSubstack Z) (i : I),
      (((descend D).val i).objects : (Zᵢ i).toSchPseudofunctor.ObjectProperty) =
        inverseImage (r i) D.objects) →
    (jointlyCovers (W := U) v) →
    ∀ (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T)),
      (descend.symm D).objects.prop ⟨op T⟩ z ↔ ∃ R, localMembership D T z R := by
  intro _jc _Zi _r _Compat _incl _locMem _descType descend hdesc hcover D T z
  have hDi : ∀ i, (D.val i).objects =
      inverseImage (_r i) (descend.symm D).objects := by
    intro i
    have h1 := hdesc (descend.symm D) i
    rw [descend.apply_symm_apply] at h1
    exact h1
  have hmem : ∀ {i : I} {T' : Scheme.{u}}
      (p : (_Zi i).toSchPseudofunctor.obj ⟨op T'⟩),
      (D.val i).objects.prop ⟨op T'⟩ p ↔
        (descend.symm D).objects.prop ⟨op T'⟩
          (((_r i).app ⟨op T'⟩).toFunctor.obj p) := by
    intro i T' p
    exact (iff_of_eq (congrArg (fun P ↦ P.prop ⟨op T'⟩ p) (hDi i))).trans
      (inverseImage_prop_iff _ _ _ _)
  haveI : (descend.symm D).objects.IsClosedUnderIsomorphisms :=
    (descend.symm D).isClosedUnderIsomorphisms
  haveI : (descend.symm D).objects.IsClosedUnderMapObj :=
    (descend.symm D).isClosedUnderMapObj
  constructor
  · intro hz
    obtain ⟨R, hR⟩ := hcover T (((π.app ⟨op T⟩).toFunctor.obj z))
    refine ⟨R, fun a ↦ ?_⟩
    obtain ⟨i, hi⟩ := hR a
    refine ⟨i, ?_⟩
    rw [saturatedImage_prop_iff] at hi
    obtain ⟨y, ⟨e⟩⟩ := hi
    set za := restrict(Z, R.f a, z) with hza
    have eπ : ((π.app ⟨op (R.X a)⟩).toFunctor.obj za) ≅
        restrict(X, R.f a, ((π.app ⟨op T⟩).toFunctor.obj z)) :=
      (Cat.Hom.toNatIso (π.naturality (R.f a).op.toLoc)).app z
    let pa : (_Zi i).toSchPseudofunctor.obj ⟨op (R.X a)⟩ :=
      ⟨za, y, eπ.trans e.symm⟩
    have hzaE : (descend.symm D).objects.prop ⟨op (R.X a)⟩ za :=
      Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj _ hz
        (R.f a).op.toLoc
    have hpa : (D.val i).objects.prop ⟨op (R.X a)⟩ pa := (hmem pa).mpr hzaE
    rw [saturatedImage_prop_iff]
    exact ⟨⟨pa, hpa⟩, ⟨Iso.refl _⟩⟩
  · rintro ⟨R, hloc⟩
    have hza_of_a : ∀ a : R.I₀,
        (descend.symm D).objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) := by
      intro a
      obtain ⟨i, hi⟩ := hloc a
      rw [saturatedImage_prop_iff] at hi
      obtain ⟨d, ⟨e⟩⟩ := hi
      have hd : (D.val i).objects.prop ⟨op (R.X a)⟩
          (((_incl (D.val i)).app ⟨op (R.X a)⟩).toFunctor.obj d) := d.property
      have hr : (descend.symm D).objects.prop ⟨op (R.X a)⟩
          (((_r i).app ⟨op (R.X a)⟩).toFunctor.obj
            (((_incl (D.val i)).app ⟨op (R.X a)⟩).toFunctor.obj d)) :=
        (hmem _).mp hd
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e hr
    haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
    have hlocE : SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology
        (descend.symm D).objects :=
      (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
        (fun S ↦ Z.isGroupoid S.unop) (descend.symm D).objects).mp
        (descend.symm D).isStack
    refine hlocE z (Sieve.generate (Presieve.ofArrows R.X R.f)) ?_ ?_
    · exact AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology T
        ((Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
          ⟨R, Sieve.le_generate _⟩)
    · intro T' f hf
      obtain ⟨_, g, _, ⟨a⟩, rfl⟩ := hf
      have h1 : (descend.symm D).objects.prop ⟨op T'⟩
          (((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (restrict(Z, R.f a, z)))) :=
        Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj _
          (hza_of_a a) g.op.toLoc
      have hiso : ((Z.toSchPseudofunctor.map (g ≫ R.f a).op.toLoc).toFunctor.obj z) ≅
          ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (restrict(Z, R.f a, z))) :=
        (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
          g.op.toLoc)).app z
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso hiso.symm h1

end HodgeAtoms.IntrinsicConeDescent
