module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A morphism of stacks admitting fppf local lifts detects equality of closed substacks by inverse image. -/
theorem closedSubstack_eq_of_fppf_lifts
    {X Y : StackInGroupoids.{u}} (t : StackInGroupoids.Hom X Y)
    (hlift : (∀ (T : Scheme.{u}) (b : Y.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
          ∃ y : X.toSchPseudofunctor.obj ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b)))
    (J K : ClosedSubstack Y) (h : J.inverseImage t = K.inverseImage t) : J = K := by
  classical
  have hle : ∀ (W₁ W₂ : ClosedSubstack Y),
      W₁.inverseImage t ≤ W₂.inverseImage t → W₁ ≤ W₂ := by
    intro W₁ W₂ hW
    rw [ClosedSubstack.le_iff]
    rintro ⟨⟨T⟩⟩ x hx
    obtain ⟨W, g, hFlat, hLfp, hSurj, y, hey⟩ := hlift T x
    obtain ⟨ey⟩ := hey
    have : Flat g := hFlat
    have : LocallyOfFinitePresentation g := hLfp
    have : Surjective g := hSurj
    let R : Sieve T := Sieve.generate (Presieve.singleton g)
    have hR : R ∈ Scheme.fppfTopology T :=
      CategoryTheory.Precoverage.generate_mem_toGrothendieck
        (AlgebraicGeometry.Scheme.Hom.singleton_mem_fppfPrecoverage g)
    have : W₂.objects.IsClosedUnderIsomorphisms := W₂.isClosedUnderIsomorphisms
    have : W₂.objects.IsClosedUnderMapObj := W₂.isClosedUnderMapObj
    have : Y.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.isStack
    have : W₂.objects.fullsubcategory.IsStack Scheme.fppfTopology := W₂.isStack
    have hxW : W₁.objects.prop ⟨op W⟩ ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) :=
      W₁.isClosedUnderMapObj.map_obj hx g.op.toLoc
    have htyW : W₁.objects.prop ⟨op W⟩ ((t.app ⟨op W⟩).toFunctor.obj y) :=
      (W₁.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op W⟩).of_iso ey.symm hxW
    have h1 : (W₁.inverseImage t).objects.prop ⟨op W⟩ y :=
      (W₁.mem_inverseImage_iff t ⟨op W⟩ y).mpr htyW
    have h2 : (W₂.inverseImage t).objects.prop ⟨op W⟩ y :=
      (ClosedSubstack.le_iff.mp hW) ⟨op W⟩ y h1
    have hty₂W : W₂.objects.prop ⟨op W⟩ ((t.app ⟨op W⟩).toFunctor.obj y) :=
      (W₂.mem_inverseImage_iff t ⟨op W⟩ y).mp h2
    have hxW₂ : W₂.objects.prop ⟨op W⟩ ((Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) :=
      (W₂.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op W⟩).of_iso ey hty₂W
    refine (SmoothArtin.local_saturated_predicates Scheme.fppfTopology
      (fun S => Y.isGroupoid S.unop) W₂.objects).1.mp inferInstance x R hR ?_
    intro T' f hf
    change ∃ (U : Scheme.{u}) (h : T' ⟶ U) (g' : U ⟶ T),
      Presieve.singleton g g' ∧ h ≫ g' = f at hf
    rcases hf with ⟨U, h, g', hg', rfl⟩
    cases hg'
    refine ((W₂.objects.prop ⟨op T'⟩).prop_iff_of_iso
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc)).app x)).mpr ?_
    exact W₂.isClosedUnderMapObj.map_obj hxW₂ h.op.toLoc
  exact le_antisymm (hle J K h.le) (hle K J h.ge)

end HodgeAtoms.Stack
