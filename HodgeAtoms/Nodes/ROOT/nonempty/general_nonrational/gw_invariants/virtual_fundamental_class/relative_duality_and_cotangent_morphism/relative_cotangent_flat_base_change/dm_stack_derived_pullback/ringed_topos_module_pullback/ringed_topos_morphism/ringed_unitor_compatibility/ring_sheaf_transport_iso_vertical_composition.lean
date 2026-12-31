module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.finite_product_comm_ring_object_transport

public meta import HodgeAtoms.Blueprint.Attr

/-!
# Coherence of ring-object transport comparisons

Let A and B be cartesian monoidal categories and let T_F be the commutative-ring-object
transport functor supplied by `CategoryTheory.finiteProductCommRingObjectTransport` for a
braided functor F : A ⥤ B. Write ι_A for its supplied identity comparison, κ_(F,G) for its
supplied composition comparison, and N(e) for its supplied natural-isomorphism comparison.
The supplied comparisons satisfy N(Iso.refl F) = Iso.refl (T_F) and
N(e ≪≫ d) = N(e) ≪≫ N(d). They also satisfy the left and right unitor coherence equations
N(Functor.leftUnitor F) = κ_(𝟭 A,F) ≪≫ Functor.isoWhiskerRight ι_A (T_F) ≪≫
Functor.leftUnitor (T_F), and
N(Functor.rightUnitor F) = κ_(F,𝟭 B) ≪≫ Functor.isoWhiskerLeft (T_F) ι_B ≪≫
Functor.rightUnitor (T_F). The displayed composites use the native functor associators.
These equations concern only the supplied transport comparisons; they do not assert either
ringed-topos parent conclusion. The quantification below allows arbitrary common object and
morphism universes and includes empty categories.

The identity and composition comparison components in the supplied bundle are constructed
from `Functor.mapMonIdIso`/`Functor.mapAddMonIdIso` and
`Functor.mapMonCompIso`/`Functor.mapAddMonCompIso`. In Mathlib those comparisons are
`NatIso.ofComponents` with `Mon.mkIso (.refl _)`; the bundle uses those component maps to
build its commutative-ring-object isomorphisms. The unitor equations below are checked by
extensionality against those definitions and the identity components of
`Functor.leftUnitor` and `Functor.rightUnitor`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility.ring_sheaf_transport_iso_vertical_composition"]
theorem finiteProductCommRingObjectTransport_comparison_coherence :
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
      (F : A ⥤ B) [F.Braided],
      (finiteProductCommRingObjectTransport.2.2.2.1 A B F F (Iso.refl F)).1 =
        Iso.refl ((finiteProductCommRingObjectTransport.1 A B F).1)) ∧
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
      (F F' F'' : A ⥤ B) [F.Braided] [F'.Braided] [F''.Braided]
      (e : F ≅ F') (d : F' ≅ F''),
      (finiteProductCommRingObjectTransport.2.2.2.1 A B F F'' (e ≪≫ d)).1 =
        (finiteProductCommRingObjectTransport.2.2.2.1 A B F F' e).1 ≪≫
          (finiteProductCommRingObjectTransport.2.2.2.1 A B F' F'' d).1) ∧
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
      (F : A ⥤ B) [F.Braided],
      (finiteProductCommRingObjectTransport.2.2.2.1 A B ((𝟭 A) ⋙ F) F
        (Functor.leftUnitor F)).1 =
        (finiteProductCommRingObjectTransport.2.2.1 A A B (𝟭 A) F) ≪≫
          Functor.isoWhiskerRight (finiteProductCommRingObjectTransport.2.1 A)
            ((finiteProductCommRingObjectTransport.1 A B F).1) ≪≫
          Functor.leftUnitor ((finiteProductCommRingObjectTransport.1 A B F).1)) ∧
    (∀ (A B : Type u) [Category.{v} A] [CartesianMonoidalCategory A] [BraidedCategory A]
      [Category.{v} B] [CartesianMonoidalCategory B] [BraidedCategory B]
      (F : A ⥤ B) [F.Braided],
      (finiteProductCommRingObjectTransport.2.2.2.1 A B (F ⋙ 𝟭 B) F
        (Functor.rightUnitor F)).1 =
        (finiteProductCommRingObjectTransport.2.2.1 A B B F (𝟭 B)) ≪≫
          Functor.isoWhiskerLeft ((finiteProductCommRingObjectTransport.1 A B F).1)
            (finiteProductCommRingObjectTransport.2.1 B) ≪≫
          Functor.rightUnitor ((finiteProductCommRingObjectTransport.1 A B F).1)) := by
  constructor
  · intro A B _ _ _ _ _ _ F _
    ext R
    simp [finiteProductCommRingObjectTransport]
  constructor
  · intro A B _ _ _ _ _ _ F F' F'' _ _ _ e d
    ext R
    simp [finiteProductCommRingObjectTransport]
  constructor
  · intro A B _ _ _ _ _ _ F _
    ext R
    simp [finiteProductCommRingObjectTransport, Functor.leftUnitor]
  · intro A B _ _ _ _ _ _ F _
    ext R
    simp [finiteProductCommRingObjectTransport, Functor.rightUnitor]

end CategoryTheory
