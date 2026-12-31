module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.object_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.stable_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction

/-! # Lifting stable maps of a fixed class over small extensions -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- If maps from genus-zero prestable curves to `Y` lift over a small extension, then stable maps
of class `β` lift over it, as objects of the pseudofunctor of stable maps of class `β`. -/
theorem exists_stableMap_lift_of_smallExtension (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (b : Spec B' ⟶ Spec (CommRingCat.of ℂ))
    (hmap : ∀ ⦃X X' : Scheme.{0}⦄ (f : X ⟶ Spec B) (f' : X' ⟶ Spec B') (p : X ⟶ X'),
      PrestableFamily f' → GenusZero f' → IsPullback p f f' (Spec.map φ) →
      ∀ μ : X ⟶ Y.over.left, μ ≫ Y.structureMap = f ≫ Spec.map φ ≫ b →
        ∃ μ' : X' ⟶ Y.over.left, p ≫ μ' = μ ∧ μ' ≫ Y.structureMap = f' ≫ b)
    (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (Spec.map φ ≫ b))⟩) :
    ∃ y : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk b)⟩,
      Nonempty (((degreeStableMapProperty Y n β).fullsubcategory.map (Over.homMk (Spec.map φ) :
        Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj y ≅ x) := by
  let g : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b := Over.homMk (Spec.map φ)
  have hsurj : Surjective g.left := by
    have h1 : IsLocalRing B' := hφ.1
    have h2 : IsLocalRing B := hφ.2.1
    have h3 : IsArtinianRing B' := hφ.2.2.1
    exact ⟨fun y => ⟨IsLocalRing.closedPoint B,
      Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' _ _⟩⟩
  obtain ⟨y, ⟨e⟩⟩ := exists_markedMap_lift_of_smallExtension Y.structureMap n φ hφ b hmap x.obj
  have := degreeStableMapProperty_closedUnderIso Y n β ⟨op (Over.mk (Spec.map φ ≫ b))⟩
  have hy : (degreeStableMapProperty Y n β).prop ⟨op (Over.mk b)⟩ y :=
    degreeStableMapProperty_of_surjective Y n β g y
      (((degreeStableMapProperty Y n β).prop _).prop_of_iso e.symm x.property)
  exact ⟨⟨y, hy⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end HodgeAtoms.Stack
