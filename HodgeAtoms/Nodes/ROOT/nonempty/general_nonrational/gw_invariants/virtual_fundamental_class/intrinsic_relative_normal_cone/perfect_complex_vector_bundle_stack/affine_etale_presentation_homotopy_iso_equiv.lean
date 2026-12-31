module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_hom_unique

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- Every cochain map of two-term finite locally free étale complexes that is an isomorphism in
the derived category is a homotopy equivalence, with itself as forward cochain map. -/
@[blueprint "affine_etale_presentation_homotopy_iso_equiv"]
theorem affine_etale_presentation_homotopy_iso_equiv
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    ∀ f : P ⟶ P', IsIso (Q.map f) →
      HomologicalComplex.homotopyEquivalences _ (ComplexShape.up ℤ) f := by
  intro _Q f hf
  have : IsIso ((DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map f) := hf
  obtain ⟨g, hg⟩ := affine_etale_presentation_homotopy_lift W P' P hP' hP
    hFreeP' hFreeP (inv
      ((DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map f))
  have hfg : (DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map (f ≫ g) =
      (DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map (𝟙 P) := by
    rw [Functor.map_comp, hg, CategoryTheory.Functor.map_id]
    exact IsIso.hom_inv_id _
  have hgf : (DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map (g ≫ f) =
      (DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))).map (𝟙 P') := by
    rw [Functor.map_comp, hg, CategoryTheory.Functor.map_id]
    exact IsIso.inv_hom_id _
  obtain ⟨h1⟩ := affine_etale_presentation_homotopy_hom_unique W P P hP hP hFreeP hFreeP
    (f ≫ g) (𝟙 P) hfg
  obtain ⟨h2⟩ := affine_etale_presentation_homotopy_hom_unique W P' P' hP' hP' hFreeP' hFreeP'
    (g ≫ f) (𝟙 P') hgf
  exact ⟨{ hom := f, inv := g, homotopyHomInvId := h1, homotopyInvHomId := h2 }, rfl⟩

end HodgeAtoms
