module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_iso_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_additive_equiv

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- On an affine chart, evaluating two-term finite locally free small étale complexes
at the identity chart identifies derived morphisms with homotopy classes of maps
between the complexes of global sections. -/
@[blueprint "affine_etale_presentation_homotopy"]
theorem affineEtalePresentationHomotopy
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let U := ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object
    let Γ := SheafOfModules.forget (EtaleRing(W)) ⋙
      PresheafOfModules.evaluation (EtaleRing(W)).obj (op U)
    let Γc := Γ.mapHomologicalComplex (ComplexShape.up ℤ)
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    let q := HomotopyCategory.quotient _ (ComplexShape.up ℤ)
    (∃ e : (Q.obj P ⟶ Q.obj P') ≃+ (q.obj (Γc.obj P) ⟶ q.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = q.map (Γc.map f)) ∧
    (∀ a : Q.obj P ⟶ Q.obj P', ∃ f : P ⟶ P', Q.map f = a) ∧
    (∀ f g : P ⟶ P', Q.map f = Q.map g → Nonempty (Homotopy f g)) ∧
    (∀ f : P ⟶ P', IsIso (Q.map f) → ∃ e : HomotopyEquiv P P', e.hom = f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact affine_etale_presentation_homotopy_additive_equiv W P P' hP hP' hFreeP hFreeP'
  · exact affine_etale_presentation_homotopy_lift W P P' hP hP' hFreeP hFreeP'
  · exact affine_etale_presentation_homotopy_hom_unique W P P' hP hP' hFreeP hFreeP'
  · exact affine_etale_presentation_homotopy_iso_equiv W P P' hP hP' hFreeP hFreeP'

end HodgeAtoms
