module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition reduction for vanishing of a pulled-back module morphism along a scheme
morphism: if the module pullback of `q` vanishes along the test-scheme morphism determined by
the restriction of `x` to `T'`, then the pullback of the module pullback of `q` along `x` to
`T`, along the induced étale ringed-topos morphism of `f : T' ⟶ T`, vanishes. This is pullback
composition for the induced étale ringed-topos morphisms (Stacks Project Tag 05V5 input at the
level of functors), using the comparison of the restricted test-object morphism with the
composite `schemeStack T' ⟶ schemeStack T ⟶ X`. -/
@[blueprint "module_pullback_zero_restrict"]
theorem modulePullback_map_eq_zero_of_restrict
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (q : M ⟶ N) {T T' : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op T⟩) (f : T' ⟶ T)
    (h : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (projectiveBundlePoint
            (⟨T', (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x⟩ :
              X.toSchPseudofunctor.CoGrothendieck))
          hX (schemeStack_isDeligneMumford T'))).map q = 0) :
    (Sheaf.modulePullback.{u + 1} (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T'))).map
      ((Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T))).map q) = 0 := by
  let x₁ : X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let x₂ : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T', (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x⟩
  let a : x₂ ⟶ x₁ := { base := f, fiber := 𝟙 _ }
  obtain ⟨d, hd⟩ := projectiveBundlePointIso_exists a
  let h₂ := schemeStack_isDeligneMumford T'
  let r₁ := inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hX
    (schemeStack_isDeligneMumford T)
  let r₂ := inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) h₂
  let r₀ := inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hX h₂
  let e := (etaleRingedToposCoherence.2.2 hX h₂ d).choose
  let c := etaleRingedToposCompositionIso (projectiveBundlePoint x₁)
    (schemeStackMap f) hX (schemeStack_isDeligneMumford T) h₂
  let comp := (Sheaf.modulePullback.{u + 1} _ _ r₁) ⋙ Sheaf.modulePullback.{u + 1} _ _ r₂
  let compare := Sheaf.modulePullbackTwoIso.{u + 1} (e.trans c) ≪≫
    Sheaf.modulePullbackCompIso.{u + 1} r₁ r₂
  letI : (Sheaf.modulePullback.{u + 1} _ _ r₂).IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ r₂).isLeftAdjoint
  have h0 : (Sheaf.modulePullback.{u + 1} _ _ r₀).map q = 0 := h
  have key : comp.map q =
      compare.inv.app M ≫ (Sheaf.modulePullback.{u + 1} _ _ r₀).map q ≫
        compare.hom.app N := by
    rw [← Category.assoc, ← compare.inv.naturality q]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  have hcomp : comp.map q = 0 := by
    rw [key, h0]
    simp
  exact hcomp

end HodgeAtoms.Stack
