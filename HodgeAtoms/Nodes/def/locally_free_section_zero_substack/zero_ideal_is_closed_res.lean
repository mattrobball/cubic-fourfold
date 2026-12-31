module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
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

/-- For an arbitrary morphism `q : M ⟶ N` of sheaves of `R`-modules on the small étale site of a
Deligne–Mumford stack `X`, the object property requiring that the module pullback of `q` vanishes
along a test-scheme morphism is closed under restriction along scheme morphisms. -/
@[blueprint "locally_free_section_zero_isClosedUnderMapObj"]
theorem modulePullback_zero_isClosedUnderMapObj
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (q : M ⟶ N) :
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          q = 0⟩
    P.IsClosedUnderMapObj := by
  refine ⟨?_⟩
  intro T₁ T₂ x hx f
  let x₁ : X.toSchPseudofunctor.CoGrothendieck := ⟨T₁.as.unop, x⟩
  let x₂ : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T₂.as.unop, (X.toSchPseudofunctor.map f).toFunctor.obj x⟩
  let a : x₂ ⟶ x₁ := { base := f.as.unop, fiber := 𝟙 _ }
  obtain ⟨d, hd⟩ := projectiveBundlePointIso_exists a
  let h₂ := schemeStack_isDeligneMumford x₂.base
  let r₁ := inducedEtaleRingedToposMorphism (projectiveBundlePoint x₁) hX
    (schemeStack_isDeligneMumford x₁.base)
  let r₂ := inducedEtaleRingedToposMorphism (schemeStackMap a.base)
    (schemeStack_isDeligneMumford x₁.base) h₂
  let r₀ := inducedEtaleRingedToposMorphism (projectiveBundlePoint x₂) hX h₂
  let e := (etaleRingedToposCoherence.2.2 hX h₂ d).choose
  let c := etaleRingedToposCompositionIso (projectiveBundlePoint x₁)
    (schemeStackMap a.base) hX (schemeStack_isDeligneMumford x₁.base) h₂
  let comp := (Sheaf.modulePullback.{u + 1} _ _ r₁) ⋙ Sheaf.modulePullback.{u + 1} _ _ r₂
  let compare := Sheaf.modulePullbackTwoIso.{u + 1} (e.trans c) ≪≫
    Sheaf.modulePullbackCompIso.{u + 1} r₁ r₂
  letI : (Sheaf.modulePullback.{u + 1} _ _ r₂).IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ r₂).isLeftAdjoint
  change (Sheaf.modulePullback.{u + 1} _ _ r₁).map q = 0 at hx
  have hcomp : comp.map q = 0 := by
    change (Sheaf.modulePullback.{u + 1} _ _ r₂).map ((Sheaf.modulePullback.{u + 1} _ _ r₁).map q) = 0
    rw [hx]
    exact Functor.map_zero _ _ _
  change (Sheaf.modulePullback.{u + 1} _ _ r₀).map q = 0
  calc
    (Sheaf.modulePullback.{u + 1} _ _ r₀).map q =
        (𝟙 _) ≫ (Sheaf.modulePullback.{u + 1} _ _ r₀).map q := by simp
    _ = (compare.hom.app M ≫ compare.inv.app M) ≫
        (Sheaf.modulePullback.{u + 1} _ _ r₀).map q := by simp
    _ = compare.hom.app M ≫
        (compare.inv.app M ≫ (Sheaf.modulePullback.{u + 1} _ _ r₀).map q) := by
          simp
    _ = compare.hom.app M ≫ (comp.map q ≫ compare.inv.app N) := by
          rw [← compare.inv.naturality q]
    _ = compare.hom.app M ≫ (0 ≫ compare.inv.app N) := by rw [hcomp]
    _ = 0 := by simp

end HodgeAtoms.Stack
