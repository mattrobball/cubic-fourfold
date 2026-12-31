module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The projective-bundle map of the identity counit of `pullback (𝟙 X)` is the
identity of `P(E)`. -/
@[blueprint "projective_bundle_map_of_pullback_id"]
theorem projectiveBundleMap_of_pullbackId
    {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    : Epi ((Scheme.Modules.pullbackId X).hom.app E) ∧
      Scheme.Modules.projectiveBundleMap (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).hom.app E) = 𝟙 E.projectiveBundle := by
  constructor
  · infer_instance
  · -- The module-level unit law: transport along `𝟙 X ≫ 𝟙 X = 𝟙 X`, followed by
    -- the counit, is the reassociated composite counit.
    have hpre :
        (Scheme.Modules.pullbackCongr (Category.comp_id (𝟙 X))).hom.app E =
          (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app E ≫
            (Scheme.Modules.pullback (𝟙 X)).map
              ((Scheme.Modules.pullbackId X).hom.app E) := by
      have hTau := Scheme.Modules.pullbackComp_id_hom (𝟙 X) E
      have h2 := congrArg
        (fun t => (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app E ≫ t) hTau
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] at h2
      exact h2
    have hmod :
        (Scheme.Modules.pullbackCongr (Category.comp_id (𝟙 X))).hom.app E ≫
            ((Scheme.Modules.pullbackId X).hom.app E) =
          (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app E ≫
            (Scheme.Modules.pullback (𝟙 X)).map
              ((Scheme.Modules.pullbackId X).hom.app E) ≫
            ((Scheme.Modules.pullbackId X).hom.app E) := by
      rw [hpre]
      simp only [Category.assoc]
    -- Hence the reassociated composite induces the same projective-bundle map.
    have hcongr :=
      projectiveBundleMap_congr_pullback_universe (F := E) (Category.comp_id (𝟙 X))
        ((Scheme.Modules.pullbackId X).hom.app E)
        ((Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app E ≫
          (Scheme.Modules.pullback (𝟙 X)).map
            ((Scheme.Modules.pullbackId X).hom.app E) ≫
          ((Scheme.Modules.pullbackId X).hom.app E)) hmod
    -- Composition of the counit map with itself is that composite.
    have hcomp :=
      projectiveBundleMap_comp_pullback_universe (𝟙 X) (𝟙 X) E E E
        ((Scheme.Modules.pullbackId X).hom.app E)
        ((Scheme.Modules.pullbackId X).hom.app E)
    have hidem :
        Scheme.Modules.projectiveBundleMap (𝟙 X) E E
            ((Scheme.Modules.pullbackId X).hom.app E) ≫
          Scheme.Modules.projectiveBundleMap (𝟙 X) E E
            ((Scheme.Modules.pullbackId X).hom.app E) =
        Scheme.Modules.projectiveBundleMap (𝟙 X) E E
          ((Scheme.Modules.pullbackId X).hom.app E) :=
      hcomp.trans hcongr.symm
    -- The counit map is an isomorphism since its square is a pullback over `𝟙 X`.
    have hpb :=
      HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).app E)
    haveI : IsIso (Scheme.Modules.projectiveBundleMap (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).hom.app E)) :=
      hpb.isIso_fst_of_isIso
    -- Cancel the epimorphism (isomorphism) from idempotence.
    apply (cancel_epi (Scheme.Modules.projectiveBundleMap (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E))).mp
    rw [Category.comp_id]
    exact hidem

end HodgeAtoms
