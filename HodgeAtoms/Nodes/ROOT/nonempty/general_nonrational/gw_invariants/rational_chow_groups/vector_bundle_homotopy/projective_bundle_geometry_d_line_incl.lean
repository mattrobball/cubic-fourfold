module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A map of finite locally free sheaves is a monomorphism when its underlying map is. -/
theorem flf_mono_of_hom {T : Scheme.{u}} {A B : FiniteLocallyFreeSheaf T} (f : A ⟶ B)
    (h : Mono f.hom) : Mono f :=
  ⟨fun _ _ hab => ObjectProperty.hom_ext _ ((cancel_mono f.hom).mp (congrArg (·.hom) hab))⟩

/-- The pointwise form of the tautological inclusion followed by a pulled-back map. -/
theorem pullbackHom_tautInclusion_comp {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F N : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (φ : F.carrier ⟶ N.carrier)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_pullbackHom ((stackTautologicalLineSubbundle Y hY F hF).inclusion ≫
      stackFiniteLocallyFree_pullbackMap (stackProjectiveBundleProj Y hY
        (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left φ) y).hom =
      tautologicalInclAtPoint Y hY F hF y ≫
        (stackFiniteLocallyFree_pullbackHom φ (stackProjTestPoint Y hY
          (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).hom := by
  refine (congrArg (·.hom) (stackFiniteLocallyFree_pullbackHom_comp
    (stackTautologicalLineSubbundle Y hY F hF).inclusion
    (stackFiniteLocallyFree_pullbackMap _ φ) y)).trans ?_
  have h := stackFiniteLocallyFree_pullbackHom_pullbackMap (stackProjectiveBundleProj Y hY
    (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left φ y
  exact congrArg₂ (· ≫ ·) (stackFiniteLocallyFree_pullbackHom_tautInclusion Y hY F hF y)
    (congrArg (fun f => f.hom) h)

/-- That composite is a monomorphism at every point when `φ` is. -/
theorem mono_pullbackHom_tautInclusion_comp {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F N : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (φ : F.carrier ⟶ N.carrier) (hφ : ∀ x, Mono (stackFiniteLocallyFree_pullbackHom φ x).hom)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    Mono (stackFiniteLocallyFree_pullbackHom
      ((stackTautologicalLineSubbundle Y hY F hF).inclusion ≫
        stackFiniteLocallyFree_pullbackMap (stackProjectiveBundleProj Y hY
          (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left φ) y) := by
  refine flf_mono_of_hom _ ?_
  rw [pullbackHom_tautInclusion_comp Y hY F N hF φ y]
  have h1 : Mono (tautologicalInclAtPoint Y hY F hF y) := by
    rw [tautologicalInclAtPoint_eq]
    exact mono_schemeTautologicalInclAtSection_comp (T := y.base) _ _ _ _
      ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF _)).isIso_hom
  exact @mono_comp _ _ _ _ _ _ h1 _ (hφ _)

end HodgeAtoms.Stack
