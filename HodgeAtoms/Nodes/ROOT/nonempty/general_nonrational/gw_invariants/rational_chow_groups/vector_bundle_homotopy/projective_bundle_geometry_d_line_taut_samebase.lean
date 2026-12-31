module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_glue_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_at_point_samebase

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The image of a point `σ` of the projective bundle, with its section kept abstract. -/
theorem stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj_exists {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (T : Scheme.{u}) (ξ : Y.X.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).obj (op ⟨T, ξ⟩)) :
    ∃ τ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, ξ⟩),
      τ.1 = σ.1 ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩ ∧
      (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app ⟨op T⟩).toFunctor.obj
          (⟨ξ, ⟨⟨σ⟩⟩⟩ : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).X.toSchPseudofunctor.obj ⟨op T⟩) =
        ⟨ξ, ⟨⟨τ⟩⟩⟩ :=
  ⟨⟨σ.1 ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩, (Category.assoc _ _ _).trans ((congrArg (σ.1 ≫ ·)
      (stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩)).trans σ.2)⟩, rfl,
    stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj Y hY F hF F' hF' iF hEpi ⟨op T⟩ ⟨ξ, ⟨⟨σ⟩⟩⟩⟩

/-- The two image points lie over the same point of `Y`. -/
theorem sameBase_line_at_point_proj {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (T : Scheme.{u}) (ξ : Y.X.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).obj (op ⟨T, ξ⟩))
    (τ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, ξ⟩)) :
    ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨τ⟩⟩⟩ = ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨σ⟩⟩⟩ := rfl

/-- The line comparison at a point, in the form the glueing lemma asks for. -/
theorem sameBase_line_at_point_hom {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (T : Scheme.{u}) (ξ : Y.X.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).obj (op ⟨T, ξ⟩))
    (τ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, ξ⟩))
    (hτ : τ.1 = σ.1 ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T, ξ⟩)
    (hx : ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨τ⟩⟩⟩ = ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨σ⟩⟩⟩) :
    ∃ e : (stackTautologicalLineSubbundle Y hY F hF).line.pullback ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩ ≅
        (stackTautologicalLineSubbundle Y hY F' hF').line.pullback ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩,
      e.hom ≫ (stackFiniteLocallyFree_pullbackHom
          ((stackTautologicalLineSubbundle Y hY F' hF').inclusion ≫
            stackFiniteLocallyFree_pullbackMap (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).left iF) ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩ :
          (stackTautologicalLineSubbundle Y hY F' hF').line.pullback ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩ ⟶
            F.pullback ⟨T, ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨σ⟩⟩⟩⟩) =
        (stackFiniteLocallyFree_pullbackHom (stackTautologicalLineSubbundle Y hY F hF).inclusion ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩ :
          (stackTautologicalLineSubbundle Y hY F hF).line.pullback ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩ ⟶
            F.pullback ⟨T, ((stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left.app ⟨op T⟩).toFunctor.obj ⟨ξ, ⟨⟨τ⟩⟩⟩⟩) ≫
          eqToHom (pullback_fiber_congr F hx) := by
  obtain ⟨e, he⟩ := sameBase_line_at_point Y hY F hF F' hF' iF hEpi T ξ σ τ hτ
  refine ⟨e, ObjectProperty.hom_ext _ ?_⟩
  have h1 := pullbackHom_tautInclusion_comp Y hY F' F hF' iF ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩
  have h2 := stackFiniteLocallyFree_pullbackHom_tautInclusion Y hY F hF ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩
  have h3 := congrArg (fun f => f.hom) (flf_comp_eqToHom_self
    (stackFiniteLocallyFree_pullbackHom (stackTautologicalLineSubbundle Y hY F hF).inclusion ⟨T, ⟨ξ, ⟨⟨τ⟩⟩⟩⟩) rfl)
  exact ((congrArg (e.hom.hom ≫ ·) h1).trans (he.trans h2.symm)).trans h3.symm

/-- The tautological inclusions are compatible with the map of projective bundles. -/
theorem stackProjectiveBundle_sameBaseMapOfDualEpi_taut_of_mono {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (hmono : ∀ x, Mono (stackFiniteLocallyFree_pullbackHom iF x).hom) :
    let p := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    let p' := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let taut' := stackTautologicalLineSubbundle Y hY F' hF'
    let f := stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi
    let hf : f.left ≫ p.left = p'.left :=
      stackProjectiveBundle_sameBaseMapOfDualEpi_proj Y hY F hF F' hF' iF hEpi
    ∃ hLine : (stackFiniteLocallyFree_pullback f.left taut.line).carrier ≅ taut'.line.carrier,
      hLine.inv ≫
        stackFiniteLocallyFree_pullbackMap f.left taut.inclusion ≫
        (stackFiniteLocallyFree_pullbackCompIso f.left p.left F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hf) =
      taut'.inclusion ≫ stackFiniteLocallyFree_pullbackMap p'.left iF := by
  intro p p' taut taut' f hf
  refine exists_line_of_pointwise_image_same f.left p.left p'.left hf F taut.line taut.inclusion
    taut'.line _ (mono_pullbackHom_tautInclusion_comp Y hY F' _ hF' iF hmono) (fun T w => ?_)
  obtain ⟨ξ, ⟨⟨σ⟩⟩⟩ := w
  obtain ⟨τ, hτ, hz⟩ := stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj_exists Y hY F hF F' hF' iF hEpi T ξ σ
  have hx := sameBase_line_at_point_proj Y hY F hF F' hF' T ξ σ τ
  exact ⟨_, hz, hx, sameBase_line_at_point_hom Y hY F hF F' hF' iF hEpi T ξ σ τ hτ hx⟩

end HodgeAtoms.Stack
