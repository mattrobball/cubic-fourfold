module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_global_sections_pointwise_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_section_bases
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The small étale realization has finite local bases without a constant-rank assumption. -/
theorem stackFiniteLocallyFree_toEtale_finiteLocalFrames {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (F : StackFiniteLocallyFreeModule Y) :
    ∃ q : (stackFiniteLocallyFree_toEtale F).LocalGeneratorsData.{u + 1},
      q.IsLocallyFreeData ∧ q.IsFiniteType := by
  classical
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.exists_etale_atlas
  let E := F.pullback (schemePointObject p₀)
  obtain ⟨𝒱, h𝒱⟩ :=
    (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  let X : ULift.{u + 1, u} 𝒱.I₀ → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    fun j : ULift.{u + 1, u} 𝒱.I₀ => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down) (𝒱.map_prop j.down)
  have hX : (etaleTopology Y.toSchPseudofunctor).CoversTop X :=
    atlas_open_charts_coversTop hY U₀ p₀ hEt₀ hSurj₀ (ULift.{u + 1, u} 𝒱.I₀) (fun j => 𝒱.X j.down)
      (fun j => 𝒱.f j.down) (fun j => 𝒱.map_prop j.down) (fun t => by
        obtain ⟨i, w, hw⟩ := 𝒱.exists_eq t
        exact ⟨ULift.up i, w, hw⟩)
  have frames : ∀ j : ULift.{u + 1, u} 𝒱.I₀, ∃ (n : ℕ)
      (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier (X j))),
      ∀ (k : (X j).V.obj.Elements) (x : Y.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth (X j) k),
        ∃ b : Module.Basis (Fin n)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj (op x))
            (F.carrier.val.obj (op x)),
          ∀ i, b i = (F.carrier.val.map φ.op).hom ((s i).1 k) := by
    intro j
    obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 j.down
    have : Finite I := hI
    let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f j.down)).obj E).obj ≅
        (FiniteLocallyFreeSheaf.free (𝒱.X j.down) I).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ e ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm
    exact ⟨Nat.card I, sections_from_frame F (Nat.card I) U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down)
      (𝒱.map_prop j.down) I hI (Finite.equivFin I) ⟨ObjectProperty.isoMk _ e'⟩⟩
  apply finiteLocalFrames_of_sectionBases (stackFiniteLocallyFree_toEtale F) X hX
  intro i
  obtain ⟨n, s, hs⟩ := frames i
  refine ⟨n, fun k => stackFiniteLocallyFree_toEtaleSection F (op (X i)) (s k), ?_⟩
  intro V f
  let t := fun k => etaleGlobalSectionsRestrict F.carrier f (s k)
  have hb := etaleGlobalSections_combination_bijective F V t
    (fun j => hs ((NatTrans.mapElements f.φ.hom).obj j) _ (etaleSiteHomToCoGroth f j))
  let T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V) →+
      (stackFiniteLocallyFree_toEtale F).val.obj (op V) :=
    AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection F (op V))
      (stackFiniteLocallyFree_toEtaleSection_add F (op V))
  let φ := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  have : IsIso φ := isIso_toSheafify _ (structurePresheaf_isSheaf Y)
  let e : globalFunctions V.V.obj ≃ (structureSheaf Y.toSchPseudofunctor).obj.obj (op V) :=
    Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (φ.app (op V)))
  let a := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  have ht : Function.Bijective T := stackFiniteLocallyFree_toEtaleSection_bijective F (op V)
  convert (ht.comp hb).comp a.symm.bijective using 1
  funext b
  obtain ⟨c, rfl⟩ := a.surjective b
  rw [Function.comp_apply, a.symm_apply_apply, Function.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (congrArg (fun z : (stackFiniteLocallyFree_toEtale F).val.obj (op V) =>
    (a c j) • z) (stackFiniteLocallyFree_toEtaleSection_naturality F f.op (s j)).symm).trans
      (stackFiniteLocallyFree_toEtaleSection_smul F (op V) (c j) (t j)).symm

end HodgeAtoms.Stack
