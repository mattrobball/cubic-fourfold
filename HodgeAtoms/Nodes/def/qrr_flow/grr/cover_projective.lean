module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.projective_bridge
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceRationalPoint
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.ProjectiveDivisorReduction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry (IsProjectiveMorphism projectiveSpaceOver)
open Stacks.SectionsVanishingOnSubscheme (isProjectiveMorphism_comp_of_isClosedImmersion)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- A projective presentation can always be taken in positive ambient dimension. -/
theorem qrrPositiveEmbedding {X S : Scheme.{0}} {f : X ⟶ S} (h : IsProjectiveMorphism f) :
    ∃ (m : ℕ) (e : X ⟶ projectiveSpaceOver (m+1) S), IsClosedImmersion e ∧
      e ≫ (projectiveSpaceOver (m+1) S ↘ S) = f := by
  obtain ⟨_ | m, i, hi, rfl⟩ := h
  · obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.exists_section_projectiveSpaceOver S 1
    have := Stacks.AlgebraicGeometry.isProper_projectiveSpaceOver 1 S
    have : IsClosedImmersion (s ≫ (projectiveSpaceOver 1 S ↘ S)) := by rw [hs]; infer_instance
    have : IsClosedImmersion s := IsClosedImmersion.of_comp s (projectiveSpaceOver 1 S ↘ S)
    exact ⟨0, (i ≫ (projectiveSpaceOver 0 S ↘ S)) ≫ s, by infer_instance,
      by rw [Category.assoc, hs, Category.comp_id]⟩
  · exact ⟨m, i, hi, rfl⟩

/-- A finite generating system embeds the corresponding projective bundle in a projective space over the base. -/
theorem qrrGeneratedProjective {X : Scheme.{0}} (b : X ⟶ B₀) (E : X.Modules) [E.IsQuasicoherent]
    {I : Type} [Finite I] (φ : SheafOfModules.free I ⟶ E) [Epi φ] :
    IsProjectiveMorphism E.projectiveBundleπ := by
  let V : (B₀).Modules := SheafOfModules.free I
  let W : X.Modules := SheafOfModules.free I
  have : IsProjective (𝟙 B₀) := complexSpecIdentity_isProjective
  have : IsGrothendieckProjective V.projectiveBundleπ :=
    ⟨⟨V, inferInstance, inferInstance, 𝟙 V.projectiveBundle, inferInstance, Category.id_comp _⟩⟩
  have hV : IsProjectiveMorphism V.projectiveBundleπ := by
    apply (isProjective_iff_isProjectiveMorphism _).mp
    simpa only [Category.comp_id] using projectiveBundleOverProjectiveComplexScheme (𝟙 B₀) V.projectiveBundleπ
  let e : (Scheme.Modules.pullback b).obj V ≅ W :=
    Stacks.AlgebraicGeometry.Scheme.Modules.pullbackFreeIso b I
  have pb := Stack.projectiveBundleMap_ofIso_isPullback b V W e
  have hW : IsProjectiveMorphism W.projectiveBundleπ := by
    simpa only [pb.isoPullback_hom_snd] using
      isProjectiveMorphism_comp_of_isClosedImmersion pb.isoPullback.hom (hV.baseChange b)
  let a := (Scheme.Modules.pullbackId X).hom.app W ≫ φ
  have : IsClosedImmersion (Scheme.Modules.projectiveBundleMap (𝟙 X) W E a) :=
    Scheme.Modules.projectiveBundleMap_id_isClosedImmersion_of_epi W E a
  simpa only [Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ, Category.comp_id] using
    isProjectiveMorphism_comp_of_isClosedImmersion (Scheme.Modules.projectiveBundleMap (𝟙 X) W E a) hW

/-- A curve embedded in the product of a globally generated projective bundle with a projective target embeds into a positive-dimensional projective space over its base. -/
theorem qrrGraphProjective {X C Y : Scheme.{0}} (b : X ⟶ B₀) (E : X.Modules) [E.IsQuasicoherent]
    {I : Type} [Finite I] (φ : SheafOfModules.free I ⟶ E) [Epi φ] (y : Y ⟶ B₀)
    (hy : IsProjectiveMorphism y) (f : C ⟶ X)
    (j : C ⟶ pullback (E.projectiveBundleπ ≫ b) y) [IsClosedImmersion j]
    (hj : j ≫ pullback.fst _ _ ≫ E.projectiveBundleπ = f) :
    ∃ (m : ℕ) (e : C ⟶ projectiveSpaceOver (m+1) X), IsClosedImmersion e ∧
      e ≫ (projectiveSpaceOver (m+1) X ↘ X) = f := by
  have h : IsProjectiveMorphism (pullback.fst (E.projectiveBundleπ ≫ b) y) := by
    have pb := (IsPullback.of_hasPullback (E.projectiveBundleπ ≫ b) y).flip
    simpa only [pb.isoPullback_hom_snd] using
      isProjectiveMorphism_comp_of_isClosedImmersion pb.isoPullback.hom
        (hy.baseChange (E.projectiveBundleπ ≫ b))
  apply qrrPositiveEmbedding
  rw [← hj]
  exact isProjectiveMorphism_comp_of_isClosedImmersion j (h.comp (qrrGeneratedProjective b E φ))

end HodgeAtoms
