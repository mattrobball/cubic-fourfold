module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_over_chart
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
  HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Rank frames on a single surjective étale chart give rank frames on the stack. -/
theorem etaleModuleHasRank_of_atlas_frames {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hGqc : G.IsQuasicoherent)
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (hSurj₀ : IsRepresentableWith (HoldsViaSome @Surjective) p₀)
    (qE : (projectiveBundleTestEtalePullback hY G p₀).LocalGeneratorsData.{u + 1})
    (hqE : qE.IsLocallyFreeData) (hrankE : ∀ i, Nonempty ((qE.generators i).I ≃ Fin ρ)) :
    EtaleModuleHasRank G ρ := by
  classical
  obtain ⟨qZ, hqZ, hrankZ⟩ :=
    HodgeAtoms.Stack.etaleModuleHasRank_over_chart hY G ρ hGqc p₀ hEt₀ qE hqE hrankE
  let Z₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj U₀,
      v := (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
        Y.toSchPseudofunctor from p₀), isEtale := hEt₀ }
  have homAZ0 : HodgeAtoms.Stack.atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance) ⟶ Z₀ :=
    HodgeAtoms.Stack.atlasOpenChart_id_hom U₀ p₀ hEt₀
  have hcov : (HodgeAtoms.Stack.etaleTopology Y.toSchPseudofunctor).CoversTop
      (fun _ : ULift.{u + 1} Unit => Z₀) := by
    intro Q
    apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact HodgeAtoms.Stack.etaleSiteHom_isEtale Y hY f
    · intro xpt
      obtain ⟨Z, fQ, fA, z, hz⟩ :=
        HodgeAtoms.Stack.atlasOpenChart_site_point_lift
          (HodgeAtoms.Stack.atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
          (HodgeAtoms.Stack.atlasOpenChart_full_surjective U₀ p₀ hEt₀ hSurj₀) Q xpt
      exact ⟨Z, fQ, ⟨ULift.up (), ⟨fA ≫ homAZ0⟩⟩, z, hz⟩
  have : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      HasSheafify ((HodgeAtoms.Stack.etaleTopology Y.toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  have : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ((HodgeAtoms.Stack.etaleTopology Y.toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  have : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      HasSheafify (((HodgeAtoms.Stack.etaleTopology Y.toSchPseudofunctor).over X).over W)
        AddCommGrpCat.{u + 1} :=
    fun X W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      (((HodgeAtoms.Stack.etaleTopology Y.toSchPseudofunctor).over X).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X W => by infer_instance
  have : ∀ j : ULift.{u + 1} Unit, ((fun _ : ULift.{u + 1} Unit => qZ) j).IsLocallyFreeData :=
    fun _ => hqZ
  refine HodgeAtoms.Stack.EtaleModuleHasRank.intro
    (SheafOfModules.LocalGeneratorsData.bind (fun _ : ULift.{u + 1} Unit => Z₀) hcov
      (fun _ => qZ)) inferInstance ?_
  intro i
  have hgenI : ((SheafOfModules.LocalGeneratorsData.bind
        (fun _ : ULift.{u + 1} Unit => Z₀) hcov (fun _ => qZ)).generators i).I =
      (qZ.generators ((SheafOfModules.LocalGeneratorsData.bind_I
        (fun _ : ULift.{u + 1} Unit => Z₀) hcov (fun _ => qZ)).mp i).2).I := by
    rw [SheafOfModules.LocalGeneratorsData.bind_generators]
    have cast_I (U V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (h : U = V)
        (G' : (G.over U).GeneratingSections) :
        (cast (congrArg (fun X => (G.over X).GeneratingSections) h) G').I = G'.I := by
      cases h
      rfl
    exact (cast_I _ _ (congrFun (SheafOfModules.LocalGeneratorsData.bind_X
      (fun _ : ULift.{u + 1} Unit => Z₀) hcov (fun _ => qZ)) i).symm _).trans
      (SheafOfModules.GeneratingSections.ofIteratedSlice_I _)
  exact ⟨Equiv.cast hgenI |>.trans (hrankZ _).some⟩

set_option backward.isDefEq.respectTransparency false in
/-- Rank frames on pullbacks to test schemes give rank frames on the stack. -/
theorem etaleModuleHasRank_of_test_frames {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hGqc : G.IsQuasicoherent)
    (hframes : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Y),
      ∃ q : (projectiveBundleTestEtalePullback hY G p).LocalGeneratorsData.{u + 1},
        q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ)) :
    EtaleModuleHasRank G ρ := by
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.exists_etale_atlas
  obtain ⟨qE, hqE, hrankE⟩ := hframes U₀ p₀
  exact etaleModuleHasRank_of_atlas_frames hY G ρ hGqc U₀ p₀ hEt₀ hSurj₀ qE hqE hrankE

end HodgeAtoms.Stack
