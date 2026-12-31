module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalLineTrans.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso

/-!
The compatibility of the pointwise tautological-line identifications with the transitions, for the
étale modules, projective-bundle stacks, comparison isomorphisms and sections given as
variables, and the passage to the dual carriers of the tautological line modules.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "pbF" => FiniteLocallyFreeSheaf.pullback
local notation "pbm[" g ", " E ", " E' ", " e "]" =>
  @Scheme.Modules.projectiveBundleMap _ _ g
    (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E))
    (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E'))
    (ObjectProperty.FullSubcategory.property (dualQuasicoherent E))
    (ObjectProperty.FullSubcategory.property (dualQuasicoherent E'))
    (Iso.hom e) (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom e))
local notation "eθ[" T ", " E ", " θ "]" =>
  Iso.app (Scheme.Modules.pullbackId T) (ObjectProperty.FullSubcategory.obj (dualQuasicoherent E)) ≪≫
    Functor.mapIso (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree T))
      (Functor.mapIso FiniteLocallyFreeSheaf.dualFunctor (Iso.op θ))

/-- The pointwise tautological-line identifications through isomorphisms `θ b` of the test
modules, along sections related by `hs`, commute with the transitions of the tautological lines, given
the square `hsq` of the native comparisons. -/
theorem projectiveBundleLineIdIso_transCompat {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor)) {ρ' : ℕ}
    (hG_et : EtaleModuleHasRank G_et ρ')
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (θ : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY' G_et hG_et
          (projectiveBundlePoint (stackProjTestPoint Y' hY' G_et hG_et b)) ≅
        projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint
          (stackProjTestPoint Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b))))
    (hs : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      (stackProjTestSection Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b)).1 =
        (stackProjTestSection Y' hY' G_et hG_et b).1 ≫
          pbm[𝟙 b.base,
            projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint
              (stackProjTestPoint Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b))),
            projectiveBundleTestModule hY' G_et hG_et
              (projectiveBundlePoint (stackProjTestPoint Y' hY' G_et hG_et b)),
            eθ[b.base, projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint
              (stackProjTestPoint Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b))),
              θ b]])
    (hsq : ∀ {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck}
      (f : b' ⟶ b),
      (pbF f.base).map (θ b).hom ≫
          (stackProjNativeComparison Y.X hY F_et hF_et
            ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left).map
              ((Pseudofunctor.CoGrothendieck.map gpl).map f))).hom =
        (stackProjNativeComparison Y'.X hY' G_et hG_et
            ((Pseudofunctor.CoGrothendieck.map
              (stackProjectiveBundleProj Y' hY' G_et hG_et).left).map f)).hom ≫ (θ b').hom)
    {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : b' ⟶ b) :
    (pbF f.base).mapIso (projectiveBundleLineIdIso (θ b) _ _ (hs b)) ≪≫
        tautologicalLineTrans Y' hY' G_et hG_et f =
      tautologicalLineTrans Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).map f) ≪≫
        projectiveBundleLineIdIso (θ b') _ _ (hs b') := by
  rw [tautologicalLineTrans_def, tautologicalLineTrans_def]
  exact projectiveBundleLine_transSquare f.base (θ b) (θ b') _ _ (hsq f) _ _ _ _
    (stackProjTestSection_naturality Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).map f))
    (stackProjTestSection_naturality Y' hY' G_et hG_et f) (hs b) (hs b')

/-- The transition of the tautological line module along an arrow is `tautologicalLineTrans`. -/
theorem stackFiniteLocallyFree_trans_tautologicalLineModule {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    {c' c : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck}
    (f : c' ⟶ c) :
    stackFiniteLocallyFree_trans (tautologicalLineModule Y hY F_et hF_et) f =
      tautologicalLineTrans Y hY F_et hF_et f :=
  stackFiniteLocallyFree_trans_ofTrans (tautologicalLineObj Y hY F_et hF_et)
    (fun f => tautologicalLineTrans Y hY F_et hF_et f)
    (tautologicalLineTrans_id Y hY F_et hF_et)
    (fun f₁ f₂ => tautologicalLineTrans_comp Y hY F_et hF_et f₁ f₂) f

/-- Compatible pointwise identifications of the tautological lines give an isomorphism of the
carriers of the duals (the twisting modules), after pulling back along `gpl`. -/
theorem tautologicalLineModule_dual_carrierIso {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor)) {ρ' : ℕ}
    (hG_et : EtaleModuleHasRank G_et ρ')
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (φiso : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      tautologicalLineObj Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b) ≅
        tautologicalLineObj Y' hY' G_et hG_et b)
    (hφ : ∀ {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck}
      (f : b' ⟶ b),
      (pbF f.base).mapIso (φiso b) ≪≫ tautologicalLineTrans Y' hY' G_et hG_et f =
        tautologicalLineTrans Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).map f) ≪≫
          φiso b') :
    Nonempty ((stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback gpl (tautologicalLineModule Y hY F_et hF_et))).carrier ≅
      (stackFiniteLocallyFree_dual (tautologicalLineModule Y' hY' G_et hG_et)).carrier) :=
  stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_pullback gpl (tautologicalLineModule Y hY F_et hF_et))
    (M₁ := tautologicalLineModule Y' hY' G_et hG_et) φiso
    (fun {b' b} f => by
      rw [stackFiniteLocallyFree_trans_pullback, stackFiniteLocallyFree_trans_tautologicalLineModule,
        stackFiniteLocallyFree_trans_tautologicalLineModule]
      exact hφ f)

/-- The étale pullback of the dual tautological line module along a morphism between
stack projective bundles, from compatible pointwise identifications of the tautological
lines, is isomorphic to the dual tautological line module at the target. -/
theorem tautologicalLineModule_dual_pullback_toEtale_iso {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor)) {ρ' : ℕ}
    (hG_et : EtaleModuleHasRank G_et ρ')
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (hP : IsDeligneMumford (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (hP' : IsDeligneMumford (stackProjectiveBundleStack Y' hY' G_et hG_et).X)
    (φiso : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      tautologicalLineObj Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).obj b) ≅
        tautologicalLineObj Y' hY' G_et hG_et b)
    (hφtrans : ∀ {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck}
      (f : b' ⟶ b),
      (pbF f.base).mapIso (φiso b) ≪≫ tautologicalLineTrans Y' hY' G_et hG_et f =
        tautologicalLineTrans Y hY F_et hF_et ((Pseudofunctor.CoGrothendieck.map gpl).map f) ≪≫
          φiso b') :
    Nonempty (rationalSectionPullbackTarget gpl hP' hP
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual
        (tautologicalLineModule Y hY F_et hF_et))) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual
        (tautologicalLineModule Y' hY' G_et hG_et))) := by
  obtain ⟨d⟩ := tautologicalLineModule_dual_carrierIso Y Y' hY hY' F_et hF_et G_et hG_et
    gpl φiso hφtrans
  have eEt : stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback gpl
          (tautologicalLineModule Y hY F_et hF_et))) ≅
      stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_dual (tautologicalLineModule Y' hY' G_et hG_et)) :=
    { hom := stackFiniteLocallyFree_toEtaleMap d.hom
      inv := stackFiniteLocallyFree_toEtaleMap d.inv
      hom_inv_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, d.hom_inv_id,
          stackFiniteLocallyFree_toEtaleMap_id]
      inv_hom_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, d.inv_hom_id,
          stackFiniteLocallyFree_toEtaleMap_id] }
  obtain ⟨a⟩ := stackFiniteLocallyFree_toEtale_pullback_iso gpl hP hP'
    (stackFiniteLocallyFree_dual (tautologicalLineModule Y hY F_et hF_et))
  obtain ⟨bIso⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso gpl
    (tautologicalLineModule Y hY F_et hF_et)
  exact ⟨a ≪≫ bIso ≪≫ eEt⟩

/-- The étale pullback of the tautological twist along a morphism between stack
projective bundles, from compatible pointwise identifications of the tautological
lines, is isomorphic to the tautological twist at the target. -/
theorem stackTautologicalLineSubbundle_twist_pullback_toEtale_iso {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hgr : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback gl F).pullback x).rank t = ρ)
    (gpl : StackInGroupoids.Hom
      (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback gl F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr)).X
      (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hP : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hP' : IsDeligneMumford (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback gl F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr)).X)
    (φiso : ∀ b : (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback gl F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr)).X.toSchPseudofunctor.CoGrothendieck,
      tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
          ((Pseudofunctor.CoGrothendieck.map gpl).obj b) ≅
        tautologicalLineObj Y' hY' (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback gl F))
          (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr) b)
    (hφtrans : ∀ {b' b : (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback gl F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr)).X.toSchPseudofunctor.CoGrothendieck}
      (f : b' ⟶ b),
      (pbF f.base).mapIso (φiso b) ≪≫ tautologicalLineTrans Y' hY'
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback gl F))
          (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr) f =
        tautologicalLineTrans Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            ((Pseudofunctor.CoGrothendieck.map gpl).map f) ≪≫
          φiso b') :
    Nonempty (rationalSectionPullbackTarget gpl hP' hP
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY F hF).twisting) ≅
      stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y' hY'
        (stackFiniteLocallyFree_pullback gl F) hgr).twisting) := by
  rw [(stackTautologicalLineSubbundle Y hY F hF).twisting_eq,
    (stackTautologicalLineSubbundle Y' hY' (stackFiniteLocallyFree_pullback gl F) hgr).twisting_eq]
  exact tautologicalLineModule_dual_pullback_toEtale_iso Y Y' hY hY'
    (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback gl F))
    (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback gl F) ρ hgr)
    gpl hP hP' φiso hφtrans

/-- The underlying stack in groupoids of the over-category image of a stack over `S`
is the stack itself. -/
theorem StackOver.toOver_left {S : Scheme.{u}} (𝒳 : StackOver S) :
    (StackOver.toOver 𝒳).left = 𝒳.X :=
  rfl

end HodgeAtoms.Stack
