module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.induced_equal
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exists_pullback_homology_comparisons
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.homology_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- A derived comparison between the pullbacks along two equal maps induces a comparison of the
pullbacks of each cohomology module, computed by the homology comparison of the first map. -/
theorem exists_induced_iso_of_equal {P X : StackInGroupoids.{u}}
    (p a : StackInGroupoids.Hom P X) (e : a = p) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hP).obj K ≅ (dmStackDerivedPullback a hX hP).obj K) (n : ℤ)
    (ep : DerivedCategory.homologyFunctor (DifferentialStackModules X) n ⋙
        dmModulePullback p hX hP ≅
      dmStackDerivedPullback p hX hP ⋙
        DerivedCategory.homologyFunctor (DifferentialStackModules P) n)
    (hep : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hX hP) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep)) :
    ∃ l : (dmModulePullback p hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K) ≅
        (dmModulePullback a hX hP).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K),
      IsInducedCohomologyLinearization p a hX hP K δ.hom n l.hom ∧
      l.hom ≫ (dmModulePullbackCongr hX hP e).hom.app
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K) =
        ep.hom.app K ≫ (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map
          (δ ≪≫ dmStackDerivedPullbackEqualityAppIso a p e hX hP K).hom ≫ ep.inv.app K := by
  let k := (dmModulePullbackCongr hX hP e).app
    ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj K)
  let β := δ ≪≫ dmStackDerivedPullbackEqualityAppIso a p e hX hP K
  let l := ep.app K ≪≫ (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).mapIso β ≪≫
    (ep.app K).symm ≪≫ k.symm
  have hl : l.hom ≫ k.hom = ep.hom.app K ≫
      (DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map β.hom ≫
        ep.inv.app K := by
    simp only [l, Iso.trans_hom, Iso.symm_hom, Category.assoc, k.inv_hom_id]
    rfl
  exact ⟨l, isInducedCohomologyLinearization_of_equal p a hX hP K δ.hom n l.hom ep hep e hl, hl⟩

/-- A conjugated action on cohomology satisfies the induced comparison
and has the expected coefficients, before imposing the linearization laws. -/
theorem exists_homology_torus_action {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (n : ℤ)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    ∃ (hM : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).obj K))
      (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) :
        StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S)).X
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) hY
          (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).obj K) ≅
        (dmModulePullback (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
          (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).obj K)),
      @IsInducedCohomologyLinearization (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S)).X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S))
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)
        (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
        (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S)).X) K
        desc.descentIso.hom n l.hom ∧
      ∀ χ, (DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).map
          (derivedWeightProjector r Y hY K desc χ) =
        dmModuleWeightProjectorOfProjFormula r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S))
          hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)
          (splitTorusProjectionFormula r (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)
          ((DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).obj K) hM
          (l.hom ≫ (dmModulePullbackCongr hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY)
            (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)).hom.app
              ((DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n).obj K)) χ := by
  have hM := (isDmSmallQcoh_iff hY K).mp desc.quasicoherent n
  obtain ⟨ep, _, hep, _⟩ := exists_pullback_homology_comparisons r Y hY n desc
  obtain ⟨l, hi, hl⟩ := exists_induced_iso_of_equal _ _
    (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y) hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ : StackOver S) hY) K desc.descentIso n ep hep
  refine ⟨hM, l, hi, fun χ => ?_⟩
  rw [derivedWeightProjector_def r Y hY K desc χ, derivedWeightCoaction_def r Y hY K desc,
    trivialActionDescentAut_def r Y hY K desc]
  exact homology_splitTorus_coefficient r Y hY K desc.quasicoherent n χ hM ep _ _ hl

end HodgeAtoms
