module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionAffineChart
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.monoidal_map_curry_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_point_map_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_map_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_initial_point
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.scheme_open_detect
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u


set_option backward.isDefEq.respectTransparency false in
/-- The hyperplane at infinity in the projective completion `P = P_X(E ⊕ 𝒪_X)`: a closed
substack cut out by the last coordinate of the tautological inclusion. -/
@[blueprint "projective_completion_hyperplane_exists"]
theorem projectiveCompletionHyperplaneExists
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    ∃ (H : ClosedSubstack P.X)
      (hH : IsDeligneMumford (H.toStackOver P).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (H.toStackOver P) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (H.toStackOver P)),
      ∀ (T : Scheme.{u}) (x : P.X.toSchPseudofunctor.obj (.mk (Opposite.op T))),
        H.objects.prop (.mk (Opposite.op T)) x ↔
          projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0 := by
  intro P
  have hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
      HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
      stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
  let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
    (projectiveCompletionTaut X hX.1 E bundle.rank_eq).line)
  let target := stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2.left
    (stackFiniteLocallyFree_unit X.X)
  let Ocomm := toCommP.obj (stackFiniteLocallyFree_toEtale target)
  let homLineH := (ihom Ominus1_comm).obj Ocomm
  let coord := toCommP.map
    (stackFiniteLocallyFree_toEtaleMap (projectiveCompletionCoordA X hX.1 E bundle.rank_eq))
  let θH : 𝟙_ _ ⟶ homLineH := MonoidalClosed.curry' coord
  have hline_rank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale
      (projectiveCompletionTaut X hX.1 E bundle.rank_eq).line) 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hP.1 _ 1
      (projectiveCompletionTaut X hX.1 E bundle.rank_eq).line_rank_eq
  have hlineFLF : SheafOfModules.isFiniteLocallyFree (structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (projectiveCompletionTaut X hX.1 E bundle.rank_eq).line) := by
    obtain ⟨q, hq, hrank⟩ := hline_rank.exists_frames
    haveI : q.IsLocallyFreeData := hq
    haveI : q.IsFiniteType := by
      constructor
      intro i
      have hf : Finite (q.generators i).I := Finite.of_equiv (Fin 1) (hrank i).some.symm
      exact ⟨hf⟩
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  have htarget_rank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale target) 1 := by
    apply stackFiniteLocallyFree_toEtale_hasRank hP.1 target 1
    intro y t
    have hreal := stackFiniteLocallyFree_pullback_pullback
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2.left
      (stackFiniteLocallyFree_unit X.X) y
    have hrank := congrArg (fun F : FiniteLocallyFreeSheaf y.base => F.rank t) hreal
    have hone := stackFiniteLocallyFree_unit_rank X.X
      ((Pseudofunctor.CoGrothendieck.map
        (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2.left).obj y) t
    exact hrank.trans hone
  have hunitFLF : SheafOfModules.isFiniteLocallyFree (structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale target) := by
    obtain ⟨q, hq, hrank⟩ := htarget_rank.exists_frames
    haveI : q.IsLocallyFreeData := hq
    haveI : q.IsFiniteType := by
      constructor
      intro i
      have hf : Finite (q.generators i).I := Finite.of_equiv (Fin 1) (hrank i).some.symm
      exact ⟨hf⟩
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts P.X hP.1
  have hlineComm : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) Ominus1_comm :=
    restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison P.X) _ hlineFLF
  have hunitComm : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) Ocomm :=
    restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison P.X) _ hunitFLF
  have hHomLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) homLineH :=
    SheafOfModules.isFiniteLocallyFree_ihom Ominus1_comm hlineComm hunitComm
  let H : ClosedSubstack P.X := locallyFreeSectionZeroSubstack hP.1 homLineH hHomLF θH
  refine ⟨H, chowLocalizationClosedGood P H hP, ?_⟩
  intro T x
  let g := projectiveBundlePoint (⟨T, x⟩ : P.X.toSchPseudofunctor.CoGrothendieck)
  let L := Sheaf.modulePullback (structureSheafCommRing P.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hP.1 (schemeStack_isDeligneMumford T))
  have hpoint : L.map θH = 0 ↔
      projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0 := by
    letI : L.Monoidal := Sheaf.modulePullbackMonoidal _ _
      (inducedEtaleRingedToposMorphism g hP.1 (schemeStack_isDeligneMumford T))
    haveI : IsIso (TauCeti.dualTensorIhom Ominus1_comm) :=
      HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
        (structureSheafCommRing P.X.toSchPseudofunctor) Ominus1_comm hlineComm
    obtain ⟨hdual⟩ := (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app
      (Y := Ominus1_comm)).mpr inferInstance
    letI : HasLeftDual Ominus1_comm := hdual
    have hpull : L.map θH = 0 ↔ L.map coord = 0 :=
      monoidal_map_curry_zero_iff L coord
    have hcart : L.map coord = 0 ↔
        projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0 := by
      let y : P.X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
      let line : StackFiniteLocallyFreeModule P.X :=
        (projectiveCompletionTaut X hX.1 E bundle.rank_eq).line
      let δ : line.carrier ⟶ target.carrier :=
        projectiveCompletionCoordA X hX.1 E bundle.rank_eq
      let toT := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom
      let map₁ := toT.map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ))
      have hcompare : L.map coord = 0 ↔ map₁ = 0 :=
        etalePoint_map_zero_iff P hP.1 line target δ y
      have hscheme : map₁ = 0 ↔
          projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0 := by
        have hto : map₁ = 0 ↔
            stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ) = 0 :=
          Functor.map_eq_zero_iff toT
        have hsections := stackFiniteLocallyFree_toEtaleMap_eq_zero_iff
          (stackFiniteLocallyFree_pullbackMap g δ)
        have htest : stackFiniteLocallyFree_toEtalePresheafMap
            (stackFiniteLocallyFree_pullbackMap g δ) = 0 ↔
            projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0 := by
          constructor
          · intro h
            have hopen : ∀ (U : T.Opens),
                let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
                let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
                  chart.v chart.isEtale
                let j₀ : (G.obj U).V.obj.Elements :=
                  Functor.elementsMk (yoneda.obj U.toScheme) (op U.toScheme) (𝟙 U.toScheme)
                (stackFiniteLocallyFree_pullbackMap g δ).val.app
                  (op (etaleElemToCoGroth (G.obj U) j₀)) = 0 := by
              intro U
              exact stackFiniteLocallyFree_toEtalePresheafMap_zero_at_initial
                (stackFiniteLocallyFree_pullbackMap g δ) h _ _
                (Functor.Elements.isInitialYonedaObj U.toScheme)
            apply schemeModule_hom_eq_zero_of_open_pullback_top
            intro U
            let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
            let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
              chart.v chart.isEtale
            let j₀ : (G.obj U).V.obj.Elements :=
              Functor.elementsMk (yoneda.obj U.toScheme) (op U.toScheme) (𝟙 U.toScheme)
            let q := etaleElemToCoGroth (G.obj U) j₀
            let z := (Pseudofunctor.CoGrothendieck.map g).obj q
            let f : q.base ⟶ T := pt (yoneda.obj T) q.fiber
            let a : z ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f
            have hf : f = U.ι := by
              change (𝟙 U.toScheme) ≫ U.ι = U.ι
              exact Category.id_comp _
            have hopenU := hopen U
            change (stackFiniteLocallyFree_pullbackMap g δ).val.app (op q) = 0 at hopenU
            have hcmp : δ.val.app (op z) = 0 := by
              apply ModuleCat.hom_ext
              ext t
              have hpull : (stackFiniteLocallyFree_pullbackMap g δ).val.app (op q) t = 0 := by
                rw [hopenU]
                rfl
              have happ := congrArg (fun k => (k.app (op q)).hom t)
                (stackFiniteLocallyFree_pullbackMap_val g δ)
              have hpush := TauCeti.PresheafOfModules.pushforward₀_map_app_apply
                (Pseudofunctor.CoGrothendieck.map g) δ.val (op q) t
              exact hpush.symm.trans (happ.symm.trans hpull)
            have hpt : (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq z).val.app
                (op ⊤) = 0 :=
              (projectiveCompletionCoordA_app_eq_zero_iff X hX.1 E bundle.rank_eq z).mp hcmp
            obtain ⟨eL, eO, hbc⟩ :=
              projectiveCompletionCoordAAtPoint_baseChange X hX.1 E bundle.rank_eq a
            have htop : ((Scheme.Modules.pullback a.base).map
                (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq y)).app ⊤ = 0 := by
              apply AddCommGrpCat.hom_ext
              ext t
              let ev := SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)
              let e := ev.mapIso eO
              apply (ConcreteCategory.bijective_of_isIso e.hom).1
              have hh := congrArg (fun k => k.val.app (op ⊤) t) hbc
              change eO.hom.val.app (op ⊤)
                  (((Scheme.Modules.pullback a.base).map
                    (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq y)).val.app
                      (op ⊤) t) =
                (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq z).val.app
                  (op ⊤) (eL.hom.val.app (op ⊤) t) at hh
              rw [hpt] at hh
              change eO.hom.val.app (op ⊤)
                  (((Scheme.Modules.pullback a.base).map
                    (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq y)).val.app
                      (op ⊤) t) = eO.hom.val.app (op ⊤) 0
              rw [map_zero]
              exact hh
            change ((Scheme.Modules.pullback f).map
              (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq y)).app ⊤ = 0 at htop
            rw [hf] at htop
            exact htop
          · intro h
            have hbase : ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ y),
                projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq z = 0 := by
              intro z a
              obtain ⟨eL, eO, hbc⟩ :=
                projectiveCompletionCoordAAtPoint_baseChange X hX.1 E bundle.rank_eq a
              change projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq y = 0 at h
              rw [h, Functor.map_zero, Limits.zero_comp] at hbc
              apply (cancel_epi eL.hom).1
              simpa only [Limits.comp_zero] using hbc.symm
            rw [stackFiniteLocallyFree_toEtalePresheafMap_eq_zero_iff]
            intro V s j
            let q := etaleElemToCoGroth V.unop j
            let z := (Pseudofunctor.CoGrothendieck.map g).obj q
            let f : q.base ⟶ T := pt (yoneda.obj T) q.fiber
            let a : z ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f
            have hz : projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq z = 0 :=
              hbase z a
            have hv : (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq z).val.app
                (op ⊤) = 0 := by
              apply ModuleCat.hom_ext
              ext t
              rw [hz]
              exact Stacks.SheafOfModules.zero_val_app_apply _ t
            have hc : (projectiveCompletionCoordA X hX.1 E bundle.rank_eq).val.app (op z) = 0 := by
              rw [projectiveCompletionCoordA_app X hX.1 E bundle.rank_eq z, hv,
                Limits.zero_comp]
            have happ := congrArg (fun k => (k.app (op q)).hom (s.1 j))
              (stackFiniteLocallyFree_pullbackMap_val g δ)
            have hp := TauCeti.PresheafOfModules.pushforward₀_map_app_apply
              (Pseudofunctor.CoGrothendieck.map g) δ.val (op q) (s.1 j)
            have hcapply : δ.val.app (op z) (s.1 j) = 0 := by
              rw [hc]
              rfl
            exact happ.trans (hp.trans hcapply)
        exact hto.trans (hsections.trans htest)
      exact hcompare.trans hscheme
    exact hpull.trans hcart
  have hmem := locallyFreeSectionZeroSubstack_objects_prop hP.1 homLineH hHomLF θH T x
  have hzero := etalePullback_section_zero_iff_imageDual_zero hP.1 homLineH hHomLF θH T g
  exact hmem.trans (hzero.symm.trans hpoint)

end HodgeAtoms.Stack
