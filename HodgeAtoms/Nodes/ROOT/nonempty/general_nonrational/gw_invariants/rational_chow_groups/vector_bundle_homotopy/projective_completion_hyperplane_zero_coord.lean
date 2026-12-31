module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_open_equiv
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.monoidal_map_curry_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_point_map_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_map_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.etale_initial_point
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.scheme_open_detect
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_projection_properties
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionAffineChart
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.invertible_hom_iso_locus
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletion_hyperplaneCoordChar (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r)
    (hHomLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (projectiveCompletionProjPair X hX.1 E hE).1.X.toSchPseudofunctor)) ((ihom ((SheafOfModules.restrictScalars (structureSheafComparison (projectiveCompletionProjPair X hX.1 E hE).1.X).hom).obj (stackFiniteLocallyFree_toEtale (projectiveCompletionTaut X hX.1 E hE).line))).obj ((SheafOfModules.restrictScalars (structureSheafComparison (projectiveCompletionProjPair X hX.1 E hE).1.X).hom).obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX.1 E hE).2.left (stackFiniteLocallyFree_unit X.X))))))
    (T : Scheme.{0})
    (x : (projectiveCompletionProjPair X hX.1 E hE).1.X.toSchPseudofunctor.obj (.mk (Opposite.op T))) :
    (locallyFreeSectionZeroSubstack (stackProjectiveBundle_isDeligneMumford hX.1 _ _)
      ((ihom ((SheafOfModules.restrictScalars (structureSheafComparison (projectiveCompletionProjPair X hX.1 E hE).1.X).hom).obj (stackFiniteLocallyFree_toEtale (projectiveCompletionTaut X hX.1 E hE).line))).obj ((SheafOfModules.restrictScalars (structureSheafComparison (projectiveCompletionProjPair X hX.1 E hE).1.X).hom).obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX.1 E hE).2.left (stackFiniteLocallyFree_unit X.X))))) hHomLF (MonoidalClosed.curry' ((SheafOfModules.restrictScalars (structureSheafComparison (projectiveCompletionProjPair X hX.1 E hE).1.X).hom).map (stackFiniteLocallyFree_toEtaleMap (projectiveCompletionCoordA X hX.1 E hE))))).objects.prop (.mk (Opposite.op T)) x ↔
      projectiveCompletionCoordAAtPoint X hX.1 E hE ⟨T, x⟩ = 0 := by
  let P : StackOver B := (projectiveCompletionProjPair X hX.1 E hE).1
  have hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
      HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
      stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
  let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
    (projectiveCompletionTaut X hX.1 E hE).line)
  let target := stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX.1 E hE).2.left
    (stackFiniteLocallyFree_unit X.X)
  let Ocomm := toCommP.obj (stackFiniteLocallyFree_toEtale target)
  let homLineH := (ihom Ominus1_comm).obj Ocomm
  let coord := toCommP.map
    (stackFiniteLocallyFree_toEtaleMap (projectiveCompletionCoordA X hX.1 E hE))
  let θH : 𝟙_ _ ⟶ homLineH := MonoidalClosed.curry' coord
  have hline_rank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale
      (projectiveCompletionTaut X hX.1 E hE).line) 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hP.1 _ 1
      (projectiveCompletionTaut X hX.1 E hE).line_rank_eq
  have hlineFLF : SheafOfModules.isFiniteLocallyFree (structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (projectiveCompletionTaut X hX.1 E hE).line) := by
    obtain ⟨q, hq, hrank⟩ := hline_rank.exists_frames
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
  let g := projectiveBundlePoint (⟨T, x⟩ : P.X.toSchPseudofunctor.CoGrothendieck)
  let L := Sheaf.modulePullback (structureSheafCommRing P.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hP.1 (schemeStack_isDeligneMumford T))
  have hpoint : L.map θH = 0 ↔
      projectiveCompletionCoordAAtPoint X hX.1 E hE ⟨T, x⟩ = 0 := by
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
        projectiveCompletionCoordAAtPoint X hX.1 E hE ⟨T, x⟩ = 0 := by
      let y : P.X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
      let line : StackFiniteLocallyFreeModule P.X :=
        (projectiveCompletionTaut X hX.1 E hE).line
      let δ : line.carrier ⟶ target.carrier :=
        projectiveCompletionCoordA X hX.1 E hE
      let toT := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom
      let map₁ := toT.map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ))
      have hcompare : L.map coord = 0 ↔ map₁ = 0 :=
        etalePoint_map_zero_iff P hP.1 line target δ y
      have hscheme : map₁ = 0 ↔
          projectiveCompletionCoordAAtPoint X hX.1 E hE ⟨T, x⟩ = 0 := by
        have hto : map₁ = 0 ↔
            stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ) = 0 :=
          Functor.map_eq_zero_iff toT
        have hsections := stackFiniteLocallyFree_toEtaleMap_eq_zero_iff
          (stackFiniteLocallyFree_pullbackMap g δ)
        have htest : stackFiniteLocallyFree_toEtalePresheafMap
            (stackFiniteLocallyFree_pullbackMap g δ) = 0 ↔
            projectiveCompletionCoordAAtPoint X hX.1 E hE ⟨T, x⟩ = 0 := by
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
            have hpt : (projectiveCompletionCoordAAtPoint X hX.1 E hE z).val.app
                (op ⊤) = 0 :=
              (projectiveCompletionCoordA_app_eq_zero_iff X hX.1 E hE z).mp hcmp
            obtain ⟨eL, eO, hbc⟩ :=
              projectiveCompletionCoordAAtPoint_baseChange X hX.1 E hE a
            have htop : ((Scheme.Modules.pullback a.base).map
                (projectiveCompletionCoordAAtPoint X hX.1 E hE y)).app ⊤ = 0 := by
              apply AddCommGrpCat.hom_ext
              ext t
              let ev := SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)
              let e := ev.mapIso eO
              apply (ConcreteCategory.bijective_of_isIso e.hom).1
              have hh := congrArg (fun k => k.val.app (op ⊤) t) hbc
              change eO.hom.val.app (op ⊤)
                  (((Scheme.Modules.pullback a.base).map
                    (projectiveCompletionCoordAAtPoint X hX.1 E hE y)).val.app
                      (op ⊤) t) =
                (projectiveCompletionCoordAAtPoint X hX.1 E hE z).val.app
                  (op ⊤) (eL.hom.val.app (op ⊤) t) at hh
              rw [hpt] at hh
              change eO.hom.val.app (op ⊤)
                  (((Scheme.Modules.pullback a.base).map
                    (projectiveCompletionCoordAAtPoint X hX.1 E hE y)).val.app
                      (op ⊤) t) = eO.hom.val.app (op ⊤) 0
              rw [map_zero]
              exact hh
            change ((Scheme.Modules.pullback f).map
              (projectiveCompletionCoordAAtPoint X hX.1 E hE y)).app ⊤ = 0 at htop
            rw [hf] at htop
            exact htop
          · intro h
            have hbase : ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck) (a : z ⟶ y),
                projectiveCompletionCoordAAtPoint X hX.1 E hE z = 0 := by
              intro z a
              obtain ⟨eL, eO, hbc⟩ :=
                projectiveCompletionCoordAAtPoint_baseChange X hX.1 E hE a
              change projectiveCompletionCoordAAtPoint X hX.1 E hE y = 0 at h
              rw [h, Functor.map_zero, Limits.zero_comp] at hbc
              apply (cancel_epi eL.hom).1
              simpa only [Limits.comp_zero] using hbc.symm
            rw [stackFiniteLocallyFree_toEtalePresheafMap_eq_zero_iff]
            intro V s j
            let q := etaleElemToCoGroth V.unop j
            let z := (Pseudofunctor.CoGrothendieck.map g).obj q
            let f : q.base ⟶ T := pt (yoneda.obj T) q.fiber
            let a : z ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f
            have hz : projectiveCompletionCoordAAtPoint X hX.1 E hE z = 0 :=
              hbase z a
            have hv : (projectiveCompletionCoordAAtPoint X hX.1 E hE z).val.app
                (op ⊤) = 0 := by
              apply ModuleCat.hom_ext
              ext t
              rw [hz]
              exact Stacks.SheafOfModules.zero_val_app_apply _ t
            have hc : (projectiveCompletionCoordA X hX.1 E hE).val.app (op z) = 0 := by
              rw [projectiveCompletionCoordA_app X hX.1 E hE z, hv,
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

theorem projectiveCompletion_taut_isInvertible (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX.1 E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    SheafOfModules.isInvertible y.base
      ((projectiveCompletionTaut X hX.1 E hE).line.pullback y).obj := by
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX.1 F (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  change SheafOfModules.isInvertible _ (tautologicalLineObj X hX.1 F_et hF_et y).obj
  unfold tautologicalLineObj
  erw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact ((InvertibleSheaf.pullback _).obj (schemeTautologicalLine _)).property

theorem projectiveCompletion_isIso_iff_ne_zero_specField.{v}
    {L : Type v} [Field L]
    {M N : (Spec (CommRingCat.of L)).Modules}
    [SheafOfModules.isInvertible (Spec (CommRingCat.of L)) M]
    [SheafOfModules.isInvertible (Spec (CommRingCat.of L)) N]
    (b : M ⟶ N) : IsIso b ↔ b ≠ 0 := by
  let S := Spec (CommRingCat.of L)
  have htriv : ∀ (P : InvertibleSheaf S), Nonempty (P ≅ InvertibleSheaf.trivial S) := fun P =>
    (InvertibleSheaf.nonempty_iso_trivial_iff_free P).2 inferInstance
  obtain ⟨eM⟩ := htriv ⟨M, inferInstance⟩
  obtain ⟨eN⟩ := htriv ⟨N, inferInstance⟩
  let O := (InvertibleSheaf.trivial S).obj
  let eM' : M ≅ O := (SheafOfModules.isInvertible S).ι.mapIso eM
  let eN' : N ≅ O := (SheafOfModules.isInvertible S).ι.mapIso eN
  let φ : O ⟶ O := eM'.inv ≫ b ≫ eN'.hom
  let req : Γ(S, ⊤) ≃+* End O := Scheme.Modules.globalSectionsActionRingEquiv O
  let fL : Γ(S, ⊤) ≃+* L := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
  have hb_eq : b = eM'.hom ≫ φ ≫ eN'.inv := by simp [φ]
  have hne : b ≠ 0 ↔ φ ≠ 0 := by
    constructor
    · intro hb hφ; apply hb; simp [hb_eq, hφ]
    · intro hφ hb; apply hφ; simp [φ, hb]
  have hiso : IsIso b ↔ IsIso φ := by
    constructor
    · intro _; dsimp only [φ]; infer_instance
    · intro _; rw [hb_eq]; infer_instance
  rw [hiso, hne]
  let r : Γ(S, ⊤) := req.symm (End.of φ)
  have hφ_eq : φ = (req r).asHom := congrArg End.asHom (req.apply_symm_apply (End.of φ)).symm
  have hEnd_isUnit_iff : ∀ (ψ : O ⟶ O), IsUnit (End.of ψ) ↔ IsIso ψ := fun ψ =>
    ⟨fun ⟨u, hu⟩ => ⟨⟨u.inv.asHom,
        by have h := congrArg End.asHom u.inv_val; rw [End.mul_asHom, hu] at h; exact h,
        by have h := congrArg End.asHom u.val_inv; rw [End.mul_asHom, hu] at h; exact h⟩⟩,
     fun _ => ⟨⟨End.of ψ, End.of (inv ψ),
        by apply End.ext; rw [End.mul_asHom]; exact IsIso.inv_hom_id ψ,
        by apply End.ext; rw [End.mul_asHom]; exact IsIso.hom_inv_id ψ⟩, rfl⟩⟩
  have hr_ne : φ ≠ 0 ↔ r ≠ 0 := by
    constructor
    · intro hφ hr; apply hφ; rw [hφ_eq, hr, map_zero]; rfl
    · intro hr hφ; apply hr
      have : req r = 0 := by ext; rw [← hφ_eq, hφ]; rfl
      exact req.injective (this.trans (map_zero req).symm)
  rw [hr_ne]
  have hr_unit : r ≠ 0 ↔ IsUnit r := by
    constructor
    · intro hr
      have hfr : fL r ≠ 0 := (map_ne_zero_iff fL fL.injective).mpr hr
      have hu : IsUnit (fL r) := isUnit_iff_ne_zero.mpr hfr
      simpa using hu.map fL.symm.toRingHom
    · intro hu
      exact (map_ne_zero_iff fL fL.injective).mp (hu.map fL.toRingHom).ne_zero
  constructor
  · intro hφ_iso
    have hunit_end : IsUnit (End.of φ) := (hEnd_isUnit_iff φ).mpr hφ_iso
    have hunit_r : IsUnit r := by
      simpa [r] using hunit_end.map req.symm.toRingHom
    exact hr_unit.mpr hunit_r
  · intro hr
    have hunit_r : IsUnit r := hr_unit.mp hr
    have hunit_end : IsUnit (req r) := hunit_r.map req.toRingHom
    exact (hEnd_isUnit_iff φ).mp (by
      have : End.of φ = req r := End.ext hφ_eq
      rw [this]; exact hunit_end)

end HodgeAtoms.Stack