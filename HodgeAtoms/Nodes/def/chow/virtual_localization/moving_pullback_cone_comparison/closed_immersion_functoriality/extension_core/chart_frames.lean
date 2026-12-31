module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_pair
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_evaluation
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_frame_lifts
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.left_evaluation
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_geometry
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pull_embedding_outer
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.simultaneous_bases.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.paired_extension_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_quotient_epi
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_frame
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_epi_bases
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_source_epi
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.global_frame_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_span
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pack_frames
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open scoped AlgebraicGeometry


open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor.CoGrothendieck
-- Sections on the two chart points need the unfolded module and zero morphism instances.
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous conormal frames on a Cartesian closed chart, before shrinking. -/
theorem coneSpecialization_chartFrames
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (hκ : κ.hom.f (-1) = (HomologicalComplex.doubleXIso₀ (E.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
      (hκ' : κ''.hom.f (-1) = (HomologicalComplex.doubleXIso₀ (E''.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    letI : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
    ∀ (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
      (_ : IsIso (f.f 0)) (_ : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
      (_ : ((Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
          DerivedCategory.Q.map f) ≫ E''.morphism ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
          (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
            (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _),
  let _Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  ∃ (ν : StackConormalSurjection w.left N) (j : U.carrier ⟶ hE''.M₁.carrier)
    (p' : hE''.M₁.carrier ⟶ Q.carrier) (h : j ≫ p' = 0),
    Nonempty (IsLimit (KernelFork.ofι j h)) ∧
    (∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p'.val.app (op x))) ∧
    ∀ η₀ : StackPoints W.X,
    ConeSpecializationFramePair hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀ := by
  intro f g zero iso ses compat Pres Q U
  refine coneSpecialization_globalFrameData hW hM hB w p q closed e E hE E'' hE'' N hN P
    «ε» f g zero iso ses compat (fun Bc mc cartc hBc hmc hec X₀ Y₀ d₀ ηW yc πc model bc ec ibc
      hec₀ hbc₀ ν l aQ sur hel aCmp adj => ?_)
  let θW := yc ≪≫ dmCotangentIdentitySquareIso hW.1 hB.1 q.left Bc E''.presentation
  refine (coneSpecialization_pairedExtensionValues hW hM hB w p q e E hE E'' hE'' κ κ'' N P «ε»
      (f.f (-1)) g zero ses).elim fun j zz =>
    zz.elim fun p' zz => zz.elim fun h zz => zz.elim fun hkl zz =>
    zz.elim fun hs paired => ?_
  refine ⟨ν,j,p',h,hkl,hs,?_⟩
  intro η₀
  refine (coneSpecialization_strictEpiBases
      hM hB p E hE κ (F := W.X) (q := q.left) (f := w.left) closed e U η₀).elim fun A zz =>
    zz.elim fun x zz => zz.elim fun n₁ zz => zz.elim fun l₁ zz =>
    zz.elim fun b₀ zz => zz.elim fun getC zz => zz.elim fun hxA zz =>
    zz.elim fun haU zz => zz.elim fun haP zz => zz.elim fun hin zz =>
    zz.elim fun hpos zz => zz.elim fun hsm zz => zz.elim fun atlas zz =>
    zz.elim fun Ω zz => zz.elim fun diff zz => zz.elim fun k₀ zz =>
    zz.elim fun a₀ zz => zz.elim fun w₀ zz => zz.elim fun hdiff zz =>
    zz.elim fun hk₀ zz => zz.elim fun ha₀ zz => zz.elim fun hw₀ rep => ?_
  refine hsm.elim fun s zz => zz.elim fun hbs hdim => ?_
  refine (coneSpecialization_pullEmbeddingOuter (X := M.X) (F := W.X) (S := B.X) (p := p.left) (q := q.left) (w := w.left) closed e A).elim fun Z zz =>
    zz.elim fun τZ zz => zz.elim fun hτZ zz => zz.elim fun iZ zz =>
    zz.elim fun hiZ zz => zz.elim fun hcZ zz => zz.elim fun ov zz =>
    zz.elim fun sqZ zz => zz.elim fun hZ zz => zz.elim fun hrZ zz =>
    zz.elim fun cartZ zz => zz.elim fun termZ zz => zz.elim fun cartCell outer => ?_
  let A' : RelativeConeEmbeddingChart q.left :=
    ⟨Z,τZ,hτZ,A.P,A.toTarget,A.smooth,iZ ≫ A.i,hcZ,ov⟩
  have hbase : sqZ.pointMap.base = iZ := sqZ.pointMap_base.trans hZ
  have hclos : AlgebraicGeometry.IsClosedImmersion sqZ.pointMap.base := by rw [hbase]; exact hiZ
  have : IsAffine A.U := haU
  have hza : IsAffine Z := isAffine_of_isAffineHom iZ
  have ha' : IsAffine A'.point.base := hza
  have : IsAffine A.P := haP
  have haX : IsAffine A.point.base := haU
  let c₀ := (getC sqZ.pointMap).some
  have haZ : IsAffine A'.U := hza
  refine (paired (A := A) (A' := A') sqZ b₀ c₀).elim fun b₁ zz =>
    zz.elim fun a₁ zz => zz.elim fun y zz => zz.elim fun ub zz =>
    zz.elim fun y' zz => zz.elim fun ub' zz => zz.elim fun θ zz => zz.elim fun sN zz =>
    zz.elim fun hb₁ zz => zz.elim fun hn₁ zz => zz.elim fun hub zz => zz.elim fun hpair zz =>
    zz.elim fun hub' zz => zz.elim fun hpair' zz => zz.elim fun hleft zz =>
    zz.elim fun hsN zz => zz.elim fun hθ heval => ?_
  refine (rep).elim fun M₁ zz =>
    zz.elim fun model₁ zz => zz.elim fun I₁ zz => zz.elim fun cl₁ zz =>
    zz.elim fun γ₁ zz => zz.elim fun pt₁ zz => zz.elim fun hγ₁ zz =>
    zz.elim fun he₁ zz => zz.elim fun hr₁₀ zz => zz.elim fun hpt₁ ev₁ => ?_
  refine (coneSpecialization_strictFrame hM hB p E hE κ A Ω diff k₀ a₀ w₀
    hk₀ ha₀ hw₀ ⟨M₁,model₁,I₁,cl₁,γ₁,pt₁,he₁,hr₁₀,hpt₁,ev₁⟩ y b₀ ub hub hpair).elim fun frame tan => ?_
  have span₀ := coneSpecialization_frameSpan hM hB p E hE κ A M₁ model₁ I₁ cl₁ γ₁ he₁ hr₁₀ hγ₁
    y b₀ ub hub hpair w₀ pt₁ hpt₁ ev₁
  have : AlgebraicGeometry.IsIntegral A.P := hin
  have : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s := hdim

  have haP' : IsAffine A'.P := haP
  let CW := dmConormalModule w.left hM.1 hW.1
  let hU₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A'.U)
  let η₂ := inducedEtaleRingedToposMorphism A'.toSource hW.1 hU₂
  let F₂ := Sheaf.modulePullback.{1} _ _ η₂
  let G₂ := dmStackDerivedPullback A'.toSource hW.1 hU₂
  have : F₂.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η₂).choose
  let R₂ := F₂.mapHomologicalComplex (ComplexShape.up ℤ)
  let S₂ := CochainComplex.singleFunctor (DifferentialStackModules (schemeStack A'.U)) (-1)
  have limData := etaleModulePullback_exact_and_kInjective A'.toSource hW.1 hU₂ A'.etale
  refine limData.elim fun hlim zz => zz.elim fun hcol _ => ?_
  have : PreservesFiniteLimits F₂ := hlim
  have : PreservesFiniteColimits F₂ := hcol
  have hc := exactPullbackCochainComparison_isIso _ _ η₂
  let ι : DerivedCategory.Q ⋙ G₂ ≅ R₂ ⋙ DerivedCategory.Q :=
    asIso (Sheaf.ringedToposPullbackCochainComparison _ _ η₂)
  have triData := dmStackDerivedPullback_isTriangulated_isLE A'.toSource hW.1 hU₂
  refine triData.elim fun zz hle => zz.elim fun cs ht => ?_
  let : G₂.CommShift ℤ := cs
  have : G₂.IsTriangulated := ht
  have hmodel := exists_embeddingConormalEnd A'
  refine (hmodel).elim fun M₂ t => t.elim fun model₂ t => t.elim fun I₂ t => t.elim fun cl₂ he₂ => ?_
  let FW := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
  have : FW.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
  let K₀ := (FW.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  let hU₁ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.U)
  let hP₁ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.P)
  let δ₁ := (RelativeDmCotangentDescent hM.1 hU₁ hB.1 hP₁.isAlgebraicStack p.left (schemeStackMap A.i)
    A.toSource A.toTarget A.overTarget.symm E.presentation I₁).val ≫ conormalTruncationMap cl₁
  have := E.boundedBelow
  have := E.boundedAbove
  let cmpW := (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
    (structureSheafCommRing W.X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution
  have hcmp : IsIso cmpW := boundedFiniteLocallyFreeCochainComparisonIso _ _
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1) E.resolution (-1) 0
    (fun n h => h.elim (fun hn => E.resolution.isZero_of_isStrictlyGE (-1) n hn)
      (fun hn => E.resolution.isZero_of_isStrictlyLE 0 n hn)) E.finiteLocallyFreeAt
  have source := coneSpecialization_chartSourceEpi (X := M.X) (W := W.X)
    (Y := schemeStack A.U) (Z := schemeStack A'.U)
    A.toSource (schemeStackMap sqZ.h) w.left A'.toSource hM.1 hU₁ hW.1 hU₂ sqZ.c₁
    (-1) E.resolution (_hiso := hcmp) (P := E.presentation.cotangentObject hM.1 hB.1)
    E.morphism (M := M₁) δ₁ (K₀ := HomologicalComplex.double (c := ComplexShape.up ℤ)
      (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) κ γ₁
    (HomologicalComplex.doubleXIso₀ (E.resolution.d (-1) 0)
      (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom
    hκ hγ₁ hr₁₀ ι rfl (X₀ := X₀) ηW aQ aCmp
  refine source.elim fun u zz =>
    zz.elim fun huEpi zz => zz.elim fun hu₀ huf => ?_
  have geometry := coneSpecialization_chartGeometry (X := M.X) (F := W.X) (S := B.X) (p := p.left) (q := q.left)
    (w := w.left) hM.1 hW.1 closed e hB.1 E.presentation E''.presentation Bc mc cartc hBc hmc hec d₀ ηW yc πc
    model bc ec ibc hec₀ hbc₀ A τZ hτZ iZ hiZ hcZ ov sqZ hZ hrZ cartCell outer M₁ model₁ I₁ cl₁ M₂ model₂ I₂ cl₂
    he₁ he₂ ι rfl
  refine geometry.elim fun i zz => zz.elim fun q₁ zz => zz.elim fun wq zz =>
    zz.elim fun ex zz => zz.elim fun hwi zz => zz.elim fun matchLocal geom => ?_
  have w' : S₂.map i ≫ S₂.map q₁ = 0 := by rw [← S₂.map_comp,wq,S₂.map_zero]
  refine (geom w').elim fun c₂ zz => zz.elim fun hD hp => ?_
  have epig : Epi g := ses.epi_g
  have full := coneSpecialization_adjustFrame hW hB q E'' hE'' κ'' A' s hdim hpos hκ'
    M₂ model₂ I₂ cl₂ he₂ ι rfl (K₁ := K₀) f (P₁ := P) (C := CW) g l epig hel i q₁ wq ex u huEpi
    (Y := Y₀) θW d₀ aQ (πc ≫ bc) (fun T n => hle n T) adj hD w' hp hu₀
    y' a₁ ub' hub' hpair'
  refine full.elim fun γ₂ zz =>
    zz.elim fun hγ₂ zz => zz.elim fun hf₂ zz => zz.elim fun hq₂ zz =>
    zz.elim fun w₂ zz => zz.elim fun span₂ zz => zz.elim fun frame₂ zz => zz.elim fun tan₂ zz =>
    zz.elim fun pt₂ zz => zz.elim fun hpt₂ ev₂ => ?_
  have hf₂' := hf₂.trans (congrArg (fun a => a ≫ i) huf.symm)
  have hlft := coneSpecialization_leftEvaluation (X := M.X) (X' := W.X) (S := B.X) (S' := B.X)
    (p := p.left) (p' := q.left) (g := w.left) (i := 𝟙 B.X.toSchPseudofunctor) (e := e)
    hM.1 hW.1 (W := A) (W' := A') sqZ (E.resolution.X (-1)) (E''.resolution.X (-1)) (f.f (-1))
    M₁ model₁ γ₁ w₀ pt₁ hpt₁ ev₁ M₂ model₂ γ₂ w₂ pt₂ hpt₂ ev₂ i hwi hf₂' y y' hleft
  have canonical := coneSpecialization_liftEvaluation (X := W.X) (S := B.X) (p := q.left) hW.1 A' (E''.resolution.X (-1))
    M₂ model₂ γ₂ w₂ pt₂ hpt₂ ev₂
  have matchSection := matchLocal (E''.resolution.X (-1)) (g ≫ l) γ₂ hq₂
  have lifts := coneSpecialization_chartFrameLifts (X := M.X) (F := W.X) (S := B.X) (p := p.left) (q := q.left) (i := w.left) (hF := hW.1) (hX := hM.1) (W := A) (e := e) (N := N) (P := P) (Z := Z) (n := n₁) (m := l₁)
    ν «ε» l sur τZ hτZ iZ hcZ ov sqZ hZ hrZ cartCell hclos termZ
    (fun k => w₀ (y k)) (fun k => w₂ (y' k))
    (fun k => g.val.app (op (normalSheafChartEtaleObject A').object) (y' (.inr k))) θ sN hlft hsN hθ
  have solved := lifts (fun k d hd a σ ha z hz hl =>
      matchSection (y' (.inr k)) d a σ ha z hz hl (canonical _ d hd))
  refine solved.elim fun v zz =>
    zz.elim fun t₂ zz => zz.elim fun v₂ zz => zz.elim fun hv zz =>
    zz.elim fun ht zz => zz.elim fun hfirst zz => zz.elim fun hsecond hν => ?_
  have pack := coneSpecialization_packFrames hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀
    A haU haP hin s hbs hdim x hxA Z hza τZ hτZ iZ hiZ hcZ ov
    sqZ.pointMap hbase hclos termZ cartZ (isRepresentableWith_smooth_of_etale A.etale)
    n₁ l₁ b₀ b₁ c₀ a₁ v t₂ v₂ θ (fun k => w₀ (y k)) (fun k => w₂ (y' k)) hv ht
  have ready := pack hpos span₀ span₂ hfirst hsecond hν hb₁ @hn₁ heval
    frame ⟨atlas,Ω,diff,hdiff,tan⟩ frame₂ tan₂ y ub hub hpair
  exact ready ⟨M₁,model₁,I₁,cl₁,γ₁,pt₁,hγ₁,he₁,hr₁₀,hpt₁,fun k => ev₁ (y k)⟩
end HodgeAtoms
