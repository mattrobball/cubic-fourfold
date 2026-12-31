module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.comparison_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_structure_sheaf.holomorphic_form_zero_unit_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.complex_point_tau_constant
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.closed_embedding_scalar
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_locally_ringed_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import Oka.Analytification.GAGA.CohomologyComparisonLinear
import Oka.Topology.Sheaves.Cohomology.ClosedEmbedding
import Oka.Topology.Sheaves.Cohomology.BaseChange
import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackUnit

public section

open AlgebraicGeometry CategoryTheory ComplexAnalytic Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The analytic-unit cohomology on `ComplexAnalytic.analytification` of `schemeLFTOfOverComplex`
transports additively to derived global sections of the holomorphic function sheaf on
`AlgebraicGeometry.complexAnalytification.obj X` (carrier `AlgebraicGeometry.ComplexPoint X`)
with its canonical compatible manifold structure from `AlgebraicGeometry.ComplexPoint.isManifold_omega`,
with the constant-scalar action carried to the endomorphism induced by the same constant on that sheaf. -/
@[blueprint "analytic_unit_holomorphic_cohomology_transport"]
theorem analyticUnit_holomorphicCohomologyTransport
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    let Z := ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex X hLFT)
    letI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
    let J := Opens.grothendieckTopology (AlgebraicGeometry.complexAnalytification.obj X)
    let Γ := Sheaf.Γ J AddCommGrpCat.{0}
    letI : Γ.Additive := (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
    let H := Γ.rightDerived q
    let Ω := holomorphicFormSheaf d 0 (ComplexPoint X)
    let F := (SheafOfModules.toSheaf _).obj Ω
    let RR := (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))
    let iTop : ∀ U : (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ, op (⊤ : Opens (TopCat.of (ComplexPoint X))) ⟶ U :=
      fun U => (homOfLE le_top : unop U ⟶ (⊤ : Opens (TopCat.of (ComplexPoint X)))).op
    let scalar (c : ℂ) : F ⟶ F :=
      scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op (⊤ : Opens (TopCat.of (ComplexPoint X)))) iTop
        (algebraMap ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)).obj.obj (op (⊤ : Opens (ComplexPoint X))))) Ω c
    ∃ e : LocallyRingedSpace.H (SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf) q ≃+
        H.obj F,
      ∀ (c : ℂ) (x : LocallyRingedSpace.H
        (SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf) q),
        e (c • x) = (H.map (scalar c)).hom (e x) := by
  extract_lets Z J Γ H Ω F RR iTop scalar
  letI : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
  letI : Γ.Additive := (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
  let T := schemeLFTOfOverComplex X hLFT
  let π : Z.toLocallyRingedSpace ⟶ X.left.toLocallyRingedSpace :=
    ComplexAnalytic.analytificationπLRS T
  let b := complexPointEvaluationHom X d
  let L := SheafOfModules.unit X.left.toLocallyRingedSpace.ringSheaf
  let P := (ComplexAnalytic.analytificationModules T).obj L
  obtain ⟨e, he⟩ := projectiveAnalytificationComplexPointsHomeomorph X hLFT
  have hComparison : ∃ i : Z.toLocallyRingedSpace ≅ complexPointLocallyRingedSpace X d,
      i.hom ≫ b = π ∧ i.hom.base = (TopCat.isoOfHomeo e).hom := by
    obtain ⟨q, hq, hqa⟩ := smoothComplexPointComparisonMorphism X d hLFT e he
    have (z : (complexPointLocallyRingedSpace X d).toSheafedSpace) :
        IsIso (q.stalkMap z) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨smoothComplexPointComparisonStalkInjective X d hLFT e q hq hqa z,
          smoothComplexPointComparisonStalkSurjective X d hLFT e q hq hqa z⟩
    have : LocallyRingedSpace.IsOpenImmersion q :=
      LocallyRingedSpace.IsOpenImmersion.of_stalk_iso q
        (hq.symm ▸ e.symm.isOpenEmbedding)
    have : Epi q.base := by
      rw [hq]
      infer_instance
    have : IsIso q := LocallyRingedSpace.IsOpenImmersion.to_iso q
    refine ⟨(asIso q).symm, ?_, ?_⟩
    · have hqa' : q ≫ π = b := hqa
      calc
        inv q ≫ b = inv q ≫ q ≫ π := congrArg (inv q ≫ ·) hqa'.symm
        _ = π := IsIso.inv_hom_id_assoc q π
    · have ht : LocallyRingedSpace.forgetToTop.mapIso (asIso q) =
          (TopCat.isoOfHomeo e).symm := Iso.ext hq
      exact congrArg Iso.inv ht
  obtain ⟨i, hi, hbasee⟩ := hComparison
  let u : Z.toLocallyRingedSpace.toTopCat ⟶ TopCat.of (ComplexPoint X) := i.hom.base
  have hf : Topology.IsClosedEmbedding (⇑(ConcreteCategory.hom u)) := by
    show Topology.IsClosedEmbedding (⇑(ConcreteCategory.hom i.hom.base))
    rw [hbasee]
    exact e.isClosedEmbedding
  have hPullbackMod : Nonempty
      ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P ≅
        b.pullbackModules.obj L) := by
    have idPull (Y : LocallyRingedSpace.{0}) :
        (𝟙 Y : Y ⟶ Y).pullbackModules ≅ 𝟭 _ := by
      exact SheafOfModules.pullbackId Y.ringSheaf
    let eqv := CategoryTheory.Equivalence.mk i.hom.pullbackModules i.inv.pullbackModules
      (LocallyRingedSpace.Hom.pullbackModulesComp i.inv i.hom ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.inv_hom_id ≪≫ idPull _).symm
      (LocallyRingedSpace.Hom.pullbackModulesComp i.hom i.inv ≪≫
        LocallyRingedSpace.Hom.pullbackModulesCongr i.hom_inv_id ≪≫ idPull _)
    have h := i.hom.pullbackModulesAdj.rightAdjointUniq eqv.toAdjunction
    have hcomp : i.inv ≫ π = b := by rw [← hi, Iso.inv_hom_id_assoc]
    have hm := (LocallyRingedSpace.Hom.pullbackModulesComp i.inv π ≪≫
      LocallyRingedSpace.Hom.pullbackModulesCongr hcomp).app L
    exact ⟨h.app (π.pullbackModules.obj L) ≪≫ hm⟩
  obtain ⟨modA⟩ := hPullbackMod
  let KCp := Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace
  let R0 : Sheaf KCp RingCat :=
    (sheafCompose KCp (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))
  let R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
  let τ : R0 ≅ (complexPointLocallyRingedSpace X d).ringSheaf :=
    (sheafCompose KCp (forget₂ CommRingCat RingCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint X))
  let pushTau := SheafOfModules.pushforward.{0} (F := 𝟭 _) (S := R0)
    (R := (complexPointLocallyRingedSpace X d).ringSheaf) τ.hom
  have hEvalMod : Nonempty
      (pushTau.obj (b.pullbackModules.obj L) ≅ analytificationOfModule X d L) := by
    let pushInv := SheafOfModules.pushforward.{0} (F := 𝟭 _)
      (S := (complexPointLocallyRingedSpace X d).ringSheaf) (R := R0) τ.inv
    have hAdj : pushTau ⊣ pushInv := by
      refine SheafOfModules.pushforwardPushforwardAdj (S := R0)
        (R := (complexPointLocallyRingedSpace X d).ringSheaf)
        Adjunction.id τ.hom τ.inv ?_ ?_
      · change 𝟙 _ = τ.inv.hom ≫ τ.hom.hom
        exact congrArg (fun f : (complexPointLocallyRingedSpace X d).ringSheaf ⟶ (complexPointLocallyRingedSpace X d).ringSheaf => f.hom) τ.inv_hom_id.symm
      · rw [Adjunction.id_unit, NatTrans.op_id]
        calc
          _ = τ.hom.hom ≫ τ.inv.hom ≫ 𝟙 R0.obj :=
            congrArg (fun t : R0.obj ⟶ R0.obj => τ.hom.hom ≫ τ.inv.hom ≫ t)
              (Functor.whiskerRight_id' (G := (𝟭 (Opens ↑(complexPointLocallyRingedSpace X d).toPresheafedSpace)).op) R0.obj)
          _ = 𝟙 R0.obj := by
            rw [Category.comp_id]
            exact congrArg (fun f : R0 ⟶ R0 => f.hom) τ.hom_inv_id
    let : pushInv.IsRightAdjoint := hAdj.isRightAdjoint
    let : (PresheafOfModules.pushforward.{0} b.toRingSheafHom.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    let : (SheafOfModules.pushforward.{0} b.toRingSheafHom).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    have hComp := (SheafOfModules.pullbackComp.{0} (G := 𝟭 _) (K' := KCp) (R' := R0)
      b.toRingSheafHom τ.inv).app L
    let M := b.pullbackModules.obj L
    have hChange := (Adjunction.leftAdjointUniq
      (SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
        (S := (complexPointLocallyRingedSpace X d).ringSheaf) (R := R0) τ.inv) hAdj).app M
    rw [(analytificationOfModule_eq_pullback_evaluation_inv X d L).2]
    exact ⟨hChange.symm ≪≫ hComp⟩
  obtain ⟨modB⟩ := hEvalMod
  let modTau : pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P) ≅
      analytificationOfModule X d L :=
    pushTau.mapIso modA ≪≫ modB
  let hj1 : ((TopCat.Sheaf.pushforward AddCommGrpCat u).obj
        ((SheafOfModules.toSheaf _).obj P)) ≅
      (SheafOfModules.toSheaf _).obj (analytificationOfModule X d L) :=
    (SheafOfModules.toSheaf _).mapIso modTau
  let aTop : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
  letI : (Opens.map aTop).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map aTop
    · exact coverPreserving_opens_map aTop
  let φY := pointwiseEvaluationRingSheafMorphism X d aTop rfl
  letI : (PresheafOfModules.pushforward (F := Opens.map aTop) φY.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward (F := Opens.map aTop) φY).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φY
  letI : (Opens.map aTop).Final := Stacks.TopologicalSpace.Opens.map_final aTop
  letI hUnitIso : IsIso (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map aTop) φY) := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    rw [← ((SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map aTop) φY).homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert (SheafOfModules.bijective_pushforwardSections (F := Opens.map aTop) φY M).comp (SheafOfModules.unitHomEquiv _).bijective
    ext f : 1
    simp only [Function.comp_apply]
    have hrw := SheafOfModules.pushforwardSections_unitHomEquiv (F := Opens.map aTop) φY f
    simp only [hrw, EmbeddingLike.apply_eq_iff_eq, Adjunction.homEquiv_naturality_right,
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
    exact congrArg (· ≫ (SheafOfModules.pushforward (F := Opens.map aTop) φY).map f)
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (F := Opens.map aTop) φY)
  let unitIso₁ : analytificationOfModule X d L ≅ SheafOfModules.unit RR :=
    @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map aTop) φY) hUnitIso
  let helperIso : SheafOfModules.unit RR ≅ Ω := holomorphicFormZeroUnitIso d (ComplexPoint X)
  let j : ((TopCat.Sheaf.pushforward AddCommGrpCat u).obj
        ((SheafOfModules.toSheaf _).obj P)) ≅ F :=
    hj1 ≪≫ (SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)
  let isoP : P ≅ SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf :=
    ComplexAnalytic.analytificationModulesUnitIso T
  let T0 : LocallyRingedSpace.H (SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf) q ≃+
      TopCat.Sheaf.H ((SheafOfModules.toSheaf _).obj P) q :=
    { toFun := LocallyRingedSpace.H.map isoP.inv q
      invFun := LocallyRingedSpace.H.map isoP.hom q
      left_inv := fun x => by
        rw [← LocallyRingedSpace.H.map_comp_apply isoP.inv isoP.hom x, Iso.inv_hom_id]
        exact LocallyRingedSpace.H.map_id_apply x
      right_inv := fun x => by
        rw [← LocallyRingedSpace.H.map_comp_apply isoP.hom isoP.inv x, Iso.hom_inv_id]
        exact LocallyRingedSpace.H.map_id_apply x
      map_add' := map_add _ }
  let T1 := TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf
    ((SheafOfModules.toSheaf _).obj P) q
  let T2 := TopCat.Sheaf.H.addEquivOfIso j q
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      AddCommGrpCat.{0}).Additive :=
    (constantSheafΓAdj _ AddCommGrpCat.{0}).right_adjoint_additive
  obtain ⟨eCoh, -, -, -⟩ := sheaf_cohomology_derived_sections (TopCat.of (ComplexPoint X))
  let eApp : (Sheaf.functorH J q).obj F ≅ ((Sheaf.Γ J AddCommGrpCat.{0}).rightDerived q).obj F :=
    (eCoh q).app F
  have hbijT3 : Function.Bijective eApp.hom.hom := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hx := Iso.hom_inv_id_apply eApp x
      have hy := Iso.hom_inv_id_apply eApp y
      have hxy' := congrArg eApp.inv.hom hxy
      exact hx.symm.trans (hxy'.trans hy)
    · intro z
      exact ⟨eApp.inv.hom z, Iso.inv_hom_id_apply eApp z⟩
  let T3 : (Sheaf.functorH J q).obj F ≃+
      ((Sheaf.Γ J AddCommGrpCat.{0}).rightDerived q).obj F :=
    AddEquiv.ofBijective eApp.hom.hom hbijT3
  let eTotal : LocallyRingedSpace.H (SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf) q ≃+
      ((Sheaf.Γ J AddCommGrpCat.{0}).rightDerived q).obj F :=
    T0.trans (T1.trans (T2.trans T3))
  have hΓcomp : ∀ {Y Z' W : LocallyRingedSpace.{0}} (f : Y ⟶ Z') (g : Z' ⟶ W)
      (t : W.presheaf.obj (op ⊤)),
      f.globalSectionsRingHom (g.globalSectionsRingHom t) =
        (f ≫ g).globalSectionsRingHom t := by
    intro Y Z' W f g t
    have hhom : (f ≫ g).globalSectionsRingHom =
        f.globalSectionsRingHom.comp g.globalSectionsRingHom := by
      simp only [LocallyRingedSpace.Hom.globalSectionsRingHom, op_comp, Functor.map_comp]
      rfl
    exact (DFunLike.congr_fun hhom t).symm
  have hτconst : ∀ c, τ.hom.hom.app (op ⊤) (algebraMap ℂ (R.obj.obj (op ⊤)) c) =
      i.inv.globalSectionsRingHom (Z.algebraMap c) := by
    intro c
    exact (complexPointTauConstant X d hLFT i hi c).2.2.2
  have hjcomm : ∀ c, (TopCat.Sheaf.pushforwardAb u).map
        ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ j.hom =
      j.hom ≫ scalar c := by
    intro c
    have hCompApp : ∀ {C : Type} [Category C] {J' : GrothendieckTopology C}
        {F G H : Sheaf J' AddCommGrpCat.{0}} (f : F ⟶ G) (g : G ⟶ H) (U : Cᵒᵖ)
        (x : F.obj.obj U), ((f ≫ g).hom.app U).hom x =
        (g.hom.app U).hom ((f.hom.app U).hom x) :=
      fun f g U x => rfl
    have hΓinv : i.hom.globalSectionsRingHom
        (i.inv.globalSectionsRingHom (Z.algebraMap c)) = Z.algebraMap c := by
      calc i.hom.globalSectionsRingHom (i.inv.globalSectionsRingHom (Z.algebraMap c)) =
            (i.hom ≫ i.inv).globalSectionsRingHom (Z.algebraMap c) :=
          hΓcomp i.hom i.inv _
        _ = Z.algebraMap c := by
          rw [Iso.hom_inv_id]
          simp only [LocallyRingedSpace.Hom.globalSectionsRingHom, Functor.map_id,
            RingCat.id_apply]
          rfl
    have hPi : (SheafOfModules.pushforward i.hom.toRingSheafHom).map
          (LocallyRingedSpace.modulesSMul P (Z.algebraMap c)) =
        LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
          (i.inv.globalSectionsRingHom (Z.algebraMap c)) := by
      have h := LocallyRingedSpace.pushforward_map_modulesSMul i.hom P
        (i.inv.globalSectionsRingHom (Z.algebraMap c))
      rwa [hΓinv] at h
    have hPushAb : (TopCat.Sheaf.pushforwardAb u).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) =
        (SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
            (i.inv.globalSectionsRingHom (Z.algebraMap c))) := by
      rw [← hPi]
      rfl
    have hPush : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤)))
          (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c =
        (SheafOfModules.toSheaf _).map
          (LocallyRingedSpace.modulesSMul ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)
            (τ.hom.hom.app (op ⊤) (algebraMap ℂ (R.obj.obj (op ⊤)) c))) := by
      ext U m
      let m' : ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P).val.obj U := m
      erw [scalarSheafEndomorphism_hom_app_apply]
      exact congrArg (fun a : (complexPointLocallyRingedSpace X d).ringSheaf.obj.obj U => a • m') (ConcreteCategory.congr_hom (τ.hom.hom.naturality _) _)
    have hTauMod : (SheafOfModules.toSheaf R0).map modTau.hom ≫
          scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
            (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
            (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
            (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
            (algebraMap ℂ (R.obj.obj (op ⊤)))
            (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c ≫
          (SheafOfModules.toSheaf R0).map modTau.hom := by
      ext U m
      let m' : (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)).val.obj U := m
      erw [hCompApp, hCompApp, scalarSheafEndomorphism_hom_app_apply,
        scalarSheafEndomorphism_hom_app_apply]
      exact (map_smul (modTau.hom.val.app U).hom _ m').symm
    have hSc : (TopCat.Sheaf.pushforwardAb u).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤)))
          (pushTau.obj ((SheafOfModules.pushforward i.hom.toRingSheafHom).obj P)) c := by
      rw [hPushAb, hPush, hτconst c]
    have hj1comm : (TopCat.Sheaf.pushforwardAb u).map
          ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫
        hj1.hom =
      hj1.hom ≫ scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c := by
      show (TopCat.Sheaf.pushforwardAb u).map
            ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫
          (SheafOfModules.toSheaf R0).map modTau.hom =
        (SheafOfModules.toSheaf R0).map modTau.hom ≫
          scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
            (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
            (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c
      exact (congrArg (· ≫ (SheafOfModules.toSheaf R0).map modTau.hom) hSc).trans
        hTauMod.symm
    have hscalarΩ : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) Ω c = scalar c := rfl
    have hstep2 : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
          ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom =
        ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom ≫ scalar c := by
      let ψ := (unitIso₁ ≪≫ helperIso).hom
      rw [← hscalarΩ]
      ext U m
      let m' : (analytificationOfModule X d L).val.obj U := m
      erw [hCompApp, hCompApp, scalarSheafEndomorphism_hom_app_apply,
        scalarSheafEndomorphism_hom_app_apply]
      exact map_smul (ψ.val.app U).hom _ m'
    have hScR : scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c =
        scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op ⊤)
          (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
          (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c := rfl
    calc (TopCat.Sheaf.pushforwardAb u).map
            ((SheafOfModules.toSheaf _).map
              (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ j.hom =
          ((TopCat.Sheaf.pushforwardAb u).map
              ((SheafOfModules.toSheaf _).map
                (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ hj1.hom) ≫
            ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom := by
          show (TopCat.Sheaf.pushforwardAb u).map
                ((SheafOfModules.toSheaf _).map
                  (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫
                (hj1.hom ≫ ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom) =
              ((TopCat.Sheaf.pushforwardAb u).map
                ((SheafOfModules.toSheaf _).map
                  (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) ≫ hj1.hom) ≫
              ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom
          exact (Category.assoc _ _ _).symm
      _ = (hj1.hom ≫ scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c) ≫
            ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom :=
          congrArg (· ≫ ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom)
            hj1comm
      _ = hj1.hom ≫ (scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) R0 (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
            ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom) :=
          Category.assoc _ _ _
      _ = hj1.hom ≫ (scalarSheafEndomorphism (TopCat.of (ComplexPoint X)) RR (op ⊤)
              (fun U => (homOfLE (fun _ _ => trivial) : unop U ⟶ ⊤).op)
              (algebraMap ℂ (R.obj.obj (op ⊤))) (analytificationOfModule X d L) c ≫
            ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom) :=
          congrArg (hj1.hom ≫ ·)
            (congrArg (· ≫ ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom) hScR)
      _ = hj1.hom ≫ (((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom ≫
            scalar c) :=
          congrArg (hj1.hom ≫ ·) hstep2
      _ = j.hom ≫ scalar c := by
          show hj1.hom ≫ (((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom ≫
                scalar c) =
              (hj1.hom ≫ ((SheafOfModules.toSheaf _).mapIso (unitIso₁ ≪≫ helperIso)).hom) ≫
                scalar c
          exact (Category.assoc _ _ _).symm
  refine ⟨eTotal, fun c x => ?_⟩
  have hT0smul : T0 (c • x) = TopCat.Sheaf.H.map
      ((SheafOfModules.toSheaf _).map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c))) q (T0 x) := by
    show LocallyRingedSpace.H.map isoP.inv q (c • x) =
      LocallyRingedSpace.H.map (LocallyRingedSpace.modulesSMul P (Z.algebraMap c)) q
        (LocallyRingedSpace.H.map isoP.inv q x)
    rw [ComplexAnalytic.AnalyticSpace.smul_H_def, LocallyRingedSpace.H.smul_def,
      ← LocallyRingedSpace.H.map_comp_apply,
      ← LocallyRingedSpace.modulesSMul_naturality isoP.inv (Z.algebraMap c),
      LocallyRingedSpace.H.map_comp_apply]
  have hmid := closedEmbeddingAddEquiv_intertwine hf j (hjcomm c) q (T0 x)
  show T3 (((TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf
        ((SheafOfModules.toSheaf _).obj P) q).trans
      (TopCat.Sheaf.H.addEquivOfIso j q)) (T0 (c • x))) =
    (H.map (scalar c)).hom (T3 (((TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf
        ((SheafOfModules.toSheaf _).obj P) q).trans
      (TopCat.Sheaf.H.addEquivOfIso j q)) (T0 x)))
  rw [hT0smul, hmid]
  exact NatTrans.naturality_apply (eCoh q).hom (scalar c) _

end HodgeAtoms

end
