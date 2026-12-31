module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_etale_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open MonoidalCategory

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "CechRing" hS:arg p:arg hp:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{1, 0, 0, 1} (C := AlgebraicGeometry.Scheme.{0}) p (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels hS p hp a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS p hp a n).1.2))

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)

set_option maxHeartbeats 1500000 in
/-- A closed embedding in a smooth ambient scheme over a smooth Artin stack has
the tangent translation action on its graded normal cone over any base scheme.
The action, scalar grading and compatibility are formulated on the actual
schemes and sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.tangent_action_on_normal_cone"]
theorem tangentActionOnNormalCone
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (_ : IsSmoothOver S)
    (_ : ∃ A : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))))
    (P U : Over B) [LocallyOfFiniteType P.hom] [LocallyOfFiniteType U.hom]
    (p : StackInGroupoids.Hom (schemeStack P.left) S.X)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (_ : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom))
    (q : StackInGroupoids.Hom (schemeStack U.left) S.X)
    (i : U.left ⟶ P.left) [IsClosedImmersion i] (_ : i ≫ P.hom = U.hom)
    (_ : Pseudofunctor.StrongTrans.Modification ((schemeStackMap i).vcomp p) q)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let hP : IsDeligneMumford (schemeStack P.left) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
    let hp : IsRepresentableWith (fun _ _ _ => True) p := by
      refine ⟨smooth.1, smooth.2.1, ?_⟩
      intro T t
      obtain ⟨R, _⟩ := smooth.2.2 T t
      exact ⟨R, trivial⟩
    let RP := ringCatSheaf (SmallRing P.left)
    letI := derivedSheafLocallySmall.{1} RP
    letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{1} RP) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let omegaData := @smoothSchemeCotangentDegreeZero S.X hS P.left p hP smooth hp a locP
    let Ω := omegaData.choose
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    let V := (Scheme.Modules.pullback i).obj Ω
    let model := omegaData.choose_spec.2.some
    let data := @conormalDifferentialOnSmoothCharts S.X hS P.left U.left p hP smooth hp a
      locP i _ Ω model
    let d := data.choose
    ∃ hV : Scheme.Modules.isFiniteLocallyFree U.left V,
    let W : FiniteLocallyFreeSheaf U.left := ⟨V, hV⟩
    ∃ act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶ (Over.mk i.normalConeToBase),
    ∃ degreeOne,
      let compare := fun {Q Z : Scheme.{0}} {r : Q ⟶ P.left} {g : Z ⟶ U.left}
          {j : Z ⟶ Q} [IsClosedImmersion j] [Flat r] (sq : IsPullback j g r i)
          {D : Q.Modules} (e : (Scheme.Modules.pullback r).obj Ω ≅ D)
          (d' : j.conormal.obj ⟶ (Scheme.Modules.pullback j).obj D) =>
        let V' := (Scheme.Modules.pullback j).obj D
        let β : (Scheme.Modules.pullback g).obj V ≅ V' :=
          (Scheme.Modules.pullbackComp g i).app Ω ≪≫
            (Scheme.Modules.pullbackCongr sq.w.symm).app Ω ≪≫
            ((Scheme.Modules.pullbackComp j r).app Ω).symm ≪≫
            (Scheme.Modules.pullback j).mapIso e
        let qC := (normalConeFlatCartesianComparison sq).2.choose
        IsIso (conormalCartesianMap sq) ∧
        (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d' ∧
        ∃ hV' : Scheme.Modules.isFiniteLocallyFree Z V',
          let W' : FiniteLocallyFreeSheaf Z := ⟨V', hV'⟩
          ∃ act' : Total (FiniteLocallyFreeSheaf.dual W') ⨯ (Over.mk j.normalConeToBase) ⟶ (Over.mk j.normalConeToBase),
          ∃ degreeOne',
            IsNormalConeTangentAction j
              (HodgeAtoms.normalConeAmbientGluingIso j) degreeOne' W' d' act' ∧
            ∀ (T : Over Z) (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
              (c' : T ⟶ (Over.mk j.normalConeToBase)),
              let T₀ := (Over.map g).obj T
              let v₀ := (totalSpaceDualHomEquiv W T₀).symm
                ((Scheme.Modules.pullbackComp T.hom g).inv.app V ≫
                  (Scheme.Modules.pullback T.hom).map β.hom ≫
                  totalSpaceDualHomEquiv W' T v')
              let c₀ := (Over.map g).map c' ≫ qC
              (Over.map g).map (prod.lift v' c' ≫ act') ≫ qC = prod.lift v₀ c₀ ≫ act
      IsNormalConeTangentAction i
        (HodgeAtoms.normalConeAmbientGluingIso i) degreeOne W d act ∧
      (∀ (P' U' : Scheme.{0}) (r : P' ⟶ P.left) (g : U' ⟶ U.left) (i' : U' ⟶ P'),
        ∀ [Etale r] [IsClosedImmersion i'] (sq : IsPullback i' g r i),
          let p' : (schemeStack P').toSchPseudofunctor ⟶ S.X.toSchPseudofunctor :=
            schemeStackMap r ≫ p
          let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
          let hp' := hS.diagonal P' p'
          ∃ smooth' : IsRepresentableWith (HoldsViaSome @Smooth) p',
            let RP' := ringCatSheaf (SmallRing P')
            letI := derivedSheafLocallySmall.{1} RP'
            letI locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') :=
              MorphismProperty.hasLocalizationOfLocallySmall
                (HomologicalComplex.quasiIso (SheafOfModules.{1} RP') (ComplexShape.up ℤ))
                (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP')))
            let omegaData' := @smoothSchemeCotangentDegreeZero S.X hS P' p' hP' smooth' hp' a locP'
            let Ω' := omegaData'.choose
            let model' := omegaData'.choose_spec.2.some
            let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a
            let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S.X
              p' hP' hS A' locP'
            let d' := (@conormalDifferentialOnSmoothCharts S.X hS P' U' p' hP' smooth' hp' a
              locP' i' _ Ω' model').choose
            let comm := (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
              (a := (schemeStack P').toSchPseudofunctor) (b := S.X.toSchPseudofunctor) p').symm
            let derivedPullback := @dmStackDerivedPullback (schemeStack P.left) (schemeStack P')
              (schemeStackMap r) hP hP' locP locP'
            let μ : derivedPullback.obj L ⟶ L' := (@RelativeDmCotangentDescent (schemeStack P.left) S.X (schemeStack P') S.X
              hP hP' hS hS p p' (schemeStackMap r) (𝟙 S.X.toSchPseudofunctor)
              comm A A' locP locP').val
            let m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω' := ((@flatSchemeDegreeZeroComparison P.left P' r inferInstance locP locP' L L' Ω Ω' model model').choose_spec.choose_spec μ).exists.choose
            ∃ e : (Scheme.Modules.pullback r).obj Ω ≅ Ω',
              e.hom = m ∧ compare (r := r) (g := g) (j := i') (D := Ω') sq e d') ∧
      ∀ (S' : StackInGroupoids.{0}) (h : StackInGroupoids.Hom S' S.X)
        (A : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack A) S')
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) t),
        let v : StackInGroupoids.Hom (schemeStack A) S.X := t.vcomp h
        ∀ (hv : IsRepresentableWith (HoldsViaSome @Smooth) v),
        ∀ (R : CommRingCat.{0}) (eV : A ≅ Spec R)
          (Q : Scheme.{0}) [IsAffine Q]
          (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
          (hc : IsRepresentableWith (HoldsViaSome @Etale) chart)
          (r : Q ⟶ P.left) (s : Q ⟶ A)
          (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
          (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
          let chartData := data.choose_spec R A eV v hv Q chart hc r s er es
          letI : Flat r := chartData.choose_spec.choose
          let j := pullback.fst r i
          let g := pullback.snd r i
          let sq := IsPullback.of_hasPullback r i
          letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
          let D := Q.relativeDifferentials R
          let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
          let e : (Scheme.Modules.pullback r).obj Ω ≅ D := chartData.choose
          compare (r := r) (g := g) (j := j) (D := D) sq e d' := by
  intro hP hp RP omegaData locP Arel Lcot V model data d
  have hV : Scheme.Modules.isFiniteLocallyFree U.left V := by
    have h := ((FiniteLocallyFreeSheaf.pullback i).obj ⟨locP, omegaData.choose_spec.1⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have hchart : ∀ (R : CommRingCat.{0}) (A : Scheme.{0}) (eV : A ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack A) S.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (Q : Scheme.{0}) [IsAffine Q]
      (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (r : Q ⟶ P.left) (s : Q ⟶ A)
      (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
      (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
      let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      let D := Q.relativeDifferentials R
      let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
      ∃ (hr : Flat r) (e : (Scheme.Modules.pullback r).obj locP ≅ D),
        (Scheme.Modules.pullback g).map d ≫
          (Scheme.Modules.pullbackComp g i).hom.app locP ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app locP ≫
          (Scheme.Modules.pullbackComp j r).inv.app locP ≫
          (Scheme.Modules.pullback j).map e.hom =
        conormalCartesianMap sq ≫ d' := by
    intro R A eV v hv Q hAffine chart hc r s er es
    obtain ⟨e', hr', _, _, hcompat⟩ :=
      data.choose_spec R A eV v hv Q chart hc r s er es
    exact ⟨hr', e', hcompat⟩
  letI := derivedSheafLocallySmall.{1} RP
  letI locP_inst : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} RP) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
  obtain ⟨degreeOne, act, hcan, hinjective, htranslation, hlaws⟩ :=
    normalConeTangentActionExists (S := S.X) hS (p := p) hP smooth hp a
      (i := i) (Ω := locP) hV d hchart
  let W : FiniteLocallyFreeSheaf U.left := ⟨V, hV⟩
  refine ⟨hV, act, degreeOne, hlaws, ?_, ?_⟩
  · intro P' U' r g i' _et _cl sq p' hP' hp'
    have hrep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap r) :=
      schemeStackMap_representableEtale r
    have hsmooth' : IsRepresentableWith (HoldsViaSome @Smooth) p' :=
      compositionRepresentableEtaleSmooth (schemeStackMap r) p hrep smooth
    refine ⟨hsmooth', ?_⟩
    intro RP' omegaData' Ω' model' A' L' d' comm derivedPullback μ m
    letI := derivedSheafLocallySmall.{1} RP'
    letI locP'_inst : HasDerivedCategory.{1} (SheafOfModules.{1} RP') :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{1} RP') (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _
          (HasDerivedCategory.standard (SheafOfModules.{1} RP')))
    have key : IsIso m ∧
        (Scheme.Modules.pullback g).map d ≫
          (Scheme.Modules.pullbackComp g i).hom.app locP ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app locP ≫
          (Scheme.Modules.pullbackComp i' r).inv.app locP ≫
          (Scheme.Modules.pullback i').map m =
        conormalCartesianMap sq ≫ d' := by
      refine @normalConeTangentEtaleComparison S.X hS P.left U.left P' U' p r ?et hP hP' ?sm ?hp p'
        ?hpp ?sm' ?hp' a ?loc ?loc' i ?ci i' ?ci' g sq locP Ω' ?eM ?eM' ?eL ?eL' ?hL ?hL' ?mL ?mL'
        ?hmodel ?hmodel' d ?hd d' ?hd' ?eμ comm ?hec ?heμ m ?heq
      case heq => exact rfl
      case heμ => exact HEq.rfl
      case hec => exact HEq.rfl
      case hpp => exact rfl
      case hmodel => exact HEq.rfl
      case hmodel' => exact HEq.rfl
      case hL => exact rfl
      case hL' => exact rfl
      case hd => exact rfl
      case hd' => exact rfl
      all_goals first
        | infer_instance | exact smooth | exact hp | exact hsmooth' | exact hp'
    have hm : IsIso m := key.1
    refine ⟨asIso m, rfl, ?_⟩
    exact normalConeTangentActionCompare (sq := sq) (Ω := locP) (D := Ω') (asIso m) (d := d) d' hV
      omegaData'.choose_spec.1 key.2 hlaws hcan hinjective htranslation
  · intro S' h A t ht v hv R eV Q _hQ chart hc r s er es chartData j g sq D d' e
    haveI : Flat r := chartData.choose_spec.choose
    have hsnd : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) :=
      twoFibreProductSnd_isRepresentableWith p v smooth
    have hchart_smooth : IsRepresentableWith (HoldsViaSome @Smooth)
        (chart ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) :=
      compositionRepresentableEtaleSmooth chart _ hc hsnd
    have hs : Smooth s := schemeMap_smooth_of_isRepresentableSmooth s
      (isRepresentableWith_of_iso es hchart_smooth)
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    haveI : Smooth (Q ↘ Spec R) := by
      change Smooth (s ≫ eV.hom)
      letI : Smooth s := hs
      infer_instance
    have hD : Scheme.Modules.isFiniteLocallyFree Q D := by
      simpa only [D] using (isFiniteLocallyFree_relativeDifferentials R Q)
    have hsq := chartData.choose_spec.choose_spec
    exact normalConeTangentActionCompare (sq := sq) (Ω := locP) (D := D) e (d := d) d' hV hD
      hsq.2.2 hlaws hcan hinjective htranslation

end HodgeAtoms.Stack
