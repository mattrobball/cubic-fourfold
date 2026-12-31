module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.smooth_of_lifts
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.atlas_point_extension
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.degree_evaluation_over_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack
open Opposite

attribute [local instance] CategoryTheory.uliftCategory

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false

/-- The evaluation at a marking, pulled back to an étale atlas of the stable-map stack,
factors through a smooth morphism from the atlas scheme to the target, assuming stable maps
lift along small extensions with prescribed evaluation at that marking. -/
theorem qrrEvaluationAtlasOfLifts (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    (n : ℕ) (i : Fin n) (d : H₂(A)) (sm : IsSmoothOver M(A,n,d))
    [(degreeStableMapProperty A n d).IsClosedUnderMapObj]
    (hlift : ∀ ⦃B' B : CommRingCat.{0}⦄ (φ : B' ⟶ B),
      Stacks.InfinitesimalLifting.IsSmallExtension φ →
      ∀ (b : Spec B' ⟶ B₀) (v : Spec B' ⟶ A.over.left), v ≫ A.structureMap = b →
      ∀ (x : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk (Spec.map φ ≫ b))⟩),
        x.obj.of.obj.curve.marking i ≫ x.obj.of.obj.map ≫
          pullback.fst A.structureMap (Spec.map φ ≫ b) = Spec.map φ ≫ v →
        ∃ y : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk b)⟩,
          Nonempty (((degreeStableMapProperty A n d).fullsubcategory.map (Over.homMk (Spec.map φ) :
            Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj y ≅ x) ∧
          y.obj.of.obj.curve.marking i ≫ y.obj.of.obj.map ≫ pullback.fst A.structureMap b = v) :
    ∃ (P : Over B₀) (p : StackOver.Hom (schemeOverStack P) M(A,n,d)) (u : P ⟶ A.over),
      IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
      p.left.vcomp ev(A,n,d,i) = schemeStackMap u.left ∧ Smooth u.left := by
  classical
  letI := degreeStableMapProperty_isClosed A n d
  let F := (degreeStableMapProperty A n d).fullsubcategory
  have hG : ∀ U : (Over B₀)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩) :=
    HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A n d
  have hS : F.IsStack (Scheme.fppfTopology.over B₀) :=
    HilbertGraph.homologicalDegreeComponent_isStack.{0} A n d
  obtain ⟨U, pU, hEt, hSurj⟩ := (stableMapDMRealization_dm A n d).1.exists_etale_atlas
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) pU := by
    refine ⟨hEt.1, hEt.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let 𝒜 : SmoothAtlas M(A,n,d).X.toSchPseudofunctor :=
    ⟨U, pU, hSm, hSurj⟩
  let P : Over B₀ := Over.mk (M(A,n,d).atlasStr 𝒜)
  have hbase : (schemeOverStack P).toBase = schemeStackMap P.hom := by
    change HodgeAtoms.Stack.ofPresheafHom
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map P.hom).hom =
      HodgeAtoms.schemeStackMap P.hom
    rw [HodgeAtoms.schemeStackMap_def,
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have hPstr : ∀ (T : Scheme.{0})
      (x : (schemeOverStack P).X.toSchPseudofunctor.obj (.mk (op T))),
      M(A,n,d).str ((𝒜.map.app (.mk (op T))).toFunctor.obj x) =
        (schemeOverStack P).str x := by
    intro T x
    obtain ⟨⟨t⟩⟩ := x
    rw [StacksBridge.str_atlasMap]
    show t ≫ M(A,n,d).atlasStr 𝒜 = (schemeOverStack P).str ⟨⟨t⟩⟩
    change t ≫ M(A,n,d).atlasStr 𝒜 =
      pt (yoneda.obj B₀) (((schemeOverStack P).toBase.app (.mk (op T))).toFunctor.obj ⟨⟨t⟩⟩)
    rw [hbase, pt_schemeStackMap_apply]
    rfl
  let p : StackOver.Hom (schemeOverStack P) M(A,n,d) :=
    StackOver.Hom.mk' 𝒜.map hPstr
  let evi : M(A,n,d).X.toSchPseudofunctor ⟶
      (schemeStack A.over.left).toSchPseudofunctor :=
    (evaluationProductMorphism A n d).left ≫
      schemeStackMap (WidePullback.π (fun _ : Fin n => A.over.hom) i)
  let uleft : 𝒜.U ⟶ A.over.left :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj 𝒜.U) (Y := yoneda.obj A.over.left)
      (p.left.vcomp evi))
  have hu_w : uleft ≫ A.over.hom = P.hom := by
    have hev : evi.vcomp (schemeStackMap A.structureMap) = M(A,n,d).toBase := by
      have hπ : WidePullback.π (fun _ : Fin n => A.over.hom) i ≫ A.structureMap =
          (schemePower A.over n).hom :=
        WidePullback.π_arrow (fun _ : Fin n => A.over.hom) i
      have hcomp : (schemeStackMap (WidePullback.π (fun _ : Fin n => A.over.hom) i)).vcomp
            (schemeStackMap A.structureMap) =
          schemeStackMap (schemePower A.over n).hom := by
        rw [← schemeStackMap_comp_eq, hπ]
      calc evi.vcomp (schemeStackMap A.structureMap)
          = (evaluationProductMorphism A n d).left.vcomp
              ((schemeStackMap (WidePullback.π (fun _ : Fin n => A.over.hom) i)).vcomp
                (schemeStackMap A.structureMap)) := strongTrans_vcomp_assoc _ _ _
        _ = (evaluationProductMorphism A n d).left.vcomp
              (schemeStackMap (schemePower A.over n).hom) := by rw [hcomp]
        _ = M(A,n,d).toBase := Over.w (evaluationProductMorphism A n d)
    have h2 : (p.left.vcomp evi).vcomp (schemeStackMap A.structureMap) =
        schemeStackMap P.hom := by
      calc (p.left.vcomp evi).vcomp (schemeStackMap A.structureMap)
          = 𝒜.map.vcomp (evi.vcomp (schemeStackMap A.structureMap)) :=
            strongTrans_vcomp_assoc _ _ _
        _ = 𝒜.map.vcomp M(A,n,d).toBase := by rw [hev]
        _ = schemeStackMap P.hom := vcomp_eq_schemeStackMap_atlasStr 𝒜
    calc uleft ≫ A.over.hom
        = yoneda.preimage (homOfStrongTrans (X := yoneda.obj 𝒜.U) (Y := yoneda.obj B₀)
            ((p.left.vcomp evi).vcomp (schemeStackMap A.structureMap))) :=
          (preimage_homOfStrongTrans_comp_schemeStackMap (p.left.vcomp evi)
            A.structureMap).symm
      _ = P.hom := by rw [h2, preimage_homOfStrongTrans_schemeStackMap]
  let u : P ⟶ A.over := Over.homMk uleft hu_w
  obtain ⟨y0, hy0⟩ := exists_atlas_object F hG hS 𝒜
  have hev_incl : ∀ {R : Scheme.{0}} {s : R ⟶ B₀} (η : F.obj ⟨op (Over.mk s)⟩),
      pt (yoneda.obj A.over.left)
          (((evi.app ⟨op R⟩).toFunctor).obj ((inclFibre (F := F) R s).obj η)) =
        (degreeEvaluationOver A n d (Over.mk s) i η).left := by
    intro R s η
    have hon := evaluationProductMorphism_onFamily A n d R s η
    have hproj := congrArg Over.Hom.left
      (schemePowerLift_proj A.over n (fun j => degreeEvaluationOver A n d (Over.mk s) j η) i)
    calc pt (yoneda.obj A.over.left)
            (((evi.app ⟨op R⟩).toFunctor).obj ((inclFibre (F := F) R s).obj η))
        = pt (yoneda.obj (schemePower A.over n).left)
              ((((evaluationProductMorphism A n d).left.app ⟨op R⟩).toFunctor).obj
                ((inclFibre (F := F) R s).obj η)) ≫
            WidePullback.π (fun _ : Fin n => A.over.hom) i :=
          pt_schemeStackMap_apply _ _
      _ = (schemePowerLift A.over n
              (fun j => degreeEvaluationOver A n d (Over.mk s) j η)).left ≫
            WidePullback.π (fun _ : Fin n => A.over.hom) i :=
          congrArg (· ≫ WidePullback.π (fun _ : Fin n => A.over.hom) i) hon
      _ = (degreeEvaluationOver A n d (Over.mk s) i η).left := hproj
  have hev_iso : ∀ {R : Scheme.{0}}
      {a a' : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj F).Fiber R}
      (e : a ≅ a'),
      pt (yoneda.obj A.over.left) (((evi.app ⟨op R⟩).toFunctor).obj a) =
        pt (yoneda.obj A.over.left) (((evi.app ⟨op R⟩).toFunctor).obj a') := by
    intro R a a' e
    haveI : IsDiscrete ↑((schemeStack A.over.left).toSchPseudofunctor.obj ⟨op R⟩) :=
      inferInstanceAs (CategoryTheory.IsDiscrete
        (ULift.{1} (CategoryTheory.Discrete (R ⟶ A.over.left))))
    exact congrArg _ (IsDiscrete.eq_of_hom (((evi.app ⟨op R⟩).toFunctor.mapIso e).hom))
  have hdeg_y0 : (degreeEvaluationOver A n d (Over.mk P.hom) i y0).left = uleft := by
    have h1 : (𝟙 𝒜.U) ≫ uleft =
        pt (yoneda.obj A.over.left)
          (((evi.app ⟨op 𝒜.U⟩).toFunctor).obj
            (((𝒜.map).app ⟨op 𝒜.U⟩).toFunctor.obj ⟨⟨𝟙 𝒜.U⟩⟩)) :=
      comp_preimage_homOfStrongTrans (p.left.vcomp evi) (𝟙 𝒜.U)
    rw [Category.id_comp] at h1
    obtain ⟨e0⟩ := hy0 (Over.homMk (𝟙 𝒜.U) (Category.id_comp P.hom) :
      Over.mk P.hom ⟶ Over.mk P.hom)
    have hpb := degreeEvaluationOver_pullback A n d
      (Over.homMk (𝟙 𝒜.U) (Category.id_comp P.hom) : Over.mk P.hom ⟶ Over.mk P.hom) y0 i
    calc (degreeEvaluationOver A n d (Over.mk P.hom) i y0).left
        = ((Over.homMk (𝟙 𝒜.U) (Category.id_comp P.hom) :
              Over.mk P.hom ⟶ Over.mk P.hom) ≫
            degreeEvaluationOver A n d (Over.mk P.hom) i y0).left := by
          rw [Over.comp_left]
          exact (Category.id_comp _).symm
      _ = (degreeEvaluationOver A n d (Over.mk P.hom) i
            ((F.map (Over.homMk (𝟙 𝒜.U) (Category.id_comp P.hom) :
              Over.mk P.hom ⟶ Over.mk P.hom).op.toLoc).toFunctor.obj y0)).left :=
          congrArg Over.Hom.left hpb.symm
      _ = pt (yoneda.obj A.over.left)
            (((evi.app ⟨op 𝒜.U⟩).toFunctor).obj
              ((inclFibre (F := F) 𝒜.U P.hom).obj
                ((F.map (Over.homMk (𝟙 𝒜.U) (Category.id_comp P.hom) :
                  Over.mk P.hom ⟶ Over.mk P.hom).op.toLoc).toFunctor.obj y0))) :=
          (hev_incl _).symm
      _ = pt (yoneda.obj A.over.left)
            (((evi.app ⟨op 𝒜.U⟩).toFunctor).obj
              (((𝒜.map).app ⟨op 𝒜.U⟩).toFunctor.obj ⟨⟨𝟙 𝒜.U⟩⟩)) :=
          (hev_iso e0).symm
      _ = uleft := h1.symm
  have hU_lft : LocallyOfFiniteType uleft := by
    have hcomp : LocallyOfFiniteType (uleft ≫ A.structureMap) := by
      have h' : LocallyOfFiniteType P.hom :=
        atlasStr_locallyOfFiniteType_of_isFiniteTypeStack
          (stableMapDMRealization_dm A n d).2.2 𝒜
      exact hu_w.symm ▸ h'
    exact Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp hcomp
  have hsmooth : Smooth uleft := by
    haveI := hU_lft
    haveI : IsLocallyNoetherian A.over.left := by
      change IsLocallyNoetherian A.scheme
      infer_instance
    refine (Stacks.AlgebraicGeometry.smooth_iff_lifts_finiteType_smallExtensions
      uleft).mpr ?_
    intro B' B φ hφ α v hv hcomm
    have hB' : IsLocalRing B' := hφ.1
    have hB : IsLocalRing B := hφ.2.1
    have hAB' : IsArtinianRing B' := hφ.2.2.1
    have hAB : IsArtinianRing B := hφ.2.2.2.1
    have hs : Function.Surjective φ.hom := hφ.2.2.2.2.1
    have hnφ : IsNilpotent (RingHom.ker φ.hom) := by
      obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B').mp inferInstance
      exact ⟨k, eq_bot_iff.mpr ((Ideal.pow_right_mono
        (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ.hom)) k).trans hk.le)⟩
    have hnρ : IsNilpotent (RingHom.ker (IsLocalRing.residue B)) := by
      rw [IsLocalRing.ker_residue]
      exact (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
    let b : Spec B' ⟶ B₀ := v ≫ A.structureMap
    have hb_lft : LocallyOfFiniteType b := by
      have hv1 : LocallyOfFiniteType v := hv.1
      exact inferInstanceAs (LocallyOfFiniteType (v ≫ A.structureMap))
    have hcl : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hs
    have hκ : IsAlgClosed (IsLocalRing.ResidueField B) :=
      isAlgClosed_residueField_of_locallyOfFiniteType ℂ (Spec.map φ ≫ b) inferInstance
    haveI := hκ
    let a : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk P.hom := Over.homMk α (by
      calc α ≫ P.hom = α ≫ (uleft ≫ A.structureMap) :=
            congrArg (α ≫ ·) hu_w.symm
        _ = (α ≫ uleft) ≫ A.structureMap := (Category.assoc α uleft A.structureMap).symm
        _ = (Spec.map φ ≫ v) ≫ A.structureMap := by rw [hcomm]
        _ = Spec.map φ ≫ b := Category.assoc _ _ _)
    let x : F.obj ⟨op (Over.mk (Spec.map φ ≫ b))⟩ :=
      (F.map a.op.toLoc).toFunctor.obj y0
    have hxmark : x.obj.of.obj.curve.marking i ≫ x.obj.of.obj.map ≫
        pullback.fst A.structureMap (Spec.map φ ≫ b) = Spec.map φ ≫ v := by
      have hpb := degreeEvaluationOver_pullback A n d a y0 i
      calc x.obj.of.obj.curve.marking i ≫ x.obj.of.obj.map ≫
              pullback.fst A.structureMap (Spec.map φ ≫ b)
          = (degreeEvaluationOver A n d (Over.mk (Spec.map φ ≫ b)) i x).left :=
            (degreeEvaluationOver_left A n d (Over.mk (Spec.map φ ≫ b)) i x).symm
        _ = (a ≫ degreeEvaluationOver A n d (Over.mk P.hom) i y0).left :=
            congrArg Over.Hom.left hpb
        _ = α ≫ uleft := congrArg (α ≫ ·) hdeg_y0
        _ = Spec.map φ ≫ v := hcomm
    obtain ⟨y, ⟨ey⟩, hymark⟩ := hlift φ hφ b v rfl x hxmark
    let j : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b := Over.homMk (Spec.map φ)
    obtain ⟨i₁⟩ := hy0 a
    have i₂ := i₁ ≪≫ (inclFibre (F := F) _ _).mapIso ey.symm ≪≫
      eqToIso (pullObj_mk (F := F) j y)
    obtain ⟨γ, hγ, ⟨i₃⟩⟩ := exists_atlasPoint_extension 𝒜.map 𝒜.isSmooth
      (IsLocalRing.ResidueField B) φ hs hnφ (CommRingCat.ofHom (IsLocalRing.residue B))
      IsLocalRing.residue_surjective hnρ ((inclFibre (F := F) (Spec B') b).obj y) α i₂
    refine ⟨γ, hγ, ?_⟩
    have hγpt : γ ≫ uleft =
        pt (yoneda.obj A.over.left)
          (((evi.app ⟨op (Spec B')⟩).toFunctor).obj
            (((𝒜.map).app ⟨op (Spec B')⟩).toFunctor.obj ⟨⟨γ⟩⟩)) :=
      comp_preimage_homOfStrongTrans (p.left.vcomp evi) γ
    calc γ ≫ uleft
        = pt (yoneda.obj A.over.left)
            (((evi.app ⟨op (Spec B')⟩).toFunctor).obj
              (((𝒜.map).app ⟨op (Spec B')⟩).toFunctor.obj ⟨⟨γ⟩⟩)) := hγpt
      _ = pt (yoneda.obj A.over.left)
            (((evi.app ⟨op (Spec B')⟩).toFunctor).obj
              ((inclFibre (F := F) (Spec B') b).obj y)) := hev_iso i₃
      _ = (degreeEvaluationOver A n d (Over.mk b) i y).left := hev_incl y
      _ = y.obj.of.obj.curve.marking i ≫ y.obj.of.obj.map ≫
            pullback.fst A.structureMap b :=
          degreeEvaluationOver_left A n d (Over.mk b) i y
      _ = v := hymark
  refine ⟨P, p, u, hEt, hSurj, ?_, hsmooth⟩
  exact delta_flat_strongTrans_eq_schemeStackMap (p.left.vcomp evi)

end HodgeAtoms
