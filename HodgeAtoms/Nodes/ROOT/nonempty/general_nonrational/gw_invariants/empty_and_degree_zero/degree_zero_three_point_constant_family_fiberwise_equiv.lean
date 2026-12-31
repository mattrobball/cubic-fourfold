module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_genus_zero_stable_no_edges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_count_eq_valence_add_numMarkings
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- On a geometric fibre of a genus-zero three-pointed prestable family with stable dual
graphs, the given irreducible component has exactly three special points. -/
private theorem degreeZeroThreePointAuxCount {B : Scheme} (C : PointedPrestableFamily B 3)
    (hgenC : GenusZero C.toBase)
    (hstable : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B),
      (C.pullback x).dualGraph.IsStable)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B)
    (E : Set (C.pullback s).total) (hE : E ∈ irreducibleComponents (C.pullback s).total) :
    3 ≤ specialPointCount (C.pullback s) hE.1.genericPoint := by
  have hgen : GenusZero (C.pullback s).toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgenC
  have hstableCs := hstable K s
  haveI hnoedge : IsEmpty (C.pullback s).dualGraph.Edge :=
    (threePointGenusZeroStable_noEdges K _ hgen hstableCs).1
  have hcardEdge : Fintype.card (C.pullback s).dualGraph.Edge = 0 :=
    Fintype.card_of_isEmpty
  have hvert : Fintype.card (C.pullback s).dualGraph.Vertex ≤ 1 := by
    have h := (C.pullback s).dualGraph.card_vertex_le_card_edge_add_one
    omega
  letI : IsLocallyNoetherian (Spec (.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  letI : IsLocallyNoetherian (C.pullback s).total :=
    LocallyOfFiniteType.isLocallyNoetherian (C.pullback s).toBase
  letI : CompactSpace (C.pullback s).total :=
    QuasiCompact.compactSpace_of_compactSpace (C.pullback s).toBase
  letI : IsNoetherian (C.pullback s).total := ⟨⟩
  letI : Finite (irreducibleComponents (C.pullback s).total) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents (C.pullback s).total) :=
    Fintype.ofFinite _
  obtain ⟨e, he_apply, hclosure⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K 3 (C.pullback s)
  have hcardComp_le : Fintype.card (irreducibleComponents (C.pullback s).total) ≤ 1 := by
    rw [← Fintype.card_congr e]
    exact hvert
  have huniq : ∀ a b : irreducibleComponents (C.pullback s).total, a = b :=
    Fintype.card_le_one_iff.mp hcardComp_le
  have hcardComp : Fintype.card (irreducibleComponents (C.pullback s).total) = 1 := by
    have hpos : 0 < Fintype.card (irreducibleComponents (C.pullback s).total) :=
      Fintype.card_pos_iff.mpr ⟨⟨E, hE⟩⟩
    omega
  set v := e.symm ⟨E, hE⟩ with hv
  have hev : e v = ⟨E, hE⟩ := e.apply_symm_apply _
  have huniqV : ∀ a b : (C.pullback s).dualGraph.Vertex, a = b :=
    fun a b => e.injective (huniq (e a) (e b))
  have hEclosed : IsClosed (E : Set (C.pullback s).total) :=
    isClosed_of_mem_irreducibleComponents _ hE
  have hg₁ : IsGenericPoint hE.1.genericPoint E := by
    have h := hE.1.isGenericPoint_genericPoint_closure
    rwa [hEclosed.closure_eq] at h
  have hg₂ : IsGenericPoint
      (((C.pullback s).total.singularLocus K).blowupToBase
        ((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint)
      E := by
    have h2 : IsGenericPoint
        (((C.pullback s).total.singularLocus K).blowupToBase
          ((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint)
        (e v : Set (C.pullback s).total) := by
      rw [he_apply v]
      show closure (Set.singleton
          (((C.pullback s).total.singularLocus K).blowupToBase
            ((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint)) =
        ((C.pullback s).total.singularLocus K).blowupToBase ''
          (((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v) :
            Set (((C.pullback s).total.singularLocus K).blowup))
      apply Set.Subset.antisymm
      · refine closure_minimal (Set.singleton_subset_iff.2
          ⟨((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint, ?_, rfl⟩)
          (by rw [← he_apply v]; exact isClosed_of_mem_irreducibleComponents _ (e v).property)
        · exact (hclosure _).subset (subset_closure (Set.mem_singleton _))
      · have step1 : ((C.pullback s).total.singularLocus K).blowupToBase ''
            (((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v) :
              Set (((C.pullback s).total.singularLocus K).blowup)) =
            ((C.pullback s).total.singularLocus K).blowupToBase ''
            closure {((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint} :=
          congrArg (fun t : Set (((C.pullback s).total.singularLocus K).blowup) =>
            ((C.pullback s).total.singularLocus K).blowupToBase '' t) (hclosure _).symm
        refine step1.subset.trans
          ((image_closure_subset_closure_image (Scheme.Hom.continuous _)).trans ?_)
        rw [Set.image_singleton]
        exact fun _ hx => hx
    rwa [hev] at h2
  have hη :
      ((C.pullback s).total.singularLocus K).blowupToBase
        ((C.pullback s).total.dualGraphVertexEquiv (C.pullback s).markingPoint v).property.1.genericPoint =
        hE.1.genericPoint := hg₂.eq hg₁
  have hcountv := specialPointCount_eq_valence_add_numMarkings (C.pullback s) v hη
  have hval : (C.pullback s).dualGraph.valence v = 0 := by
    rw [TauCeti.DualGraph.valence_def,
      Finset.filter_false_of_mem (fun h _ => fun _ => IsEmpty.false h.1), Finset.card_empty]
  have hnum : (C.pullback s).dualGraph.numMarkings v = 3 := by
    rw [TauCeti.DualGraph.numMarkings_def,
      Finset.filter_true_of_mem (fun i _ => huniqV _ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- A degree-zero three-pointed stable-map family is constant through a base map, and
every irreducible component of every geometric fibre of its curve has at least three
special points. -/
private theorem degreeZeroThreePointAuxKey (Y : SmoothProjectiveComplexVariety)
    [inst : (degreeStableMapProperty Y 3 0).IsClosedUnderMapObj]
    (T : Over (Spec (CommRingCat.of ℂ)))
    (τ : (degreeStableMapProperty Y 3 0).fullsubcategory.obj ⟨op T⟩) :
    ∃ (y : T.left ⟶ Y.scheme) (hy : y ≫ Y.structureMap = T.hom),
      τ.obj.of.obj.map = τ.obj.of.obj.curve.toBase ≫
        pullback.lift y (𝟙 T.left) (by simpa using hy) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ T.left)
        (E : Set (τ.obj.of.obj.curve.pullback x).total)
        (hE : E ∈ irreducibleComponents (τ.obj.of.obj.curve.pullback x).total),
        3 ≤ specialPointCount (τ.obj.of.obj.curve.pullback x) hE.1.genericPoint := by
  obtain ⟨y, hy, hmap⟩ := degreeZeroFamilyMapFactorsThroughBase Y 3 T τ.obj
    (degreeStableMapProperty_degree τ.property)
  refine ⟨y, hy, hmap, ?_⟩
  have hconst : ∀ (F : PrestableMap (pullback.snd Y.structureMap T.hom) 3)
      (σ : T.left ⟶ pullback Y.structureMap T.hom)
      (hσ : σ ≫ pullback.snd Y.structureMap T.hom = 𝟙 T.left),
      F.map = F.curve.toBase ≫ σ → F = PrestableMap.const F.curve σ hσ := by
    rintro ⟨curve, map, w⟩ σ hσ hmapF
    have h2 : map = curve.toBase ≫ σ := hmapF
    simp only [h2]
    rfl
  have hstable : (τ.obj.of.obj).IsStableMap :=
    stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable τ.property)
  rw [hconst τ.obj.of.obj _ (pullback.lift_snd _ _ _) hmap] at hstable
  have hall : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ T.left),
      (τ.obj.of.obj.curve.pullback x).dualGraph.IsStable :=
    (PrestableMap.isStableMap_const_iff _ _ _).mp hstable
  intro Ω _ _ x E hE
  exact degreeZeroThreePointAuxCount _ τ.obj.of.property hall Ω x E hE

/-- Two stable-map families over a complex scheme `R` whose images in the realized moduli stack are
related by a morphism in the fibre over `R` have the same evaluation map at every marking. -/
private theorem degreeZeroThreePointAuxEvalEq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [inst : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (R : Scheme.{0}) (s s' : R ⟶ Spec (CommRingCat.of ℂ))
    (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk s)⟩)
    (ξ' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk s')⟩)
    (α : (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) R s).obj ξ ⟶
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) R s').obj ξ')
    (i : Fin n) :
    (degreeEvaluationOver Y n β (Over.mk s) i ξ).left =
      (degreeEvaluationOver Y n β (Over.mk s') i ξ').left := by
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  let A : Pseudofunctor.CoGrothendieck F := ⟨Over.mk s, ξ⟩
  let B : Pseudofunctor.CoGrothendieck F := ⟨Over.mk s', ξ'⟩
  let ψ : A ⟶ B := α.1
  have hbase : ψ.base.left = 𝟙 R := by
    have hfac := @CategoryTheory.IsHomLift.fac _ _ _ _ (totalProj F) _ _ _ _ (𝟙 R) α.1 α.2
    have hfac' : 𝟙 R = 𝟙 R ≫ ψ.base.left ≫ 𝟙 R := hfac
    rw [Category.id_comp] at hfac'
    exact (hfac'.trans (Category.comp_id _)).symm
  let evi := evaluationMorphisms Y n β i
  have h : (degreeEvaluationOver Y n β (Over.mk s) i ξ).left =
      ψ.base.left ≫ (degreeEvaluationOver Y n β (Over.mk s') i ξ').left :=
    (Discrete.eq_of_hom (ULiftHom.down.map
      ((evi.app ⟨op A.base⟩).toFunctor.map (ULiftHom.up.map ψ.fiber)))).trans
      (Discrete.eq_of_hom (ULiftHom.down.map
        ((evi.naturality ψ.base.op.toLoc).hom.toNatTrans.app B.fiber)))
  exact h.trans ((congrArg (· ≫ (degreeEvaluationOver Y n β (Over.mk s') i ξ').left) hbase).trans
    (Category.id_comp _))

/-- The family description makes the constant morphism an equivalence on every fibre groupoid. -/
@[blueprint "degree_zero_three_point_constant_family_fiberwise_equiv"]
theorem degreeZero_threePoint_constantFamily_fiberwiseEquiv (Y : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let M₃ := stableMapDMRealization Y 3 0
    let Yn₃ := schemePower Y.over 3
    let Yn₃Stack : StackOver S := ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
    let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let line := ProjectiveSpace.toBase (Fin 2) S
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    letI := degreeStableMapProperty_isClosed Y 3 0
    let threePointFamilies := (degreeStableMapProperty Y 3 0).fullsubcategory
    ∀ (constant : StackOver.Hom YStack M₃),
      (∀ (T : Over S) (y : T ⟶ Y.over),
        let yPoint : YStack.X.toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨y.left⟩⟩
        let image := ((constant.left.app ⟨op T.left⟩).toFunctor.obj yPoint)
        ∃ ξ : threePointFamilies.obj ⟨op (Over.mk T.hom)⟩,
          (inclFibre (F := threePointFamilies) T.left T.hom).obj ξ = image ∧
          let family := ξ.obj.of.obj
          ∃ e : family.curve.total ≅ pullback line T.hom,
            e.hom ≫ pullback.snd line T.hom = family.curve.toBase ∧
            (∀ i, family.curve.marking i ≫ e.hom ≫ pullback.fst line T.hom = T.hom ≫ marks i) ∧
            family.map ≫ pullback.fst Y.structureMap T.hom =
              e.hom ≫ pullback.snd line T.hom ≫ y.left) →
      constant.left.IsFiberwiseEquiv := by
  intro S YStack M₃ Yn₃ Yn₃Stack diagonal diagonalStack line coordinates marks
    threePointFamilies constant hFamily
  obtain ⟨isoClass, hclass, -⟩ := Stack.pointModuliCurveClassification
  letI := degreeStableMapProperty_isClosed Y 3 0
  have hcount : ∀ (T : Over S) (τ : threePointFamilies.obj ⟨op T⟩)
      (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left)
      (E : Set (τ.obj.of.obj.curve.pullback s).total)
      (hE : E ∈ irreducibleComponents (τ.obj.of.obj.curve.pullback s).total),
      3 ≤ specialPointCount (τ.obj.of.obj.curve.pullback s) hE.1.genericPoint := by
    intro T τ K _ _ s E hE
    obtain ⟨-, -, -, hst⟩ := degreeZeroThreePointAuxKey Y T τ
    exact hst K s E hE
  have hunique : ∀ (T : Over S) (τ : threePointFamilies.obj ⟨op T⟩) (u : τ ⟶ τ), u = 𝟙 τ := by
    intro T τ u
    obtain ⟨-, -, -, hstτ⟩ := degreeZeroThreePointAuxKey Y T τ
    obtain ⟨hover₁, hmarks₁, huniq₁⟩ := hclass T τ.obj.of.obj.curve τ.obj.of.property hstτ
    have hφhom : u.hom.iso.hom.hom.curve.hom ≫ u.hom.iso.inv.hom.curve.hom =
        𝟙 τ.obj.of.obj.curve.total := by
      have h := congrArg (fun f => f.hom.curve.hom) (Iso.hom_inv_id u.hom.iso)
      simpa only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        PrestableMap.id_curve, PointedPrestableFamily.id_hom] using h
    have hφinv : u.hom.iso.inv.hom.curve.hom ≫ u.hom.iso.hom.hom.curve.hom =
        𝟙 τ.obj.of.obj.curve.total := by
      have h := congrArg (fun f => f.hom.curve.hom) (Iso.inv_hom_id u.hom.iso)
      simpa only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        PrestableMap.id_curve, PointedPrestableFamily.id_hom] using h
    have hφw : u.hom.iso.hom.hom.curve.hom ≫ τ.obj.of.obj.curve.toBase =
        τ.obj.of.obj.curve.toBase := u.hom.iso.hom.hom.curve.hom_comp_toBase
    have hφm : ∀ i, τ.obj.of.obj.curve.marking i ≫ u.hom.iso.hom.hom.curve.hom =
        τ.obj.of.obj.curve.marking i := fun i => u.hom.iso.hom.hom.curve.marking_comp_hom i
    let φ' := (⟨u.hom.iso.hom.hom.curve.hom, u.hom.iso.inv.hom.curve.hom, hφhom, hφinv⟩ :
      τ.obj.of.obj.curve.total ≅ τ.obj.of.obj.curve.total).trans
      (isoClass T τ.obj.of.obj.curve τ.obj.of.property hstτ)
    have hφeq : φ' = isoClass T τ.obj.of.obj.curve τ.obj.of.property hstτ :=
      huniq₁ φ' (by
        show (u.hom.iso.hom.hom.curve.hom ≫
          (isoClass T τ.obj.of.obj.curve τ.obj.of.property hstτ).hom) ≫ _ = _
        rw [Category.assoc, hover₁, hφw]) (by
        intro i
        show τ.obj.of.obj.curve.marking i ≫ (u.hom.iso.hom.hom.curve.hom ≫
          (isoClass T τ.obj.of.obj.curve τ.obj.of.property hstτ).hom) = _
        rw [← Category.assoc, hφm i]
        exact hmarks₁ i)
    have hu : u.hom.iso.hom.hom.curve.hom = 𝟙 τ.obj.of.obj.curve.total := by
      have h := congrArg Iso.hom hφeq
      have h2 := congrArg (· ≫ (isoClass T τ.obj.of.obj.curve τ.obj.of.property hstτ).inv) h
      simp only [φ', Iso.trans_hom] at h2
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h2
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    exact hu
  have hcompare : ∀ (T : Over S) (τ₁ τ₂ : threePointFamilies.obj ⟨op T⟩)
      (y : T.left ⟶ Y.scheme) (hy : y ≫ Y.structureMap = T.hom)
      (hmap₁ : τ₁.obj.of.obj.map = τ₁.obj.of.obj.curve.toBase ≫
        pullback.lift y (𝟙 T.left) (by simpa using hy))
      (hmap₂ : τ₂.obj.of.obj.map = τ₂.obj.of.obj.curve.toBase ≫
        pullback.lift y (𝟙 T.left) (by simpa using hy)),
      Nonempty (τ₁ ≅ τ₂) := by
    intro T τ₁ τ₂ y hy hmap₁ hmap₂
    obtain ⟨-, -, -, hst₁⟩ := degreeZeroThreePointAuxKey Y T τ₁
    obtain ⟨-, -, -, hst₂⟩ := degreeZeroThreePointAuxKey Y T τ₂
    obtain ⟨hover₁, hmarks₁, -⟩ := hclass T τ₁.obj.of.obj.curve τ₁.obj.of.property hst₁
    obtain ⟨hover₂, hmarks₂, -⟩ := hclass T τ₂.obj.of.obj.curve τ₂.obj.of.property hst₂
    let ecurve : τ₁.obj.of.obj.curve.total ≅ τ₂.obj.of.obj.curve.total :=
      (isoClass T τ₁.obj.of.obj.curve τ₁.obj.of.property hst₁).trans
        (isoClass T τ₂.obj.of.obj.curve τ₂.obj.of.property hst₂).symm
    have hoverc : ecurve.hom ≫ τ₂.obj.of.obj.curve.toBase = τ₁.obj.of.obj.curve.toBase := by
      show ((isoClass T τ₁.obj.of.obj.curve τ₁.obj.of.property hst₁).hom ≫
        (isoClass T τ₂.obj.of.obj.curve τ₂.obj.of.property hst₂).inv) ≫
        τ₂.obj.of.obj.curve.toBase = _
      rw [← hover₂]
      simp [hover₁]
    have hmarksc : ∀ i, τ₁.obj.of.obj.curve.marking i ≫ ecurve.hom =
        τ₂.obj.of.obj.curve.marking i := by
      intro i
      show τ₁.obj.of.obj.curve.marking i ≫
        ((isoClass T τ₁.obj.of.obj.curve τ₁.obj.of.property hst₁).hom ≫
          (isoClass T τ₂.obj.of.obj.curve τ₂.obj.of.property hst₂).inv) = _
      rw [← Category.assoc, hmarks₁ i, ← hmarks₂ i, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    let pointedIso := PointedPrestableFamily.isoMk ecurve hoverc hmarksc
    have hmapcompat : pointedIso.hom.hom ≫ τ₂.obj.of.obj.map = τ₁.obj.of.obj.map := by
      have hhom : pointedIso.hom.hom = ecurve.hom :=
        PointedPrestableFamily.isoMk_hom_hom ecurve hoverc hmarksc
      rw [hhom, hmap₂, hmap₁, ← Category.assoc, hoverc]
    exact ⟨ObjectProperty.isoMk _
      (Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk pointedIso hmapcompat)))⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro R
  haveI : ((constant.left.app ⟨op R⟩).toFunctor).EssSurj := by
    refine ⟨?_⟩
    intro a
    set g := SliceExtension.g a with hgdef
    set τ := (SliceExtension.base_eq a).symm ▸ a.1.fiber with hτdef
    have ha : (inclFibre (F := threePointFamilies) R g).obj τ = a := SliceExtension.mk_eta a
    obtain ⟨y, hy, hmapτ, -⟩ := degreeZeroThreePointAuxKey Y (Over.mk g) τ
    obtain ⟨τ0, himage0, e0, hbase0, -, hmap0⟩ := hFamily (Over.mk g) (Over.homMk y hy)
    have hmapτ0 : τ0.obj.of.obj.map = τ0.obj.of.obj.curve.toBase ≫
        pullback.lift y (𝟙 (Over.mk g).left) (by simpa using hy) := by
      apply pullback.hom_ext
      · show τ0.obj.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom =
          (τ0.obj.of.obj.curve.toBase ≫
            pullback.lift y (𝟙 (Over.mk g).left) (by simpa using hy)) ≫
            pullback.fst Y.structureMap (Over.mk g).hom
        rw [hmap0, ← Category.assoc, hbase0]
        simp [pullback.lift_fst]
      · rw [τ0.obj.of.obj.w]
        simp [pullback.lift_snd]
    obtain ⟨isoSlice⟩ := hcompare (Over.mk g) τ τ0 y hy hmapτ hmapτ0
    exact ⟨⟨⟨y⟩⟩, ⟨(eqToIso himage0).symm.trans
      (((inclFibre (F := threePointFamilies) R g).mapIso isoSlice).symm.trans (eqToIso ha))⟩⟩
  haveI : ((constant.left.app ⟨op R⟩).toFunctor).Full := by
    refine ⟨?_⟩
    intro a b α
    obtain ⟨⟨ya⟩⟩ := a
    obtain ⟨⟨yb⟩⟩ := b
    obtain ⟨ξa, himagea, ea, hbasea, -, hmapa⟩ :=
      hFamily (Over.mk (ya ≫ Y.structureMap)) (Over.homMk ya rfl)
    obtain ⟨ξb, himageb, eb, hbaseb, -, hmapb⟩ :=
      hFamily (Over.mk (yb ≫ Y.structureMap)) (Over.homMk yb rfl)
    have himagea' : (inclFibre (F := threePointFamilies) R (ya ≫ Y.structureMap)).obj ξa =
        ((constant.left.app ⟨op R⟩).toFunctor.obj ⟨⟨ya⟩⟩) := himagea
    have himageb' : (inclFibre (F := threePointFamilies) R (yb ≫ Y.structureMap)).obj ξb =
        ((constant.left.app ⟨op R⟩).toFunctor.obj ⟨⟨yb⟩⟩) := himageb
    have hcoord_a : degreeEvaluationOver Y 3 0 (Over.mk (ya ≫ Y.structureMap)) 0 ξa =
        Over.homMk ya rfl := by
      apply Over.OverMorphism.ext
      rw [degreeEvaluationOver_left, hmapa, ← Category.assoc ea.hom, hbasea, ← Category.assoc,
        ξa.obj.of.obj.curve.marking_comp_toBase]
      exact Category.id_comp _
    have hcoord_b : degreeEvaluationOver Y 3 0 (Over.mk (yb ≫ Y.structureMap)) 0 ξb =
        Over.homMk yb rfl := by
      apply Over.OverMorphism.ext
      rw [degreeEvaluationOver_left, hmapb, ← Category.assoc eb.hom, hbaseb, ← Category.assoc,
        ξb.obj.of.obj.curve.marking_comp_toBase]
      exact Category.id_comp _
    have hya : ya = yb := by
      have h := degreeZeroThreePointAuxEvalEq Y 3 0 R _ _ ξa ξb
        (eqToHom himagea' ≫ α ≫ eqToHom himageb'.symm) 0
      exact (congrArg Over.Hom.left hcoord_a).symm.trans
        (h.trans (congrArg Over.Hom.left hcoord_b))
    subst hya
    obtain ⟨u, hu⟩ := (inclFibre (F := threePointFamilies) R (ya ≫ Y.structureMap)).map_surjective
      ((eqToIso himagea').hom ≫ α ≫ (eqToIso himagea').inv)
    rw [hunique _ ξa u, (inclFibre (F := threePointFamilies) R (ya ≫ Y.structureMap)).map_id ξa] at hu
    have hα : α = 𝟙 (((constant.left.app ⟨op R⟩).toFunctor.obj ⟨⟨ya⟩⟩)) := by
      have key : ∀ {x y : (totalProj threePointFamilies).Fiber R} (e : x ≅ y) (f : y ⟶ y),
          𝟙 x = e.hom ≫ f ≫ e.inv → f = 𝟙 y := by
        intro x y e f h
        haveI : Epi e.hom := IsIso.epi_of_iso e.hom
        haveI : Mono e.inv := IsIso.mono_of_iso e.inv
        apply (cancel_epi e.hom).1
        apply (cancel_mono e.inv).1
        simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id] using h.symm
      exact key (eqToIso himagea') α hu
    exact ⟨𝟙 _, (CategoryTheory.Functor.map_id _ _).trans hα.symm⟩
  haveI : ((constant.left.app ⟨op R⟩).toFunctor).Faithful := by
    refine ⟨?_⟩
    intro a b u v _
    obtain ⟨⟨ya⟩⟩ := a
    obtain ⟨⟨yb⟩⟩ := b
    exact schemeStack_hom_subsingleton _ _ _ _ _
  exact Functor.IsEquivalence.mk inferInstance inferInstance inferInstance

end HodgeAtoms
