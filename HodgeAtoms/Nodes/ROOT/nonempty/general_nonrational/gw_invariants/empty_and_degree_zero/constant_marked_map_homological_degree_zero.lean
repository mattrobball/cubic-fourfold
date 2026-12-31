module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

/-- A marked family whose target map factors through a section has homological degree zero. -/
@[blueprint "constant_marked_map_homological_degree_zero"]
theorem constantMarkedMap_homologicalDegreeZero
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) [IsProjective sY]
    (T : Over (Spec (CommRingCat.of ℂ))) {n : ℕ}
    (ξ : MarkedMapObject sY T.hom n)
    (σ : T.left ⟶ pullback sY T.hom) (hConst : ξ.of.obj.map = ξ.of.obj.curve.toBase ≫ σ) :
    (markedMapDegreeObjectProperty sY n 0).prop ⟨op T⟩ ξ := by
  -- The section `σ` is a section of the second projection, by cancelling the curve.
  have hσsnd : σ ≫ pullback.snd sY T.hom = 𝟙 T.left := by
    have : Epi ξ.of.obj.curve.toBase := Flat.epi_of_flat_of_surjective _
    refine (cancel_epi ξ.of.obj.curve.toBase).mp ?_
    rw [Category.comp_id, ← Category.assoc, ← hConst]
    exact ξ.of.obj.w
  let y : T.left ⟶ Y := σ ≫ pullback.fst sY T.hom
  have hy : y ≫ sY = T.hom := by
    show (σ ≫ pullback.fst sY T.hom) ≫ sY = T.hom
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσsnd, Category.id_comp]
  -- Pulling a marked map back and pushing to `Y` is compatible with the original evaluation.
  have hPull : ∀ {A B : Over (Spec (.of ℂ))} (a : B ⟶ A) (X : MarkedMapObject sY A.hom n),
      ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom =
        pullback.fst X.of.obj.curve.toBase a.left ≫ X.of.obj.map ≫ pullback.fst sY A.hom := by
    intro A B a X
    have hobj : ((markedMapPull sY n a).obj X).of.obj =
        (X.of.obj.pullback a.left).postcomp
          (pullback.map (pullback.snd sY A.hom) a.left sY B.hom
            (pullback.fst sY A.hom) (𝟙 B.left) A.hom
            (by simp [pullback.condition]) (by simp)) (by simp) := rfl
    have h1 : ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom =
        (X.of.obj.pullback a.left).map ≫
          pullback.map (pullback.snd sY A.hom) a.left sY B.hom
            (pullback.fst sY A.hom) (𝟙 B.left) A.hom
            (by simp [pullback.condition]) (by simp) ≫ pullback.fst sY B.hom := rfl
    rw [h1, pullback.lift_fst, ← Category.assoc, PrestableMap.pullback_map_fst]
    exact Category.assoc _ _ _
  -- The auxiliary marked map to `Spec ℂ` with the same pointed curve.
  let σ0 : T.left ⟶ pullback (𝟙 (Spec (.of ℂ))) T.hom :=
    pullback.lift T.hom (𝟙 T.left) (by simp)
  let F0 : PrestableMap (pullback.snd (𝟙 (Spec (.of ℂ))) T.hom) n :=
    PrestableMap.const ξ.of.obj.curve σ0 (pullback.lift_snd _ _ _)
  let ξ0 : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n := ⟨⟨F0, ξ.of.property⟩⟩
  let ξs : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T)) := ξ
  change markedMapDescendedDegreeOpen sY n T ξs 0 = ⊤
  rw [markedMapDescendedDegreeOpen_def]
  apply eq_top_iff.mpr
  intro t _
  obtain ⟨U, hUaff, htU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : T.left.Opens)) trivial
  let U₀ : Over (Spec (.of ℂ)) := Over.mk (U.ι ≫ T.hom)
  let i : U₀ ⟶ T := Over.homMk U.ι rfl
  letI : IsProjective (𝟙 (Spec (.of ℂ))) :=
    complexSpecIdentity_isProjective
  letI : IsGrothendieckProjective (𝟙 (Spec (.of ℂ))) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective
      { scheme := Spec (.of ℂ)
        structureMap := 𝟙 (Spec (.of ℂ)) }
  obtain ⟨m0⟩ := (arbitraryBaseDescent (Spec (.of ℂ)) (𝟙 (Spec (.of ℂ))) n T ξ0 0 U₀ i).1
    hUaff
  letI : LocallyOfFiniteType m0.T.hom := m0.finiteType.1
  letI : QuasiCompact m0.T.hom := m0.finiteType.2
  -- The constant model over `B' = T₀ × Y`.
  let B' : Over (Spec (.of ℂ)) := Over.mk (pullback.fst m0.T.hom sY ≫ m0.T.hom)
  let pr1 : B' ⟶ m0.T := Over.homMk (pullback.fst m0.T.hom sY) rfl
  let pr2 : B' ⟶ Over.mk sY := Over.homMk (pullback.snd m0.T.hom sY) pullback.condition.symm
  have hpr1l : pr1.left = pullback.fst m0.T.hom sY := rfl
  have hpr2l : pr2.left = pullback.snd m0.T.hom sY := rfl
  haveI : IsProper sY := IsProjective.isProper
  have hB'fin : LocallyOfFiniteType B'.hom ∧ QuasiCompact B'.hom := by
    constructor
    · rw [← pr1.w, hpr1l]; infer_instance
    · rw [← pr1.w, hpr1l]; infer_instance
  let yU : U₀.left ⟶ Y := U.ι ≫ y
  have hyU : yU ≫ sY = U₀.hom := by
    show (U.ι ≫ y) ≫ sY = U.ι ≫ T.hom
    rw [Category.assoc, hy]
  have hB'hom : B'.hom = pullback.fst m0.T.hom sY ≫ m0.T.hom := rfl
  let u' : U₀ ⟶ B' := Over.homMk
    (pullback.lift m0.phi.left yU (by rw [m0.phi.w, hyU])) (by
      rw [hB'hom, ← Category.assoc, pullback.lift_fst]; exact m0.phi.w)
  have hu1l : u'.left ≫ pr1.left = m0.phi.left := pullback.lift_fst _ _ _
  have hu2l : u'.left ≫ pr2.left = yU := pullback.lift_snd _ _ _
  let P' : PointedPrestableFamily B'.left n := m0.eta.of.obj.curve.pullback pr1.left
  have hP'genus : GenusZero P'.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) m0.eta.of.property
  let σ' : B'.left ⟶ pullback sY B'.hom :=
    pullback.lift pr2.left (𝟙 B'.left) (by rw [Category.id_comp]; exact pr2.w)
  let F' : PrestableMap (pullback.snd sY B'.hom) n :=
    PrestableMap.const P' σ' (pullback.lift_snd _ _ _)
  let eta' : MarkedMapObject sY B'.hom n := ⟨⟨F', hP'genus⟩⟩
  have hF'fst : F'.map ≫ pullback.fst sY B'.hom = P'.toBase ≫ pr2.left := by
    show (P'.toBase ≫ σ') ≫ pullback.fst sY B'.hom = P'.toBase ≫ pr2.left
    rw [Category.assoc, pullback.lift_fst]
  -- The comparison isomorphism for the constant model.
  have hcurveξ : (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.curve =
      ξ.of.obj.curve.pullback U.ι := rfl
  have hc2 : m0.eta.of.obj.curve.pullback m0.phi.left ≅ ξ.of.obj.curve.pullback U.ι :=
    PrestableMap.toCurve.mapIso
      ((CategoryTheory.ObjectProperty.ι _).mapIso m0.theta.hom.iso)
  have hc1 : (m0.eta.of.obj.curve.pullback pr1.left).pullback u'.left ≅
      m0.eta.of.obj.curve.pullback m0.phi.left := by
    rw [← hu1l]
    exact PointedPrestableFamily.pullbackCompIso _ _ _
  have hcurveF : (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta').of.obj.curve =
      (m0.eta.of.obj.curve.pullback pr1.left).pullback u'.left := rfl
  let curveIso : (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj
        eta').of.obj.curve ≅
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.curve :=
    hc1 ≪≫ hc2
  have hGfst : (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj
        ξ).of.obj.map ≫ pullback.fst sY U₀.hom =
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.curve.toBase ≫
        yU := by
    show ((markedMapPull sY n i).obj ξ).of.obj.map ≫ pullback.fst sY U₀.hom =
      ((markedMapPull sY n i).obj ξ).of.obj.curve.toBase ≫ yU
    rw [hPull i ξ, hConst]
    show pullback.fst ξ.of.obj.curve.toBase U.ι ≫ ξ.of.obj.curve.toBase ≫ σ ≫
        pullback.fst sY T.hom =
      (ξ.of.obj.curve.pullback U.ι).toBase ≫ yU
    rw [← Category.assoc, pullback.condition, Category.assoc]
    rfl
  have hFfst : (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj
        eta').of.obj.map ≫ pullback.fst sY U₀.hom =
      (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj
        eta').of.obj.curve.toBase ≫ yU := by
    show ((markedMapPull sY n u').obj eta').of.obj.map ≫ pullback.fst sY U₀.hom =
      pullback.snd P'.toBase u'.left ≫ yU
    rw [hPull u' eta', hF'fst]
    show pullback.fst P'.toBase u'.left ≫ P'.toBase ≫ pr2.left =
      pullback.snd P'.toBase u'.left ≫ yU
    rw [← Category.assoc, pullback.condition, Category.assoc, hu2l]
  have hmapCompat : curveIso.hom.hom ≫
        (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.map =
      (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta').of.obj.map := by
    apply Limits.pullback.hom_ext
    · show (curveIso.hom.hom ≫ (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.map) ≫ pullback.fst sY U₀.hom = (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta').of.obj.map ≫ pullback.fst sY U₀.hom
      rw [Category.assoc, hGfst, ← Category.assoc, curveIso.hom.hom_comp_toBase, hFfst]
    · show (curveIso.hom.hom ≫ (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.map) ≫ pullback.snd sY U₀.hom = (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta').of.obj.map ≫ pullback.snd sY U₀.hom
      rw [Category.assoc, (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ).of.obj.w, curveIso.hom.hom_comp_toBase, (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta').of.obj.w]
  let theta' : (((markedMapSlicePseudofunctor sY n).map u'.op.toLoc).toFunctor.obj eta') ≅
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ) :=
    CategoryTheory.Core.isoMk (CategoryTheory.ObjectProperty.isoMk _
      (PrestableMap.isoMk curveIso hmapCompat))
  let m' : FiniteTypeModelData sY n U₀
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ) :=
    { T := B'
      finiteType := hB'fin
      eta := eta'
      phi := u'
      theta := theta' }
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨U, ?_⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hUaff, ?_⟩
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m', ?_⟩
  haveI : LocallyOfFiniteType B'.hom := hB'fin.1
  refine U.mem_ι_image_iff.mpr (show (⟨t, htU⟩ : U) ∈ u'.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n B' eta' 0 from ?_)
  -- It remains to show that the constant model has fibre degree zero at every complex point.
  haveI : LocallyOfFiniteType B'.hom := hB'fin.1
  have hfibre : ∀ s : ComplexPoint B',
      markedMapFibreDegree Y sY n
        (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta') = 0 := by
    intro s
    let ηs : MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n :=
      (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj eta')
    have heval : ηs.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
        ηs.of.obj.curve.toBase ≫ (s.left ≫ pr2.left) := by
      show ηs.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
        pullback.snd P'.toBase s.left ≫ (s.left ≫ pr2.left)
      show ((markedMapPull sY n s).obj eta').of.obj.map ≫
        pullback.fst sY (Over.mk (𝟙 (Spec (.of ℂ)))).hom =
        pullback.snd P'.toBase s.left ≫ (s.left ≫ pr2.left)
      rw [hPull s eta', hF'fst]
      show pullback.fst P'.toBase s.left ≫ P'.toBase ≫ pr2.left =
        pullback.snd P'.toBase s.left ≫ (s.left ≫ pr2.left)
      rw [← Category.assoc, pullback.condition, Category.assoc]
    let pY : ComplexPoint (Over.mk sY) := s ≫ Over.homMk pr2.left pr2.w
    let fov : Over.mk ηs.of.obj.curve.toBase ⟶ Over.mk sY :=
      Over.homMk (ηs.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))) (by
        change (ηs.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))) ≫ sY =
          ηs.of.obj.curve.toBase
        rw [Category.assoc, Limits.pullback.condition, Category.comp_id, ηs.of.obj.w])
    have htop : complexAnalytification.map fov =
        TopCat.ofHom (ContinuousMap.const _ pY) := by
      ext x
      show x ≫ fov = pY
      ext
      show x.left ≫ (ηs.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))) =
        s.left ≫ pr2.left
      rw [heval, ← Category.assoc]
      have hx : x.left ≫ ηs.of.obj.curve.toBase = 𝟙 (Spec (.of ℂ)) := x.w
      rw [hx]; simp
    obtain ⟨c, -, hc⟩ := markedMapFibreDegree_exists_fundamental Y sY n ηs
    rw [hc, IntegralKronecker.integralHomologyMap_apply]
    show (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)).map (complexAnalytification.map fov)).hom _ = 0
    have hz : (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map (complexAnalytification.map fov)) = 0 := by
      rw [htop]
      exact TauCeti.singularHomologyFunctor_map_const_eq_zero _ _
        (by norm_num : (2 : ℕ) ≠ 0)
    rw [hz]
    simp
  have hmem : u'.left ⟨t, htU⟩ ∈
      finiteTypeHomologicalDegreeOpen Y sY n B' eta' 0 := by
    show u'.left ⟨t, htU⟩ ∈ markedMapDegreeLocus Y sY n B' hB'fin.1 eta' 0
    exact (mem_markedMapDegreeLocus_iff Y sY n B' hB'fin.1 eta' 0 (u'.left ⟨t, htU⟩)).mpr
      ⟨connectedComponent (u'.left ⟨t, htU⟩),
        ⟨u'.left ⟨t, htU⟩, rfl⟩, mem_connectedComponent,
        fun s _ => hfibre s⟩
  exact hmem

end HodgeAtoms
