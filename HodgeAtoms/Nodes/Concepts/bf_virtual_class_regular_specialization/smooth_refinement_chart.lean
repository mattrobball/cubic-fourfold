module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_lift_open

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.relative_cone_lift_projection_agrees.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.bicategory_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.common_smooth_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.closed_immersion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import StacksFrontier.AlgebraicGeometry.Etale.LiftAcrossClosedImmersion
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_ambient

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A common refinement chart for two chart lifts: étale locally on the test scheme there is a
chart lifting the restricted test map with source the cover member and chart map the identity,
together with normal-sheaf chart changes from it to both restricted lifts, compatible with the
projection maps and the source identifications. The common ambient is étale over the product. -/
theorem regularSpecialization_affineRefinementChart
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t) :
    ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T,
      ∀ i : cover.I₀,
        let r := cover.f i
        ∃ hr : Etale r,
          let b₀' := restrictConeChartLift b₀ r hr
          let b₁' := restrictConeChartLift b₁ r hr
          ∃ (refinementLift : RelativeConeChartLift (p := p)
                (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) t))
            (_ : refinementLift.chart.U = cover.X i)
            (_ : HEq refinementLift.map (𝟙 (cover.X i)))
            (projection₀ : NormalSheafChartChange p coneSchemeMapComp
              refinementLift.chart b₀'.chart)
            (projection₁ : NormalSheafChartChange p coneSchemeMapComp
              refinementLift.chart b₁'.chart)
            (triangle₀ : refinementLift.map ≫ projection₀.ambient.chartMap = b₀'.map)
            (triangle₁ : refinementLift.map ≫ projection₁.ambient.chartMap = b₁'.map),
            IsAffine refinementLift.chart.P ∧ IsAffine refinementLift.chart.U ∧
            HEq projection₀.sourceCell b₀'.overSource.symm ∧
            HEq projection₁.sourceCell b₁'.overSource.symm ∧
            RelativeConeLiftProjectionAgrees refinementLift b₀' projection₀ triangle₀ ∧
            RelativeConeLiftProjectionAgrees refinementLift b₁' projection₁ triangle₁ ∧
            ∃ chart : StackInGroupoids.Hom (schemeStack refinementLift.chart.P)
              (twoFibreProductStack b₀'.chart.toTarget b₁'.chart.toTarget),
              IsRepresentableWith (HoldsViaSome @Etale) chart ∧
              Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst b₀'.chart.toTarget b₁'.chart.toTarget ≅
                schemeStackMap projection₀.ambient.ambientMap) ∧
              Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd b₀'.chart.toTarget b₁'.chart.toTarget ≅
                schemeStackMap projection₁.ambient.ambientMap) := by
  classical
  let m {V W : Scheme.{0}} (g : V ⟶ W) :
      (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap g
  let c₀ := b₀.chart
  let c₁ := b₁.chart
  let f₀ : T ⟶ c₀.P := b₀.map ≫ c₀.i
  let f₁ : T ⟶ c₁.P := b₁.map ≫ c₁.i
  let toTP₀ : m f₀ ≫ c₀.toTarget ≅ t ≫ (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :=
    whiskerRightIso (coneSchemeMapComp b₀.map c₀.i) c₀.toTarget ≪≫
    α_ (m b₀.map) (m c₀.i) c₀.toTarget ≪≫
    whiskerLeftIso (m b₀.map) c₀.overTarget ≪≫
    (α_ (m b₀.map) c₀.toSource p).symm ≪≫
    whiskerRightIso b₀.overSource p
  let toTP₁ : m f₁ ≫ c₁.toTarget ≅ t ≫ (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :=
    whiskerRightIso (coneSchemeMapComp b₁.map c₁.i) c₁.toTarget ≪≫
    α_ (m b₁.map) (m c₁.i) c₁.toTarget ≪≫
    whiskerLeftIso (m b₁.map) c₁.overTarget ≪≫
    (α_ (m b₁.map) c₁.toSource p).symm ≪≫
    whiskerRightIso b₁.overSource p
  let ζ : m f₀ ≫ c₀.toTarget ≅ m f₁ ≫ c₁.toTarget := toTP₀ ≪≫ toTP₁.symm
  -- Steps B & C: common smooth ambient `E` with 2-cell `γ`, and étale surjective lift `T' ⟶ T`.
  obtain ⟨E, e₀, e₁, he₀sm, he₁sm, ⟨u, hu, ⟨eu⟩, ⟨ev⟩⟩, γ, T', q, hq_et, hq_surj, rE, hre₀, hre₁, hγ_eq⟩ :=
    regularSpecialization_commonAmbient c₀ c₁ f₀ f₁ ζ
  -- Step D: pull back `c₀.i` along `q ≫ b₀.map`, form `E'' = E ×_{c₀.P} P₀''`, and shrink locally.
  have : IsClosedImmersion c₀.i := c₀.isClosedImmersion
  have : Etale b₀.map := b₀.etale
  have : Etale q := hq_et
  have : Surjective q := hq_surj
  have : Smooth e₀ := he₀sm
  have : Smooth e₁ := he₁sm
  let f0' : T' ⟶ c₀.U := q ≫ b₀.map
  have : Etale f0' := inferInstance
  obtain ⟨W, P0'', g0, hg0et, hW⟩ :=
    Stacks.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion.{0, 0} c₀.i f0'
  have hPiece : ∀ (j : W.I₀) (x : W.X j),
      ∃ (U' : (W.X j).Opens) (V : Scheme.{0})
        (vE : V ⟶ E) (_ : Etale vE)
        (i' : (U' : Scheme.{0}) ⟶ V) (_ : IsClosedImmersion i'),
        IsAffine V ∧ x ∈ U' ∧ i' ≫ vE = (U'.ι ≫ W.f j) ≫ rE := by
    intro j x
    obtain ⟨eIso, heIso⟩ := hW j
    have : Etale (g0 j) := hg0et j
    let i'' : W.X j ⟶ P0'' j := eIso.hom ≫ pullback.fst (g0 j) c₀.i
    have : IsClosedImmersion (pullback.fst (g0 j) c₀.i) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback (g0 j) c₀.i).flip
        (inferInstance : IsClosedImmersion c₀.i)
    have : IsClosedImmersion i'' := inferInstance
    have hi''_comm : i'' ≫ g0 j = (W.f j ≫ rE) ≫ e₀ := by
      calc i'' ≫ g0 j
          = eIso.hom ≫ (pullback.fst (g0 j) c₀.i ≫ g0 j) := Category.assoc _ _ _
        _ = eIso.hom ≫ (pullback.snd (g0 j) c₀.i ≫ c₀.i) := by rw [pullback.condition]
        _ = (eIso.hom ≫ pullback.snd (g0 j) c₀.i) ≫ c₀.i := (Category.assoc _ _ _).symm
        _ = (W.f j ≫ f0') ≫ c₀.i := by rw [heIso]
        _ = W.f j ≫ (q ≫ f₀) := by simp [f0', f₀, Category.assoc]
        _ = W.f j ≫ (rE ≫ e₀) := by rw [hre₀]
        _ = (W.f j ≫ rE) ≫ e₀ := (Category.assoc _ _ _).symm
    let E'' : Scheme.{0} := pullback e₀ (g0 j)
    let pE : E'' ⟶ E := pullback.fst e₀ (g0 j)
    let pP : E'' ⟶ P0'' j := pullback.snd e₀ (g0 j)
    have : Etale pE :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback e₀ (g0 j)).flip
        (inferInstance : Etale (g0 j))
    let mLift : W.X j ⟶ E'' := pullback.lift (W.f j ≫ rE) i'' hi''_comm.symm
    have hmLift_pP : mLift ≫ pP = i'' := pullback.lift_snd _ _ _
    have hmLift_pE : mLift ≫ pE = W.f j ≫ rE := pullback.lift_fst _ _ _
    have : IsClosedImmersion (mLift ≫ pP) := by rw [hmLift_pP]; infer_instance
    obtain ⟨Ux, Vx, hUV, hxU, hAff, hcl⟩ :=
      regularSpecialization_affineLiftOpen mLift pP x
    let i' : (Ux : Scheme.{0}) ⟶ (Vx : Scheme.{0}) := mLift.resLE Vx Ux hUV
    let vE : (Vx : Scheme.{0}) ⟶ E := Vx.ι ≫ pE
    have : Smooth vE := inferInstance
    have hi'vE : i' ≫ vE = (Ux.ι ≫ W.f j) ≫ rE := by
      calc i' ≫ vE
          = (mLift.resLE Vx Ux hUV ≫ Vx.ι) ≫ pE := (Category.assoc _ _ _).symm
        _ = (Ux.ι ≫ mLift) ≫ pE := by rw [Scheme.Hom.resLE_comp_ι]
        _ = Ux.ι ≫ (mLift ≫ pE) := Category.assoc _ _ _
        _ = Ux.ι ≫ (W.f j ≫ rE) := by rw [hmLift_pE]
        _ = (Ux.ι ≫ W.f j) ≫ rE := (Category.assoc _ _ _).symm
    exact ⟨Ux, (Vx : Scheme.{0}), vE, inferInstance, i', hcl, hAff, hxU, hi'vE⟩
  -- Build the étale cover of `T` indexed by `(j, x)`.
  let J := Σ j : W.I₀, W.X j
  let Uopen : ∀ idx : J, (W.X idx.1).Opens := fun idx => (hPiece idx.1 idx.2).choose
  let obj : J → Scheme.{0} := fun idx => (Uopen idx : Scheme.{0})
  let uT' : ∀ idx : J, obj idx ⟶ T' := fun idx => (Uopen idx).ι ≫ W.f idx.1
  let covMap : ∀ idx : J, obj idx ⟶ T := fun idx => uT' idx ≫ q
  have hcovMap_et : ∀ idx : J, Etale (covMap idx) := fun idx => by
    change Etale (((Uopen idx).ι ≫ W.f idx.1) ≫ q)
    infer_instance
  have hcovers : ∀ y : T, ∃ (idx : J) (z : obj idx), covMap idx z = y := by
    intro y
    obtain ⟨y', hy'⟩ := hq_surj.surj y
    obtain ⟨j, x, hx⟩ := W.exists_eq y'
    let idx : J := ⟨j, x⟩
    have hxU : x ∈ Uopen idx := by
      have hsp := (hPiece j x).choose_spec
      rcases hsp with ⟨_, _, _, _, _, _, hxU, _⟩
      exact hxU
    refine ⟨idx, ⟨x, hxU⟩, ?_⟩
    change q (W.f j ((Uopen idx).ι ⟨x, hxU⟩)) = y
    have hι : (Uopen idx).ι ⟨x, hxU⟩ = x := rfl
    rw [hι, hx, hy']
  let cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T :=
    Scheme.Cover.mkOfCovers J obj covMap hcovers hcovMap_et
  refine ⟨cover, fun idx => ?_⟩
  let r_ix : obj idx ⟶ T := covMap idx
  have hr_ix : Etale r_ix := hcovMap_et idx
  refine ⟨hr_ix, ?_⟩
  -- Unpack the piece data for `idx`.
  obtain ⟨V, vE, hvE_sm, i', hi'_cl, hAff, _hxU, hi'vE⟩ := (hPiece idx.1 idx.2).choose_spec
  have : Etale vE := hvE_sm
  have : IsClosedImmersion i' := hi'_cl
  have : Etale r_ix := hr_ix
  -- Step E: build `refinementChart`, `refinementLift`, `projection₀`, `projection₁`.
  let b₀' := restrictConeChartLift b₀ r_ix hr_ix
  let b₁' := restrictConeChartLift b₁ r_ix hr_ix
  let a₀ : V ⟶ c₀.P := vE ≫ e₀
  let a₁ : V ⟶ c₁.P := vE ≫ e₁
  have ha₀_sm : Smooth a₀ := inferInstance
  have ha₁_sm : Smooth a₁ := inferInstance
  have hcomm₀ : i' ≫ a₀ = b₀'.map ≫ c₀.i := by
    calc i' ≫ a₀ = (i' ≫ vE) ≫ e₀ := (Category.assoc _ _ _).symm
      _ = (uT' idx ≫ rE) ≫ e₀ := by rw [hi'vE]
      _ = uT' idx ≫ (rE ≫ e₀) := Category.assoc _ _ _
      _ = uT' idx ≫ (q ≫ f₀) := by rw [hre₀]
      _ = (uT' idx ≫ q ≫ b₀.map) ≫ c₀.i := by simp [f₀, Category.assoc]
      _ = b₀'.map ≫ c₀.i := by simp [b₀', restrictConeChartLift, r_ix, covMap, Category.assoc]
  have hcomm₁ : i' ≫ a₁ = b₁'.map ≫ c₁.i := by
    calc i' ≫ a₁ = (i' ≫ vE) ≫ e₁ := (Category.assoc _ _ _).symm
      _ = (uT' idx ≫ rE) ≫ e₁ := by rw [hi'vE]
      _ = uT' idx ≫ (rE ≫ e₁) := Category.assoc _ _ _
      _ = uT' idx ≫ (q ≫ f₁) := by rw [hre₁]
      _ = (uT' idx ≫ q ≫ b₁.map) ≫ c₁.i := by simp [f₁, Category.assoc]
      _ = b₁'.map ≫ c₁.i := by simp [b₁', restrictConeChartLift, r_ix, covMap, Category.assoc]
  let toSource' : (schemeStack (obj idx)).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    m r_ix ≫ (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  have htoSource'_et : IsRepresentableWith (HoldsViaSome @Etale) toSource' := by
    have : Etale b₀'.map := b₀'.etale
    have hcomp_et : IsRepresentableWith (HoldsViaSome @Etale) (m b₀'.map ≫ c₀.toSource) :=
      compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Etale) (P₃ := @Etale)
        (fun k l hk hl => by have := hk; have := hl; infer_instance)
        (m b₀'.map) c₀.toSource (schemeStackMap_representableEtale b₀'.map) c₀.etale
    exact isRepresentableWith_of_iso b₀'.overSource hcomp_et
  let toTarget' : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
    m a₀ ≫ (c₀.toTarget : (schemeStack c₀.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
  have htoTarget'_sm : IsRepresentableWith (HoldsViaSome @Smooth) toTarget' :=
    compositionRepresentable_of_comp (P₁ := @Smooth) (P₂ := @Smooth) (P₃ := @Smooth)
      (fun k l hk hl => by have := hk; have := hl; infer_instance)
      (m a₀) c₀.toTarget (schemeMap_isRepresentableWith a₀ ha₀_sm) c₀.smooth
  let sq₀ : m i' ≫ m a₀ ≅ m b₀'.map ≫ m c₀.i :=
    (coneSchemeMapComp i' a₀).symm ≪≫ eqToIso (congrArg m hcomm₀) ≪≫
      coneSchemeMapComp b₀'.map c₀.i
  let sq₁ : m i' ≫ m a₁ ≅ m b₁'.map ≫ m c₁.i :=
    (coneSchemeMapComp i' a₁).symm ≪≫ eqToIso (congrArg m hcomm₁) ≪≫
      coneSchemeMapComp b₁'.map c₁.i
  let sourceCell₀ : toSource' ≅ m b₀'.map ≫ c₀.toSource := b₀'.overSource.symm
  let sourceCell₁ : toSource' ≅ m b₁'.map ≫ c₁.toSource := b₁'.overSource.symm
  let overTarget' : m i' ≫ toTarget' ≅
      toSource' ≫ (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) :=
    whiskerLeftIso (m i') (Iso.refl toTarget').symm ≪≫
      (α_ (m i') (m a₀) c₀.toTarget).symm ≪≫
      whiskerRightIso sq₀ c₀.toTarget ≪≫
      α_ (m b₀'.map) (m c₀.i) c₀.toTarget ≪≫
      whiskerLeftIso (m b₀'.map) c₀.overTarget ≪≫
      (α_ (m b₀'.map) c₀.toSource p).symm ≪≫
      whiskerRightIso sourceCell₀.symm p
  let refinementChart : RelativeConeEmbeddingChart p :=
    { U := obj idx
      toSource := toSource'
      etale := htoSource'_et
      P := V
      toTarget := toTarget'
      smooth := htoTarget'_sm
      i := i'
      isClosedImmersion := hi'_cl
      overTarget := overTarget' }
  let eId : m (𝟙 (obj idx)) ≅ 𝟙 (schemeStack (obj idx)).toSchPseudofunctor :=
    eqToIso (congrArg ofPresheafHom (CategoryTheory.yoneda.map_id (obj idx))) ≪≫
      Pseudofunctor.ofPresheafMapId (CategoryTheory.yoneda.obj (obj idx))
  let refinementLift : RelativeConeChartLift (p := p)
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r_ix) t) :=
    { chart := refinementChart
      map := 𝟙 (obj idx)
      etale := inferInstance
      overSource := whiskerRightIso eId toSource' ≪≫ λ_ toSource' }
  -- First projection `projection₀`.
  let ambient₀ : RelativeConeAmbientComparisonData c₀ refinementChart :=
    { chartMap := b₀'.map
      chartEtale := b₀'.etale
      ambientMap := a₀
      ambientSmooth := ha₀_sm
      commutingSquare := hcomm₀
      overTarget := Iso.refl toTarget' }
  let projection₀ : NormalSheafChartChange p coneSchemeMapComp refinementChart b₀'.chart :=
    { ambient := ambient₀
      overX := ⟨AlgSpace.ofScheme.map ambient₀.chartMap, sourceCell₀⟩
      overXMap := rfl
      sourceCell := sourceCell₀
      sourceCellApp := fun _ _ => HEq.rfl
      coherent := rfl }
  -- Second projection `projection₁`.
  let ambient₁_overTarget : m a₁ ≫ c₁.toTarget ≅ toTarget' :=
    whiskerRightIso (coneSchemeMapComp vE e₁) c₁.toTarget ≪≫
    α_ (m vE) (m e₁) c₁.toTarget ≪≫
    whiskerLeftIso (m vE) γ.symm ≪≫
    (α_ (m vE) (m e₀) c₀.toTarget).symm ≪≫
    whiskerRightIso (coneSchemeMapComp vE e₀).symm c₀.toTarget
  let ambient₁ : RelativeConeAmbientComparisonData c₁ refinementChart :=
    { chartMap := b₁'.map
      chartEtale := b₁'.etale
      ambientMap := a₁
      ambientSmooth := ha₁_sm
      commutingSquare := hcomm₁
      overTarget := ambient₁_overTarget }
  have hcoh₁ :
      overTarget' =
        whiskerLeftIso (m i') ambient₁.overTarget.symm ≪≫
          (α_ (m i') (m a₁) c₁.toTarget).symm ≪≫
          whiskerRightIso sq₁ c₁.toTarget ≪≫
          α_ (m b₁'.map) (m c₁.i) c₁.toTarget ≪≫
          whiskerLeftIso (m b₁'.map) c₁.overTarget ≪≫
          (α_ (m b₁'.map) c₁.toSource p).symm ≪≫
          whiskerRightIso sourceCell₁.symm p := by
    have hν₀_eq : i' ≫ a₀ = r_ix ≫ f₀ := by
      simpa [b₀', restrictConeChartLift, f₀, Category.assoc] using hcomm₀
    have hν₁_eq : i' ≫ a₁ = r_ix ≫ f₁ := by
      simpa [b₁', restrictConeChartLift, f₁, Category.assoc] using hcomm₁
    let ν₀ : m i' ≫ m a₀ ≅ m r_ix ≫ m f₀ :=
      (coneSchemeMapComp i' a₀).symm ≪≫ eqToIso (congrArg m hν₀_eq) ≪≫
        coneSchemeMapComp r_ix f₀
    let ν₁ : m i' ≫ m a₁ ≅ m r_ix ≫ m f₁ :=
      (coneSchemeMapComp i' a₁).symm ≪≫ eqToIso (congrArg m hν₁_eq) ≪≫
        coneSchemeMapComp r_ix f₁
    have htail₀ := chart_change_rhs_eq_whiskered_toTP
      c₀.overTarget b₀.overSource (coneSchemeMapComp r_ix b₀.map)
      (coneSchemeMapComp b₀.map c₀.i) sq₀ ν₀ (iso_eq_of_target_schemeStack _ _)
    have htail₁ := chart_change_rhs_eq_whiskered_toTP
      c₁.overTarget b₁.overSource (coneSchemeMapComp r_ix b₁.map)
      (coneSchemeMapComp b₁.map c₁.i) sq₁ ν₁ (iso_eq_of_target_schemeStack _ _)
    let comp_ivE : m i' ≫ m vE ≅ m (uT' idx) ≫ m rE :=
      (coneSchemeMapComp i' vE).symm ≪≫ eqToIso (congrArg m hi'vE) ≪≫
        coneSchemeMapComp (uT' idx) rE
    let comp_r_ix : m r_ix ≅ m (uT' idx) ≫ m q := coneSchemeMapComp (uT' idx) q
    have hmid := projection1_coherent_abstract toTP₀ toTP₁ γ
      ((coneSchemeMapComp rE e₀).symm ≪≫ eqToIso (congrArg m hre₀) ≪≫ coneSchemeMapComp q f₀)
      ((coneSchemeMapComp rE e₁).symm ≪≫ eqToIso (congrArg m hre₁) ≪≫ coneSchemeMapComp q f₁)
      hγ_eq (coneSchemeMapComp vE e₀) (coneSchemeMapComp vE e₁) comp_ivE comp_r_ix ν₀ ν₁
      (iso_eq_of_target_schemeStack _ _) (iso_eq_of_target_schemeStack _ _)
    have hrefl : whiskerLeftIso (m i') (Iso.refl toTarget').symm = Iso.refl _ := by
      apply Iso.ext; simp
    calc overTarget'
        = (α_ (m i') (m a₀) c₀.toTarget).symm ≪≫
            whiskerRightIso sq₀ c₀.toTarget ≪≫
            α_ (m b₀'.map) (m c₀.i) c₀.toTarget ≪≫
            whiskerLeftIso (m b₀'.map) c₀.overTarget ≪≫
            (α_ (m b₀'.map) c₀.toSource p).symm ≪≫
            whiskerRightIso sourceCell₀.symm p := by
          change whiskerLeftIso (m i') (Iso.refl toTarget').symm ≪≫ _ = _
          rw [hrefl, Iso.refl_trans]
      _ = (α_ (m i') (m a₀) c₀.toTarget).symm ≪≫ whiskerRightIso ν₀ c₀.toTarget ≪≫
            α_ (m r_ix) (m f₀) c₀.toTarget ≪≫ whiskerLeftIso (m r_ix) toTP₀ ≪≫
            (α_ (m r_ix) t p).symm := htail₀
      _ = whiskerLeftIso (m i') ambient₁_overTarget.symm ≪≫
            (α_ (m i') (m a₁) c₁.toTarget).symm ≪≫ whiskerRightIso ν₁ c₁.toTarget ≪≫
            α_ (m r_ix) (m f₁) c₁.toTarget ≪≫ whiskerLeftIso (m r_ix) toTP₁ ≪≫
            (α_ (m r_ix) t p).symm := hmid
      _ = whiskerLeftIso (m i') ambient₁.overTarget.symm ≪≫
            (α_ (m i') (m a₁) c₁.toTarget).symm ≪≫
            whiskerRightIso sq₁ c₁.toTarget ≪≫
            α_ (m b₁'.map) (m c₁.i) c₁.toTarget ≪≫
            whiskerLeftIso (m b₁'.map) c₁.overTarget ≪≫
            (α_ (m b₁'.map) c₁.toSource p).symm ≪≫
            whiskerRightIso sourceCell₁.symm p :=
          congrArg (whiskerLeftIso (m i') ambient₁.overTarget.symm ≪≫ ·) htail₁.symm
  let projection₁ : NormalSheafChartChange p coneSchemeMapComp refinementChart b₁'.chart :=
    { ambient := ambient₁
      overX := ⟨AlgSpace.ofScheme.map ambient₁.chartMap, sourceCell₁⟩
      overXMap := rfl
      sourceCell := sourceCell₁
      sourceCellApp := fun _ _ => HEq.rfl
      coherent := hcoh₁ }
  have htri₀ : refinementLift.map ≫ projection₀.ambient.chartMap = b₀'.map :=
    Category.id_comp b₀'.map
  have htri₁ : refinementLift.map ≫ projection₁.ambient.chartMap = b₁'.map :=
    Category.id_comp b₁'.map
  have hagr₀ : RelativeConeLiftProjectionAgrees refinementLift b₀' projection₀ htri₀ :=
    (relativeConeLiftProjectionAgrees_iff refinementLift b₀' projection₀ htri₀).2
      (refinement_lift_agrees_abstract eId
        (coneSchemeMapComp (𝟙 (obj idx)) b₀'.map)
        (eqToIso (congrArg m htri₀)) b₀'.overSource
        (iso_eq_of_target_schemeStack _ _))
  have hagr₁ : RelativeConeLiftProjectionAgrees refinementLift b₁' projection₁ htri₁ :=
    (relativeConeLiftProjectionAgrees_iff refinementLift b₁' projection₁ htri₁).2
      (refinement_lift_agrees_abstract eId
        (coneSchemeMapComp (𝟙 (obj idx)) b₁'.map)
        (eqToIso (congrArg m htri₁)) b₁'.overSource
        (iso_eq_of_target_schemeStack _ _))
  have et : IsRepresentableWith (HoldsViaSome @Etale) (m vE ≫ u) :=
    compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Etale) (P₃ := @Etale)
      (fun k l hk hl => by have := hk; have := hl; infer_instance)
      (m vE) u (schemeStackMap_representableEtale vE) hu
  exact ⟨refinementLift, rfl, HEq.rfl, projection₀, projection₁, htri₀, htri₁, hAff,
    isAffine_of_isAffineHom i', HEq.rfl, HEq.rfl, hagr₀, hagr₁,
    m vE ≫ u, et,
    ⟨α_ (m vE) u _ ≪≫ whiskerLeftIso (m vE) eu ≪≫ (coneSchemeMapComp vE e₀).symm⟩,
    ⟨α_ (m vE) u _ ≪≫ whiskerLeftIso (m vE) ev ≪≫ (coneSchemeMapComp vE e₁).symm⟩⟩

/-- A common refinement chart for two chart lifts: étale locally on the test scheme there is a
chart lifting the restricted test map with source the cover member and chart map the identity,
together with normal-sheaf chart changes from it to both restricted lifts, compatible with the
projection maps and the source identifications. The common ambient is étale over the product. -/
theorem regularSpecialization_smoothRefinementChart
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) t) :
    ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T,
      ∀ i : cover.I₀,
        let r := cover.f i
        ∃ hr : Etale r,
          let b₀' := restrictConeChartLift b₀ r hr
          let b₁' := restrictConeChartLift b₁ r hr
          ∃ (refinementLift : RelativeConeChartLift (p := p)
                (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) t))
            (_ : refinementLift.chart.U = cover.X i)
            (_ : HEq refinementLift.map (𝟙 (cover.X i)))
            (projection₀ : NormalSheafChartChange p coneSchemeMapComp
              refinementLift.chart b₀'.chart)
            (projection₁ : NormalSheafChartChange p coneSchemeMapComp
              refinementLift.chart b₁'.chart)
            (triangle₀ : refinementLift.map ≫ projection₀.ambient.chartMap = b₀'.map)
            (triangle₁ : refinementLift.map ≫ projection₁.ambient.chartMap = b₁'.map),
            RelativeConeLiftProjectionAgrees refinementLift b₀' projection₀ triangle₀ ∧
            RelativeConeLiftProjectionAgrees refinementLift b₁' projection₁ triangle₁ ∧
            ∃ chart : StackInGroupoids.Hom (schemeStack refinementLift.chart.P)
              (twoFibreProductStack b₀'.chart.toTarget b₁'.chart.toTarget),
              IsRepresentableWith (HoldsViaSome @Etale) chart ∧
              Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst b₀'.chart.toTarget b₁'.chart.toTarget ≅
                schemeStackMap projection₀.ambient.ambientMap) ∧
              Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd b₀'.chart.toTarget b₁'.chart.toTarget ≅
                schemeStackMap projection₁.ambient.ambientMap) := by
  obtain ⟨cover,h⟩ := regularSpecialization_affineRefinementChart b₀ b₁
  refine ⟨cover,fun i => ?_⟩
  obtain ⟨hr,b,hU,hm,a,c,t₀,t₁,_,_,_,_,rest⟩ := h i
  exact ⟨hr,b,hU,hm,a,c,t₀,t₁,rest⟩
end HodgeAtoms.Stack
