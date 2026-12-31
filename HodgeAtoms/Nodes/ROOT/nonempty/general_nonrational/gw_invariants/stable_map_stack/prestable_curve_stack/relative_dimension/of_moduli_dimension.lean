module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».exists_extra_markings_stabilizing_geometric_curve
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_forgetful_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.smooth_charts_dimension_u
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_fiber_model»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Blowup
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Topology.Constructible.Jacobson

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory

namespace HodgeAtoms.Stack

universe u

/-- Over a field, the local Krull dimension of a scheme at any of its points, when it is
locally of finite type and smooth of relative dimension `d`, equals `d`. -/
@[blueprint "HodgeAtoms.Stack.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField"]
theorem topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField
    {K : Type u} [Field K] {X : Scheme.{u}} {d : ℕ}
    (f : X ⟶ Spec (CommRingCat.of K)) (hf : SmoothOfRelativeDimension d f) (x : X) :
    TauCeti.topologicalKrullDimAt X x = ((d : ℕ∞) : WithBot ℕ∞) := by
  have hsm := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mp hf
  have hpure := (pureRelativeDimension_iff_of_field f).mp hsm.2
  letI hOver : X.Over (Spec (CommRingCat.of K)) := OverClass.ofHom f
  have hEq : (X ↘ Spec (CommRingCat.of K)) = f := rfl
  have hLFT_f : LocallyOfFiniteType f := by
    haveI := hsm.1
    infer_instance
  have hLFT : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of K)) := hEq ▸ hLFT_f
  exact @TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional
    K _ X hOver hLFT d hpure.2 x

/-- The dimension measured on an étale neighbourhood of a point of a field spectrum valued
point of `RV.space`, when `RV.toBase` is smooth of some relative dimension `d`, is `d`. -/
@[blueprint "HodgeAtoms.Stack.hasSpaceDimensionAt_spec_of_smoothOfRelativeDimension"]
theorem hasSpaceDimensionAt_spec_of_smoothOfRelativeDimension
    {K' : Type u} [Field K'] [IsAlgClosed K']
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {t : (schemeStack (Spec (CommRingCat.of K'))).toSchPseudofunctor.StrongTrans G}
    (d : ℕ) (RV : SpaceRep f t) (hRV : HoldsViaSome (@SmoothOfRelativeDimension d) RV.toBase)
    (ξV : RV.space.obj (op (Spec (CommRingCat.of K')))) :
    HasSpaceDimensionAt RV.space (Points.mk ⟨Spec (CommRingCat.of K'),
      IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), ξV⟩) d := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists RV.toBase).mp hRV
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K' π ξV
  refine ⟨π, w.base (IsLocalRing.closedPoint K'), ?_, ?_⟩
  · have hpt : schemePoint (Spec (CommRingCat.of K')) (IsLocalRing.closedPoint K') =
        Points.mk ⟨Spec (CommRingCat.of K'),
          IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), 𝟙 _⟩ := by
      have h := (points_mk_spec_eq_schemePoint (𝟙 (Spec (CommRingCat.of K')))).symm
      exact h
    have hw2 : (yoneda.map w).app (op (Spec (CommRingCat.of K')))
        (𝟙 (Spec (CommRingCat.of K'))) = w := by simp
    calc Points.map π.a (schemePoint π.U (w.base (IsLocalRing.closedPoint K')))
        = Points.map π.a (Points.map (yoneda.map w)
            (schemePoint (Spec (CommRingCat.of K')) (IsLocalRing.closedPoint K'))) :=
          congrArg (Points.map π.a)
            (schemePoint_map w (IsLocalRing.closedPoint K')).symm
      _ = Points.map π.a (Points.map (yoneda.map w)
          (Points.mk ⟨Spec (CommRingCat.of K'),
            IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), 𝟙 _⟩)) :=
        congrArg (Points.map π.a) (congrArg (Points.map (yoneda.map w)) hpt)
      _ = Points.mk ⟨Spec (CommRingCat.of K'),
            IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), ξV⟩ := by
        rw [Points.map_mk, Points.map_mk, hw2, hw]
  · exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField _ hπ
      (w.base (IsLocalRing.closedPoint K'))

/-- If a stack over `S` has dimension `d` at a point when it is regarded as a stack over a scheme
below `S`, then it has dimension `d` there over `S`: the atlas, its dimension and the dimension of
its fibre do not involve the base. -/
theorem hasDimensionAt_of_comp_base {S S' : Scheme.{u}} (𝒳 : StackOver S) (s : S ⟶ S')
    (x : GeometricPoint 𝒳.X) (d : ℤ)
    (h : HasDimensionAt (⟨𝒳.X, 𝒳.toBase.vcomp (schemeStackMap s)⟩ : StackOver S') x d) :
    HasDimensionAt 𝒳 x d := by
  rw [hasDimensionAt_def] at h ⊢
  obtain ⟨A, hA, h⟩ := h
  have hs : LocallyOfFiniteType (𝒳.atlasStr A ≫ s) := hA
  exact ⟨A, locallyOfFiniteType_of_comp _ s, h⟩

/-- Let `S` be smooth of relative dimension `d` over a field. The stack of genus-zero prestable
curves with `n` markings over `S` has dimension `n - 3 + d` at every geometric point, provided every
universal stable genus-zero `r`-marked curve over a scheme `M` over `S` has `M` smooth of relative
dimension `r - 3` over `S`. -/
theorem prestableCurveStack_hasDimensionAt_of_smooth_base (n : ℕ) {k : Type u} [Field k]
    {S : Scheme.{u}} {d : ℕ} (s : S ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension d s]
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
    (x : GeometricPoint (StackOver.ofSlice (prestableCurveStack n S) hG hS).X)
    (hMS : ∀ (r : ℕ), 3 ≤ r → ∀ (M : Over S),
      universalStableMarkedCurve M r → SmoothOfRelativeDimension (r - 3) M.hom) :
    HasDimensionAt (StackOver.ofSlice (prestableCurveStack n S) hG hS) x ((n : ℤ) - 3 + d) := by
  classical
  let F := prestableCurveStack n S
  let I := {m : ℕ // 3 ≤ n + m}
  let B := StackOver.ofSlice F hG hS
  -- The same stack over the field.
  let Y : StackOver (Spec (CommRingCat.of k)) := ⟨B.X, B.toBase.vcomp (schemeStackMap s)⟩
  obtain ⟨M, q, hM⟩ := stableMarkingForgetfulCharts S n hG hS
  have hFib := stableMarkingConfigurationFibres S n hG hS M q hM
  -- Step 1: each forgetful chart is representable by algebraic spaces with smooth projections.
  have hSmooth : ∀ m : I, IsRepresentableWith (HoldsViaSome @Smooth) (q m) := by
    intro m
    rw [isRepresentableWith_iff]
    refine ⟨fun b => (schemeStack (M m).left).isGroupoid b, fun b => B.X.isGroupoid b, ?_⟩
    intro T t'
    let xB : B.X.toSchPseudofunctor.obj ⟨op T⟩ :=
      (t'.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let g : T ⟶ S := SliceExtension.g xB
    let x : F.obj ⟨op (Over.mk g)⟩ :=
      (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
    obtain ⟨t, ⟨ht⟩, R, hRsm, _⟩ := hFib m (Over.mk g) x
    have hη : SliceExtension.mk (F := F) g x = xB := SliceExtension.mk_eta xB
    let tHom : (schemeStack T).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
    let qmHom : (schemeStack (M m).left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q m
    let σ₀ : tHom ≅ t' :=
      (StackInGroupoids.yonedaEquiv T B.X).fullyFaithfulFunctor.preimageIso
        (ht ≪≫ eqToIso hη)
    let ρ : qmHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ qmHom := Bicategory.rightUnitor qmHom
    let σ : tHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ t' := Bicategory.rightUnitor tHom ≪≫ σ₀
    let R' : SpaceRep (q m) t' :=
      spaceRep_transport ρ σ (fun _ => Functor.FullyFaithful.id _) R
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hRsm
    refine ⟨R', (holdsViaSome_iff_exists R'.toBase).mpr ⟨π, ?_⟩⟩
    exact @SmoothOfRelativeDimension.smooth _ _ _ _ hπ
  -- Step 2: every n-pointed prestable curve over an algebraically closed field admits
  -- m extra markings (with 3 ≤ n + m) making it stable.
  have hStab : ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
      (P : PointedPrestableFamily (Spec (.of K')) n),
      ∃ (m : I) (P' : PointedPrestableFamily (Spec (.of K')) (n + m.val))
        (e : P'.total ≅ P.total),
        e.hom ≫ P.toBase = P'.toBase ∧
        (∀ i : Fin n, P'.marking (Fin.castAdd m.val i) ≫ e.hom = P.marking i) ∧
        PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K')))
          ⟨P', P'.toBase, Category.comp_id _⟩ := by
    intro K' _ _ P
    obtain ⟨m, hm, P', ⟨e⟩, hst⟩ := exists_extra_markings_stabilizing_geometric_curve K' n P
    exact ⟨⟨m, hm⟩, P',
      { hom := e.hom.hom
        inv := e.inv.hom
        hom_inv_id := congrArg PointedPrestableFamily.Hom.hom e.hom_inv_id
        inv_hom_id := congrArg PointedPrestableFamily.Hom.hom e.inv_hom_id },
      e.hom.hom_comp_toBase, e.hom.marking_comp_hom, hst⟩
  -- Step 3: The family {q m} is jointly surjective on geometric points.
  have hSurj : ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
      (x' : B.X.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩),
      ∃ (m : I) (a : Spec (.of K') ⟶ (M m).left),
        Nonempty (((q m).app ⟨op (Spec (.of K'))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (.of K') ⟶ (M m).left)) from ⟨⟨a⟩⟩) ≅
            x') := by
    intro K' _ _ xB
    let g : Spec (.of K') ⟶ S := SliceExtension.g xB
    let x : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
    let D := (markedCurveFamilies n).obj ⟨op (Spec (.of K'))⟩
    let C : MarkedCurveFamily (Spec (.of K')) n := ((ShrinkHoms.inverse D).obj x).obj.of
    obtain ⟨P, ePull, hePull, hmPull⟩ :=
      MarkedCurveFamily.geometricFiber_scheme_model C K' (𝟙 (Spec (.of K')))
    obtain ⟨m, P', eP, heP_base, heP_mark, hP'_stab⟩ := hStab K' P
    obtain ⟨t, ⟨ht⟩, R, _hRsm, _hRlfp, H, j, _hHsp, _hjOpen, ⟨𝒰m, h𝒰m⟩, k, hk_base, _hkOpen, hk_iff⟩ :=
      hFib m (Over.mk g) x
    -- Choose a section of the étale cover 𝒰m of Spec K'.
    have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      Scheme.instJointlySurjectivePrecoverage (P := @Etale)
    obtain ⟨idx, y0, -⟩ := Scheme.Cover.exists_eq 𝒰m (default : Spec (.of K'))
    have : Etale (𝒰m.f idx) := 𝒰m.map_prop idx
    have : JacobsonSpace (Over.mk g).left := inferInstanceAs (JacobsonSpace (Spec (.of K')))
    have : JacobsonSpace (𝒰m.X idx) :=
      LocallyOfFiniteType.jacobsonSpace (𝒰m.f idx)
    obtain ⟨w, -, hw⟩ :=
      nonempty_inter_closedPoints (X := 𝒰m.X idx) (Z := Set.univ) ⟨y0, trivial⟩
        isClosed_univ.isLocallyClosed
    let si : Spec (.of K') ⟶ 𝒰m.X idx := pointOfClosedPoint (𝒰m.f idx) w hw
    have hsi : si ≫ 𝒰m.f idx = 𝟙 (Spec (.of K')) := pointOfClosedPoint_comp (𝒰m.f idx) w hw
    have : Etale si := by
      have : Etale (si ≫ 𝒰m.f idx) := by rw [hsi]; infer_instance
      exact Etale.of_comp si (𝒰m.f idx)
    have : Mono si := mono_of_mono_fac hsi
    have : IsOpenImmersion si := IsOpenImmersion.of_flat_of_mono si
    obtain ⟨Pm, am, bm, hpb_a, hpb_b⟩ := h𝒰m idx
    let Q := Pm.pullback si
    let aQ : yoneda.obj Q.total ⟶ C.space.left.obj :=
      yoneda.map (Limits.pullback.fst Pm.toBase si) ≫ am
    have hpb_Q : IsPullback aQ (yoneda.map Q.toBase) C.space.hom.hom
        (𝟙 (AlgSpace.ofScheme.obj (Spec (.of K'))).obj) := by
      have h1 : IsPullback (yoneda.map (Limits.pullback.fst Pm.toBase si)) (yoneda.map Q.toBase)
          (yoneda.map Pm.toBase) (yoneda.map si) :=
        (IsPullback.of_hasPullback Pm.toBase si).map yoneda
      have h2 : IsPullback aQ (yoneda.map Q.toBase) C.space.hom.hom
          (yoneda.map si ≫ yoneda.map (𝒰m.f idx)) := h1.paste_horiz hpb_a
      have hcomp : yoneda.map si ≫ yoneda.map (𝒰m.f idx) =
          𝟙 (AlgSpace.ofScheme.obj (Spec (.of K'))).obj :=
        (yoneda.map_comp si (𝒰m.f idx)).symm.trans ((congrArg yoneda.map hsi).trans (yoneda.map_id _))
      exact hcomp ▸ h2
    have : IsIso aQ := hpb_Q.isIso_fst_of_isIso (inst := IsIso.id _)
    -- Compare P'.total with Q.total over Spec K'.
    let eC' : yoneda.obj P'.total ≅ (C.pullback (𝟙 (Spec (.of K')))).space.left.obj :=
      yoneda.mapIso eP ≪≫ ePull
    have heC'_base : eC'.hom ≫ (C.pullback (𝟙 (Spec (.of K')))).space.hom.hom =
        yoneda.map P'.toBase :=
      (Category.assoc (yoneda.map eP.hom) ePull.hom _).trans <|
        (congrArg (yoneda.map eP.hom ≫ ·) hePull).trans <|
          (yoneda.map_comp eP.hom P.toBase).symm.trans (congrArg yoneda.map heP_base)
    let pFst : (C.pullback (𝟙 (Spec (.of K')))).space.left.obj ⟶ C.space.left.obj :=
      Limits.pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (𝟙 (Spec (.of K')))).hom
    have : IsIso (AlgSpace.ofScheme.map (𝟙 (Spec (.of K')))).hom := by
      change IsIso (yoneda.map (𝟙 (Spec (.of K'))))
      rw [yoneda.map_id]; infer_instance
    have : IsIso pFst := (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
    let eP' : yoneda.obj P'.total ≅ C.space.left.obj := eC' ≪≫ asIso pFst
    let ψ : P'.total ≅ Q.total := Yoneda.fullyFaithful.preimageIso (eP' ≪≫ (asIso aQ).symm)
    have hψ_hom : yoneda.map ψ.hom ≫ aQ = eP'.hom := by
      dsimp only [ψ]
      rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
      simp [asIso_inv]
    have heP'_base : eP'.hom ≫ C.space.hom.hom = yoneda.map P'.toBase := by
      have hcond : pFst ≫ C.space.hom.hom =
          (C.pullback (𝟙 (Spec (.of K')))).space.hom.hom ≫
            (AlgSpace.ofScheme.map (𝟙 (Spec (.of K')))).hom :=
        Limits.pullback.condition
      have hid : (AlgSpace.ofScheme.map (𝟙 (Spec (.of K')))).hom =
          𝟙 (AlgSpace.ofScheme.obj (Spec (.of K'))).obj := yoneda.map_id _
      have h1 : eP'.hom ≫ C.space.hom.hom = eC'.hom ≫ (pFst ≫ C.space.hom.hom) := by
        dsimp only [eP']; rw [Iso.trans_hom, asIso_hom, Category.assoc]
      have h2 : eC'.hom ≫ (pFst ≫ C.space.hom.hom) =
          eC'.hom ≫ ((C.pullback (𝟙 (Spec (.of K')))).space.hom.hom ≫
            𝟙 (AlgSpace.ofScheme.obj (Spec (.of K'))).obj) := by
        rw [hcond, hid]
      exact h1.trans (h2.trans ((congrArg (eC'.hom ≫ ·) (Category.comp_id _)).trans heC'_base))
    have hψ_base : ψ.hom ≫ Q.toBase = P'.toBase := by
      apply yoneda.map_injective
      have h1 : aQ ≫ C.space.hom.hom = yoneda.map Q.toBase :=
        hpb_Q.w.trans (Category.comp_id _)
      exact (yoneda.map_comp ψ.hom Q.toBase).trans <|
        (congrArg (yoneda.map ψ.hom ≫ ·) h1.symm).trans <|
          (Category.assoc (yoneda.map ψ.hom) aQ C.space.hom.hom).symm.trans <|
            (congrArg (· ≫ C.space.hom.hom) hψ_hom).trans heP'_base
    -- The map φ : P'.total ⟶ Pm.total is an open immersion carrying smooth points to smooth points.
    let φ : P'.total ⟶ Pm.total := ψ.hom ≫ Limits.pullback.fst Pm.toBase si
    have hfstOpen : IsOpenImmersion (Limits.pullback.fst Pm.toBase si) :=
      MorphismProperty.pullback_fst (P := @IsOpenImmersion) Pm.toBase si ‹IsOpenImmersion si›
    have : IsOpenImmersion φ := @IsOpenImmersion.comp _ _ _ _ _ inferInstance hfstOpen
    have hφ_smooth : ∀ r : Fin m.val,
        φ (P'.marking (Fin.natAdd n r) default) ∈ Pm.toBase.smoothLocus := by
      intro r
      let Uopen : Pm.total.Opens := (P'.toBase.smoothLocus.ι ≫ φ).opensRange
      have hUsm : Smooth (Uopen.ι ≫ Pm.toBase) := by
        have hcomp : (P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase =
            (P'.toBase.smoothLocus.ι ≫ P'.toBase) ≫ si := by
          calc (P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase
              = P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ (Limits.pullback.fst Pm.toBase si ≫ Pm.toBase) :=
                (Category.assoc P'.toBase.smoothLocus.ι φ Pm.toBase).trans
                  (congrArg (P'.toBase.smoothLocus.ι ≫ ·)
                    (Category.assoc ψ.hom (Limits.pullback.fst Pm.toBase si) Pm.toBase))
            _ = P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ (Q.toBase ≫ si) :=
                congrArg (fun f => P'.toBase.smoothLocus.ι ≫ ψ.hom ≫ f)
                  (Limits.pullback.condition (f := Pm.toBase) (g := si))
            _ = (P'.toBase.smoothLocus.ι ≫ P'.toBase) ≫ si := by
                rw [← Category.assoc ψ.hom, hψ_base, Category.assoc]
        have : Smooth ((P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase) := by
          rw [hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
        have : IsOpenImmersion (P'.toBase.smoothLocus.ι ≫ φ) := IsOpenImmersion.comp _ _
        let eU := IsOpenImmersion.isoOfRangeEq (P'.toBase.smoothLocus.ι ≫ φ) Uopen.ι
          (by simp [Uopen])
        have heU : Uopen.ι ≫ Pm.toBase =
            eU.inv ≫ ((P'.toBase.smoothLocus.ι ≫ φ) ≫ Pm.toBase) := by
          rw [← Category.assoc]
          exact congrArg (· ≫ Pm.toBase)
            (IsOpenImmersion.isoOfRangeEq_inv_fac (P'.toBase.smoothLocus.ι ≫ φ) Uopen.ι
              (by simp [Uopen])).symm
        rw [heU]
        exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      have hle : Uopen ≤ Pm.toBase.smoothLocus :=
        (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus Pm.toBase Uopen).mp hUsm
      apply hle
      have hmem : P'.marking (Fin.natAdd n r) default ∈ P'.toBase.smoothLocus :=
        P'.range_marking_subset_smoothLocus (Fin.natAdd n r) ⟨default, rfl⟩
      exact ⟨⟨P'.marking (Fin.natAdd n r) default, hmem⟩, rfl⟩
    -- Lift the extra markings to H and form the tuple v : V ⟶ power.
    let V : Over (Spec (.of K')) := Over.mk (𝟙 (Spec (.of K')))
    let smoothCurve : Over (yoneda.obj (Spec (.of K'))) := Over.mk (j ≫ C.space.hom.hom)
    let factors : Fin m.val → Over (yoneda.obj (Spec (.of K'))) := fun _ => smoothCurve
    let power := ∏ᶜ factors
    let liftSm : ∀ r : Fin m.val, Spec (.of K') ⟶ (↑Pm.toBase.smoothLocus : Scheme.{u}) :=
      fun r => IsOpenImmersion.lift Pm.toBase.smoothLocus.ι (P'.marking (Fin.natAdd n r) ≫ φ)
        (by
          rintro _ ⟨t, rfl⟩
          have ht : t = default := Subsingleton.elim _ _
          subst ht
          rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
          exact hφ_smooth r)
    have hliftSm_fac : ∀ r : Fin m.val,
        liftSm r ≫ Pm.toBase.smoothLocus.ι = P'.marking (Fin.natAdd n r) ≫ φ :=
      fun r => IsOpenImmersion.lift_fac _ _ _
    have hφa : yoneda.map φ ≫ am = eP'.hom := by
      dsimp only [φ]
      rw [yoneda.map_comp ψ.hom (Limits.pullback.fst Pm.toBase si), Category.assoc]
      exact hψ_hom
    let vComp : ∀ r : Fin m.val, (Over.post yoneda).obj V ⟶ smoothCurve := fun r =>
      Over.homMk (yoneda.map (liftSm r) ≫ bm) (by
        change (yoneda.map (liftSm r) ≫ bm) ≫ j ≫ C.space.hom.hom = yoneda.map (𝟙 _)
        have h1 : (yoneda.map (liftSm r) ≫ bm) ≫ j ≫ C.space.hom.hom =
            yoneda.map (liftSm r) ≫ (bm ≫ j) ≫ C.space.hom.hom := by
          simp only [Category.assoc]
        have h2 : yoneda.map (liftSm r) ≫ (bm ≫ j) ≫ C.space.hom.hom =
            (yoneda.map (liftSm r) ≫ yoneda.map Pm.toBase.smoothLocus.ι) ≫ am ≫ C.space.hom.hom := by
          rw [hpb_b.w]; simp only [Category.assoc]
        have h3 : (yoneda.map (liftSm r) ≫ yoneda.map Pm.toBase.smoothLocus.ι) ≫ am ≫ C.space.hom.hom =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ (yoneda.map φ ≫ am) ≫ C.space.hom.hom := by
          rw [← yoneda.map_comp, hliftSm_fac r, yoneda.map_comp]; simp only [Category.assoc]
        have h4 : yoneda.map (P'.marking (Fin.natAdd n r)) ≫ (yoneda.map φ ≫ am) ≫ C.space.hom.hom =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ yoneda.map P'.toBase :=
          congrArg (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ ·)
            ((congrArg (· ≫ C.space.hom.hom) hφa).trans heP'_base)
        exact h1.trans <| h2.trans <| h3.trans <| h4.trans <|
          (yoneda.map_comp (P'.marking (Fin.natAdd n r)) P'.toBase).symm.trans
            (congrArg yoneda.map (P'.marking_comp_toBase _)))
    let v : (Over.post yoneda).obj V ⟶ power := Limits.Pi.lift vComp
    have hv_spec : ∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left := by
      rw [hk_iff V v]
      let E : MarkedCurveFamily V.left (n + m.val) := MarkedCurveFamily.ofPointed P'
      let eE : E.space ≅ (C.pullback V.hom).space :=
        Over.isoMk (ObjectProperty.isoMk _ eC') (by
          apply ObjectProperty.hom_ext
          exact heC'_base)
      refine ⟨E, eE, ?_, ?_, ?_⟩
      · -- E.IsStable
        rw [MarkedCurveFamily.isStable_def]
        intro L _ _ sL
        dsimp only
        intro Q_L eL ⟨heL_base, heL_mark⟩
        let ePB := MarkedCurveFamily.ofPointedPullbackIso sL P'
        have hhom_inv : (eL.hom ≫ ePB.inv.1.left.hom) ≫ (ePB.hom.1.left.hom ≫ eL.inv) = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc ePB.inv.1.left.hom,
            ← MarkedCurveFamily.comp_left_hom, Iso.inv_hom_id, MarkedCurveFamily.id_left_hom,
            Category.id_comp, Iso.hom_inv_id]
        have hinv_hom : (ePB.hom.1.left.hom ≫ eL.inv) ≫ (eL.hom ≫ ePB.inv.1.left.hom) = 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc eL.inv, Iso.inv_hom_id, Category.id_comp,
            ← MarkedCurveFamily.comp_left_hom, Iso.hom_inv_id, MarkedCurveFamily.id_left_hom]
        let eTot : yoneda.obj Q_L.total ≅ yoneda.obj (P'.pullback sL).total :=
          { hom := eL.hom ≫ ePB.inv.1.left.hom
            inv := ePB.hom.1.left.hom ≫ eL.inv
            hom_inv_id := hhom_inv
            inv_hom_id := hinv_hom }
        let eSch : Q_L.total ≅ (P'.pullback sL).total := Yoneda.fullyFaithful.preimageIso eTot
        have heSch_hom : yoneda.map eSch.hom = eL.hom ≫ ePB.inv.1.left.hom := by
          dsimp only [eSch]
          rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
          rfl
        have heSch_base : eSch.hom ≫ (P'.pullback sL).toBase = Q_L.toBase := by
          apply yoneda.map_injective
          rw [Functor.map_comp, heSch_hom]
          change (eL.hom ≫ ePB.inv.1.left.hom) ≫
            (MarkedCurveFamily.ofPointed (P'.pullback sL)).space.hom.hom =
            yoneda.map Q_L.toBase
          rw [Category.assoc]
          have hw : ePB.inv.1.left.hom ≫
              (MarkedCurveFamily.ofPointed (P'.pullback sL)).space.hom.hom =
              (E.pullback sL).space.hom.hom := congrArg InducedCategory.Hom.hom ePB.inv.1.w
          rw [hw, heL_base]
        have heSch_mark : ∀ i, Q_L.marking i ≫ eSch.hom = (P'.pullback sL).marking i := by
          intro i
          apply yoneda.map_injective
          rw [Functor.map_comp, heSch_hom]
          change yoneda.map (Q_L.marking i) ≫ (eL.hom ≫ ePB.inv.1.left.hom) =
            ((MarkedCurveFamily.ofPointed (P'.pullback sL)).marking i).hom
          rw [← Category.assoc, heL_mark i]
          exact congrArg InducedCategory.Hom.hom (ePB.inv.2 i)
        let eCurve : Q_L ≅ P'.pullback sL :=
          PointedPrestableFamily.isoMk eSch heSch_base heSch_mark
        have hQL_fib : (PrestableMap.const Q_L (𝟙 _) (Category.id_comp _)).IsStableFiber := by
          have hP'L : ((⟨P', P'.toBase, Category.comp_id _⟩ :
              PrestableMap (𝟙 (Spec (.of K'))) (n + m.val)).pullback sL).IsStableFiber :=
            (PrestableMap.isStableMap_iff _).mp hP'_stab L sL
          let σL : Spec (.of L) ⟶ Limits.pullback (𝟙 (Spec (.of K'))) sL :=
            Limits.pullback.lift sL (𝟙 _) (by simp)
          have hP'L_eq : (⟨P', P'.toBase, Category.comp_id _⟩ :
              PrestableMap (𝟙 (Spec (.of K'))) (n + m.val)).pullback sL =
              PrestableMap.const (P'.pullback sL) σL (Limits.pullback.lift_snd _ _ _) := by
            show PrestableMap.mk (P'.pullback sL) _ _ = PrestableMap.mk (P'.pullback sL) _ _
            congr 1
            apply Limits.pullback.hom_ext
            · change Limits.pullback.lift (Limits.pullback.fst P'.toBase sL ≫ P'.toBase)
                  (Limits.pullback.snd P'.toBase sL) _ ≫ Limits.pullback.fst (𝟙 (Spec (.of K'))) sL =
                (Limits.pullback.snd P'.toBase sL ≫ σL) ≫ Limits.pullback.fst (𝟙 (Spec (.of K'))) sL
              rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
              exact Limits.pullback.condition (f := P'.toBase) (g := sL)
            · change Limits.pullback.lift (Limits.pullback.fst P'.toBase sL ≫ P'.toBase)
                  (Limits.pullback.snd P'.toBase sL) _ ≫ Limits.pullback.snd (𝟙 (Spec (.of K'))) sL =
                (Limits.pullback.snd P'.toBase sL ≫ σL) ≫ Limits.pullback.snd (𝟙 (Spec (.of K'))) sL
              rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
          rw [hP'L_eq, PrestableMap.isStableFiber_const_iff] at hP'L
          have hIsoMap : PrestableMap.const Q_L (𝟙 _) (Category.id_comp _) ≅
              PrestableMap.const (P'.pullback sL) (𝟙 _) (Category.id_comp _) :=
            PrestableMap.isoMk eCurve (by
              simp only [PrestableMap.const_map, Category.comp_id]
              exact eCurve.hom.hom_comp_toBase)
          rw [PrestableMap.isStableFiber_iff_of_iso hIsoMap, PrestableMap.isStableFiber_const_iff]
          exact hP'L
        rw [PrestableMap.isStableMap_iff]
        intro Ω _ _ u
        let : Algebra L Ω := (Spec.preimage u).hom.toAlgebra
        have hu : u = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
          have hhom : CommRingCat.ofHom (algebraMap L Ω) = Spec.preimage u := by
            ext y; rfl
          rw [hhom, Spec.map_preimage]
        rw [hu, PrestableMap.isStableFiber_pullback_iff]
        have hconstQ : (⟨Q_L, Q_L.toBase, Category.comp_id _⟩ :
            PrestableMap (𝟙 (Spec (.of L))) (n + m.val)) =
            PrestableMap.const Q_L (𝟙 _) (Category.id_comp _) := by
          cases Q_L; simp [PrestableMap.const]
        rw [hconstQ]
        exact hQL_fib
      · intro i
        apply ObjectProperty.hom_ext
        change yoneda.map (P'.marking (Fin.castAdd m.val i)) ≫ eC'.hom =
          ((C.pullback (𝟙 (Spec (.of K')))).marking i).hom
        dsimp only [eC']
        rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
          ← yoneda.map_comp (P'.marking (Fin.castAdd m.val i)) eP.hom,
          heP_mark i, hmPull i]
      · intro r
        change (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
          v.left ≫ (Pi.π factors r).left ≫ j
        have h1 : (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eP'.hom := by
          change (yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom) ≫ pFst =
            yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eC'.hom ≫ (asIso pFst).hom
          rw [asIso_hom, Category.assoc]
        rw [h1]
        have hvpi : v.left ≫ (Pi.π factors r).left = (vComp r).left :=
          congrArg CommaMorphism.left (Limits.Pi.lift_comp_π vComp r)
        rw [← Category.assoc v.left, hvpi]
        change yoneda.map (P'.marking (Fin.natAdd n r)) ≫ eP'.hom =
          (yoneda.map (liftSm r) ≫ bm) ≫ j
        rw [Category.assoc, hpb_b.w, ← Category.assoc,
          ← yoneda.map_comp (liftSm r) Pm.toBase.smoothLocus.ι, hliftSm_fac r,
          yoneda.map_comp (P'.marking (Fin.natAdd n r)) φ, Category.assoc, hφa]
    obtain ⟨z, hz⟩ := hv_spec
    have hzBase : z ≫ R.toBase = yoneda.map (𝟙 (Spec (.of K'))) := by
      have hcomp : z ≫ k ≫ power.hom = z ≫ R.toBase := congrArg (z ≫ ·) hk_base
      rw [← hcomp]
      change z ≫ k ≫ power.hom = yoneda.map (𝟙 (Spec (.of K')))
      rw [← Category.assoc z k power.hom, hz]
      exact v.w
    let zPt : R.space.obj (op (Spec (.of K'))) := yonedaEquiv z
    let c := (R.equiv (op (Spec (.of K')))).obj ⟨⟨zPt⟩⟩
    let a : Spec (.of K') ⟶ (M m).left := c.fst.down.as
    have hcsnd : c.snd =
        (show ULift.{u + 1} (Discrete (Spec (.of K') ⟶ Spec (.of K'))) from ⟨⟨𝟙 _⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (op (Spec (.of K')))).injective ?_
      have h1 : R.toBase.app (op (Spec (.of K'))) zPt =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (.of K')))
            (op (Spec (.of K'))) c.snd :=
        SpaceRep.toBase_app R (op (Spec (.of K'))) zPt
      rw [← h1]
      have h2 : R.toBase.app (op (Spec (.of K'))) zPt = yonedaEquiv (z ≫ R.toBase) := by
        rw [yonedaEquiv_comp]; rfl
      rw [h2, hzBase]
      exact (yonedaEquiv_yoneda_map (𝟙 _)).trans rfl
    refine ⟨m, a, ⟨?_⟩⟩
    exact c.iso ≪≫ ((t.app ⟨op (Spec (.of K'))⟩).toFunctor.mapIso (eqToIso hcsnd)) ≪≫
      ht ≪≫ eqToIso (SliceExtension.mk_eta xB)
  -- The local finite type part: the charts are locally of finite presentation.
  have hLFT : (∀ i : I, LocallyOfFiniteType (Y.str (((q i).app ⟨op (M i).left⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((M i).left ⟶ (M i).left)) from ⟨⟨𝟙 _⟩⟩)))) ∨
        ∀ A : SmoothAtlas B.X.toSchPseudofunctor, LocallyOfFiniteType (Y.atlasStr A) := by
    refine Or.inl fun m => ?_
    have hchart : B.str (((q m).app ⟨op (M m).left⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 (M m).left⟩⟩)) =
        (M m).hom := by
      have h := congrArg (fun ψ : yoneda.obj (M m).left ⟶ yoneda.obj S =>
        ψ.app (op (M m).left) (𝟙 _)) ((hM m).2.1)
      exact ((homOfStrongTrans_app ((q m).vcomp B.toBase) (op (M m).left) (𝟙 _)).symm.trans h).trans
        (Category.id_comp (M m).hom)
    have := (hM m).1
    have hs : Smooth s := SmoothOfRelativeDimension.smooth d s
    have h : LocallyOfFiniteType ((M m).hom ≫ s) := inferInstance
    rw [← hchart] at h
    exact h
  -- Lift the geometric point through the chart family.
  let T' : Scheme.{u} := Spec (CommRingCat.of x.K)
  let xObj : B.X.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (x.point.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)
  obtain ⟨m0, amap, ⟨φ⟩⟩ := hSurj x.K xObj
  -- Transport the fibre representation at the lifted chart-map to x.point.
  let g : T' ⟶ S := SliceExtension.g xObj
  let x' : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq xObj).symm ▸ xObj.1.fiber
  obtain ⟨t, ⟨ht⟩, R, hRsm, -⟩ := hFib m0 (Over.mk g) x'
  have hη : SliceExtension.mk (F := F) g x' = xObj := SliceExtension.mk_eta xObj
  let tHom : (schemeStack (Over.mk g).left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
  let σ₀ : tHom ≅ x.point :=
    (StackInGroupoids.yonedaEquiv T' B.X).fullyFaithfulFunctor.preimageIso (ht ≪≫ eqToIso hη)
  let ρ : q m0 ≫ 𝟙 B.X.toSchPseudofunctor ≅ q m0 := Bicategory.rightUnitor _
  let σ : tHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ x.point := Bicategory.rightUnitor _ ≪≫ σ₀
  let R' : SpaceRep (q m0) x.point :=
    spaceRep_transport ρ σ (fun _ => Functor.FullyFaithful.id _) R
  -- The point of the representing space, from the pullback object.
  let κ : Scheme.{u}ᵒᵖ := op T'
  let dp : CategoricalPullback ((q m0).app ⟨κ⟩).toFunctor (x.point.app ⟨κ⟩).toFunctor :=
    { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (M m0).left) κ).symm amap
      snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T')
      iso := φ }
  let ξ : R'.space.obj κ := R'.pointOf dp
  have hξ : Nonempty ((R'.equiv κ).obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := R'.space) κ).symm ξ) ≅
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (M m0).left) κ).symm amap,
        snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T'),
        iso := φ }) :=
    R'.objOf_pointOf_iso dp
  have hRsm' : HoldsViaSome (@SmoothOfRelativeDimension m0.val) R'.toBase := hRsm
  have he : HasSpaceDimensionAt R'.space (Points.mk ⟨T',
      IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩) m0.val :=
    hasSpaceDimensionAt_spec_of_smoothOfRelativeDimension m0.val R' hRsm' ξ
  -- The dimension of the chart, from the universal stable marked curve.
  obtain ⟨Uuniv, -⟩ := (hM m0).2.2
  have hsm : SmoothOfRelativeDimension (n + m0.val - 3) (M m0).hom :=
    hMS (n + m0.val) m0.property (M m0) Uuniv
  have hsm' : SmoothOfRelativeDimension (n + m0.val - 3 + d) ((M m0).hom ≫ s) := inferInstance
  have ha2 :=
    topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField ((M m0).hom ≫ s) hsm'
      (amap.base (IsLocalRing.closedPoint x.K))
  -- Conclude by the chart dimension lemma.
  obtain ⟨a, ha_tc, hHasDim⟩ :=
    hasDimensionAt_of_smooth_charts_u (Y := Y) (U := fun m => (M m).left) (q := q)
      hSmooth hSurj hLFT x m0 amap φ R' ξ hξ m0.val he
  have h1 : ((a : ℕ∞) : WithBot ℕ∞) = (((n + m0.val - 3 + d : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    ha_tc.symm.trans ha2
  have h2 : (a : ℕ∞) = ((n + m0.val - 3 + d : ℕ) : ℕ∞) := WithBot.coe_injective h1
  have hcast : a = n + m0.val - 3 + d := ENat.natCast_inj.mp h2
  have h3 := m0.property
  rw [hcast] at hHasDim
  have heq : (((n + m0.val - 3 + d : ℕ) : ℤ) - (m0.val : ℤ)) = (n : ℤ) - 3 + d := by omega
  rw [heq] at hHasDim
  exact hasDimensionAt_of_comp_base B s x _ hHasDim

/-- The genus-zero prestable `n`-marked curve stack over an algebraically closed field has
dimension `n - 3` at every geometric point, provided every universal stable genus-zero
`r`-marked curve over a scheme `M` over `Spec K` is smooth of relative dimension `r - 3`. -/
@[blueprint "HodgeAtoms.Stack.prestableCurveStack_relativeDimension_of_smooth"]
theorem prestableCurveStack_relativeDimension_of_smooth (n : ℕ) (K : Type u) [Field K]
    [IsAlgClosed K]
    (hG : ∀ T : (Over (Spec (CommRingCat.of K)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack n (Spec (CommRingCat.of K))).obj ⟨T⟩))
    (hS : (prestableCurveStack n (Spec (CommRingCat.of K))).IsStack
      (Scheme.fppfTopology.over (Spec (CommRingCat.of K))))
    (x : GeometricPoint
      (StackOver.ofSlice (prestableCurveStack n (Spec (CommRingCat.of K))) hG hS).X)
    (hMS : ∀ (r : ℕ), 3 ≤ r → ∀ (M : Over (Spec (CommRingCat.of K))),
      universalStableMarkedCurve M r → SmoothOfRelativeDimension (r - 3) M.hom) :
    HasDimensionAt (StackOver.ofSlice (prestableCurveStack n (Spec (CommRingCat.of K))) hG hS) x
      ((n : ℤ) - 3) := by
  have h : SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of K))) := inferInstance
  have h' := prestableCurveStack_hasDimensionAt_of_smooth_base (d := 0) n
    (𝟙 (Spec (CommRingCat.of K))) hG hS x hMS
  rwa [Nat.cast_zero, add_zero] at h'

end HodgeAtoms.Stack
