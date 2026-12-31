module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.test_fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.projection_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section
open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- **Every prestable curve has a point after a flat surjective base change along
the universal curve.** For the canonical slice projection data `(iB, iC, q)` with
`q` intertwining the inclusions with the universal-curve projection, every point of
the canonical prestable stack over `V` pulls back along some flat surjective
`π : V' → V` to a point isomorphic to one in the image of `q`. -/
theorem exists_flat_surjective_point_of_prestable {n : ℕ}
    {q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ)))}
    {iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ))))}
    {iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))}
    (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (hiC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB)
    {hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩)}
    {hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩)}
    {hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))} :
    ∀ (V : Scheme.{0})
      (y : (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG
        hBS).X.toSchPseudofunctor.obj (.mk (op V))),
      ∃ (V' : Scheme.{0}) (π : V' ⟶ V) (_ : Flat π) (_ : Surjective π)
        (z : (StackOver.ofSlice ((universalPrestableCurve.{0} n).over
          (Spec (.of ℂ))) hCG hCS).X.toSchPseudofunctor.obj (.mk (op V'))),
        Nonempty ((q.app (.mk (op V'))).toFunctor.obj z ≅
          ((StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG
            hBS).X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y) := by
  intro V y
  -- Unpack `y` as a prestable family `x0` over `(V, g)`.
  obtain ⟨g, x0, hy⟩ : ∃ (g : V ⟶ Spec (.of ℂ))
      (x0 : (prestableCurveStack n (Spec (.of ℂ))).obj ⟨op (Over.mk g)⟩),
      (inclFibre (F := prestableCurveStack n (Spec (.of ℂ))) V g).obj x0 = y :=
    ⟨SliceExtension.g y, (SliceExtension.base_eq y).symm ▸ y.1.fiber,
      SliceExtension.mk_eta y⟩
  -- The test family map `t : h_V ⟶ markedCurveStack` attached to `x0`.
  set t : (schemeStack V).toSchPseudofunctor.StrongTrans (markedCurveStack n) :=
    (Pseudofunctor.yonedaEquiv (markedCurveStack n) V).inverse.obj x0 with ht
  set xf := (t.app ⟨op V⟩).toFunctor.obj
    (show ULift.{1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) with hxf
  set C := MarkedCurveSections.familyOf xf with hC
  -- The representing algebraic space of the universal-curve pullback at `x0`.
  obtain ⟨R, e, he, -, hflat, -, -⟩ := (universalPrestableCurve.{0} n).fibres V t
  obtain ⟨πp, hflatπ⟩ := hflat
  set π : πp.U ⟶ V := yoneda.preimage (πp.a ≫ R.toBase) with hπ
  -- `π` is surjective: every point of `V` has a point of the family over it
  -- (étale-locally a TauCeti pointed prestable family, whose total map is surjective),
  -- hence a point of `R.space`, hence a point of the atlas scheme.
  have hsurj : Surjective π := by
    refine ⟨fun v => ?_⟩
    obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
    haveI : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      inferInstanceAs (Scheme.JointlySurjective (Scheme.precoverage @Etale))
    obtain ⟨i, x, hx⟩ := 𝒰.exists_eq v
    obtain ⟨P, ei, hei, -⟩ := h𝒰 i
    haveI := P.prestableFamily
    haveI : Surjective P.toBase := inferInstance
    obtain ⟨tt, htt⟩ := (inferInstance : Surjective P.toBase).surj x
    set pb : Points (pullback C.space.hom.hom (yoneda.map (𝒰.f i))) :=
      Points.map ei.inv (schemePoint P.total tt) with hpb
    have hpC : Points.map C.space.hom.hom
        (Points.map (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))) pb)
        = schemePoint V v := by
      have e1 : Points.map C.space.hom.hom
            (Points.map (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))) pb)
          = Points.map (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))
              ≫ C.space.hom.hom) pb :=
        (pointsMap_comp _ _ _).symm
      have e2 : Points.map (yoneda.map (𝒰.f i))
            (Points.map (pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i))) pb)
          = Points.map (pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i))
              ≫ yoneda.map (𝒰.f i)) pb :=
        (pointsMap_comp _ _ _).symm
      have step : Points.map ei.hom (Points.map ei.inv (schemePoint P.total tt))
          = schemePoint P.total tt := by
        rw [← pointsMap_comp, Iso.inv_hom_id, pointsMap_id]
      calc Points.map C.space.hom.hom
            (Points.map (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))) pb)
          = Points.map (yoneda.map (𝒰.f i))
              (Points.map (pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i))) pb) := by
            rw [e1, e2, pullback.condition]
        _ = Points.map (yoneda.map (𝒰.f i))
              (Points.map (yoneda.map P.toBase) (schemePoint P.total tt)) := by
            congr 1
            rw [← hei, hpb, pointsMap_comp, step]
        _ = schemePoint V v := by
            rw [schemePoint_map, htt, schemePoint_map, hx]
    have hpoint : ∃ p : Points R.space, Points.map R.toBase p = schemePoint V v :=
      ⟨Points.map e.hom (Points.map (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))) pb), by
        rw [← pointsMap_comp, he]; exact hpC⟩
    obtain ⟨p, hp⟩ := hpoint
    obtain ⟨u, hu⟩ := etaleAtlas_points_surjective πp.a πp.isEtaleAtlas p
    have hu' : Points.map πp.a (schemePoint πp.U u) = p := hu
    refine ⟨u, schemePoint_injective V ?_⟩
    calc schemePoint V (π u)
        = Points.map (yoneda.map π) (schemePoint πp.U u) := (schemePoint_map π u).symm
      _ = Points.map R.toBase (Points.map πp.a (schemePoint πp.U u)) := by
          rw [← pointsMap_comp]
          congr 1
          rw [hπ]
          exact Functor.map_preimage yoneda _
      _ = schemePoint V v := by rw [hu', hp]
  -- The universal point over the atlas scheme.
  set pt : R.space.obj (op πp.U) := yonedaEquiv πp.a with hpt
  have hπeq : π = yonedaEquiv (πp.a ≫ R.toBase) := by
    rw [hπ]
    apply yoneda.map_injective
    rw [Functor.map_preimage]
    ext Z g
    exact (map_yonedaEquiv (πp.a ≫ R.toBase) g).symm
  have hπpt : R.toBase.app (op πp.U) pt = π := by
    rw [hpt, hπeq, ← yonedaEquiv_comp]
  set pb := R.objOf pt
  have hsnd : pb.snd = schemePt π := by
    show (R.objOf pt).snd = schemePt π
    rw [SpaceRep.objOf_snd, hπpt]
  set w := pb.fst
  have htapp : (t.app ⟨op πp.U⟩).toFunctor.obj (schemePt π)
      = ((markedCurveStack n).map π.op.toLoc).toFunctor.obj x0 := by
    have h := Pseudofunctor.yonedaPullbackApp_toFunctor_obj (markedCurveStack n) V x0
      ⟨op πp.U⟩ (schemePt π)
    rw [objEquiv_schemePt] at h
    exact h
  have hwiso : ((universalPrestableCurve.{0} n).data.projection.app ⟨op πp.U⟩).toFunctor.obj w
      ≅ ((markedCurveStack n).map π.op.toLoc).toFunctor.obj x0 :=
    pb.iso ≪≫ eqToIso (congrArg _ hsnd) ≪≫ eqToIso htapp
  have step_iq : (q.app (.mk (op πp.U))).toFunctor.obj
        ((iC.app ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj w)
      ≅ (iB.app ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj
        ((((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app
          ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj w) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq ⟨op (Over.mk (π ≫ g))⟩)).app w
  refine ⟨πp.U, π, hflatπ, hsurj,
    (inclFibre (F := ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) πp.U
      (π ≫ g)).obj w, ⟨?_⟩⟩
  -- Transport along `iq` and the slice inclusions.
  have hiBapp : ∀ (x : (prestableCurveStack n (Spec (.of ℂ))).obj
        ⟨op (Over.mk (π ≫ g))⟩),
      (iB.app ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj x
        = (inclFibre (F := prestableCurveStack n (Spec (.of ℂ))) πp.U (π ≫ g)).obj x :=
    fun x => Functor.congr_obj (hiB.1 (Over.mk (π ≫ g))) x
  have hiCapp : (iC.app ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj w
      = (inclFibre (F := ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))
          πp.U (π ≫ g)).obj w :=
    Functor.congr_obj (hiC.1 (Over.mk (π ≫ g))) w
  have hproj : (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app
        ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj w
      ≅ ((prestableCurveStack n (Spec (.of ℂ))).map
          (Over.homMk π rfl : Over.mk (π ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x0 :=
    hwiso
  exact eqToIso (congrArg (fun z => (q.app (.mk (op πp.U))).toFunctor.obj z) hiCapp.symm)
    ≪≫ step_iq
    ≪≫ Functor.mapIso _ hproj
    ≪≫ eqToIso (show (iB.app ⟨op (Over.mk (π ≫ g))⟩).toFunctor.obj
          (((prestableCurveStack n (Spec (.of ℂ))).map
            (Over.homMk π rfl : Over.mk (π ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x0)
        = ((sliceExtension (prestableCurveStack n (Spec (.of ℂ)))).map
            π.op.toLoc).toFunctor.obj
            ((inclFibre (F := prestableCurveStack n (Spec (.of ℂ))) V g).obj x0) by
          rw [hiBapp, inclFibre_pull_eq])
    ≪≫ eqToIso (congrArg (fun z => ((sliceExtension
          (prestableCurveStack n (Spec (.of ℂ)))).map π.op.toLoc).toFunctor.obj z) hy)

end HodgeAtoms.Stack
