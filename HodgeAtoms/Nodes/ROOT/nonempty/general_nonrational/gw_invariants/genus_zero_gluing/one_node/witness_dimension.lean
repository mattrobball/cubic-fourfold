module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.quotient_chart_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The cone of an obstruction theory on a nonempty stack has dimension at least zero: it contains the
zero section of the presenting bundle. -/
theorem BehrendFantechiConeWitness.dimension_nonneg {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {hX : IsSeparatedDMFiniteType X}
    {hB : SmoothAlgebraicStackOfDimension B b} {p : StackOver.Hom X B}
    {E : RelativePerfectObstructionTheory p.left hX.1 hB.1} {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀) (hne : Nonempty (GeometricPoint X.X)) :
    0 ≤ b + (r₀ : ℤ) := by
  obtain ⟨x⟩ := hne
  have hatlasStr : ∀ (𝒳 : StackOver (Spec (CommRingCat.of K)))
      (h𝒳 : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor),
      LocallyOfFiniteType (𝒳.atlasStr A) := by
    intro 𝒳 h𝒳 A
    obtain ⟨_, A₀, -, hA₀_lft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff 𝒳).mp h𝒳
    obtain ⟨R, π, hv_sm, hv_surj⟩ :=
      SmoothAtlas.atlasPullback_smooth_surj_etale_presentation 𝒳.X A₀ A.map
    let v : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toBase)
    let w : π.U ⟶ A₀.U := yoneda.preimage (π.a ≫ R.toSource)
    have hv : yoneda.map v = π.a ≫ R.toBase := yoneda.map_preimage _
    have hw : yoneda.map w = π.a ≫ R.toSource := yoneda.map_preimage _
    have hw_sm : Smooth w :=
      (holdsViaEvery_iff_forall R.toSource).mp
        ((holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
          R.isAlgebraicSpace R.toSource).mp
          (holdsViaSome_smooth_toSource R (schemeStack A₀.U).isGroupoid A.isSmooth)) π
    let xx := π.a.app (op π.U) (𝟙 π.U)
    let d := (R.equiv (op π.U)).obj
      (show ULift.{1} (Discrete (R.space.obj (op π.U))) from ⟨⟨xx⟩⟩)
    have hb : d.snd = (show ULift.{1} (Discrete (π.U ⟶ A.U)) from ⟨⟨v⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op π.U)).injective ?_
      exact (congrArg (fun (φ : yoneda.obj π.U ⟶ yoneda.obj A.U) =>
        φ.app (op π.U) (𝟙 π.U)) hv).symm.trans (Category.id_comp v)
    have hs : d.fst = (show ULift.{1} (Discrete (π.U ⟶ A₀.U)) from ⟨⟨w⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A₀.U) (op π.U)).injective ?_
      exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj A₀.U =>
        n.app (op π.U) (𝟙 π.U)) hw).symm.trans (Category.id_comp w)
    have e : (A₀.map.app ⟨op π.U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (π.U ⟶ A₀.U)) from ⟨⟨w⟩⟩) ≅
      (A.map.app ⟨op π.U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (π.U ⟶ A.U)) from ⟨⟨v⟩⟩) :=
      (eqToIso (congrArg (A₀.map.app ⟨op π.U⟩).toFunctor.obj hs)).symm ≪≫ d.iso ≪≫
        eqToIso (congrArg (A.map.app ⟨op π.U⟩).toFunctor.obj hb)
    have hcomp : w ≫ 𝒳.atlasStr A₀ = v ≫ 𝒳.atlasStr A :=
      (StacksBridge.str_atlasMap 𝒳 A₀ π.U w).symm.trans
        ((StacksBridge.str_eq_of_hom 𝒳 e.hom).trans (StacksBridge.str_atlasMap 𝒳 A π.U v))
    have : Smooth v := hv_sm
    have : Surjective v := hv_surj
    have : Smooth w := hw_sm
    have : LocallyOfFiniteType (𝒳.atlasStr A₀) := hA₀_lft
    have : LocallyOfFiniteType (v ≫ 𝒳.atlasStr A) :=
      hcomp ▸ (inferInstance : LocallyOfFiniteType (w ≫ 𝒳.atlasStr A₀))
    exact Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_of_fppf v (𝒳.atlasStr A)
  -- abbreviations
  let Z := W.presentation.cone.subcone.inverseImage W.presentation.quotient.left
  haveI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  let C₁ : StackOver (Spec (CommRingCat.of K)) := Z.toStackOver W.presentation.bundle
  -- Step A: a geometric point of C₁
  have hy : Nonempty (GeometricPoint C₁.X) := by
    let T₀ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of x.K))⟩
    have hxobj : X.X.toSchPseudofunctor.obj T₀ :=
      (x.point.app T₀).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
          (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _))
    have ha0 := W.presentation.cone.contains_zero T₀ hxobj
    obtain ⟨w, ⟨φw⟩⟩ := W.exists_bundle_point (L := x.K)
      ((W.presentation.cone.contractionAction.zeroSection.app T₀).toFunctor.obj hxobj)
    have hcast : ∀ {Bdl : StackOver (Spec (CommRingCat.of K))}
        (h : W.presentation.bundle = Bdl)
        (q : StackOver.Hom Bdl W.presentation.ambient)
        (hq : q = h ▸ W.presentation.quotient)
        (w₀ : Bdl.X.toSchPseudofunctor.obj T₀)
        (w₁ : W.presentation.bundle.X.toSchPseudofunctor.obj T₀)
        (hw₁ : w₁ = h ▸ w₀),
        (q.left.app T₀).toFunctor.obj w₀ =
          (W.presentation.quotient.left.app T₀).toFunctor.obj w₁ := by
      intro Bdl h q hq w₀ w₁ hw₁
      subst hq
      subst hw₁
      cases h
      rfl
    let hw' : W.presentation.bundle.X.toSchPseudofunctor.obj T₀ :=
      W.bundleEq ▸ w
    have heq : ((W.bundleEq ▸ W.presentation.quotient).left.app T₀).toFunctor.obj w =
        (W.presentation.quotient.left.app T₀).toFunctor.obj hw' :=
      hcast W.bundleEq (W.bundleEq ▸ W.presentation.quotient) rfl w hw' rfl
    have hprop : Z.objects.prop T₀ hw' := by
      erw [ClosedSubstack.mem_inverseImage_iff]
      haveI := W.presentation.cone.subcone.isClosedUnderIsomorphisms
      haveI := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := W.presentation.cone.subcone.objects) T₀
      exact (W.presentation.cone.subcone.objects.prop T₀).prop_of_iso
        (φw.symm ≪≫ eqToIso heq) ha0
    refine ⟨{ K := x.K, point := ?_ }⟩
    exact (Pseudofunctor.yonedaEquiv.{1} Z.toStack.toSchPseudofunctor
      (Spec (CommRingCat.of x.K))).inverse.obj ⟨hw', hprop⟩
  obtain ⟨y⟩ := hy
  -- Step B: etale atlas of C₁ from bundle etale atlas
  obtain ⟨Vb, pb, hpb_et, hpb_surj⟩ := W.presentation.bundleDM.1.exists_etale_atlas
  obtain ⟨Uc, j, bb, hj_closed, hj_eq, hbb_et, hbb_surj⟩ :=
    Z.exists_etale_atlas_of_atlas pb hpb_et hpb_surj
  have hC₁alg : IsAlgebraicStack C₁.X := by
    have hclosed : IsRepresentableWith
        (fun {_} {_} q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
        Z.objects.ι := Z.isClosedImmersion
    refine isAlgebraicStack_of_representable Z.objects.ι ?_ W.presentation.bundleDM.1.isAlgebraicStack
    refine ⟨hclosed.1, hclosed.2.1, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hclosed.2.2 T t
    exact ⟨R, trivial⟩
  -- structure map of Uc
  let Ab : SmoothAtlas W.presentation.bundle.X.toSchPseudofunctor :=
    ⟨Vb, pb, isRepresentableWith_smooth_of_etale hpb_et, hpb_surj⟩
  let fb : Vb ⟶ Spec (CommRingCat.of K) := W.presentation.bundle.atlasStr Ab
  have hfb_lft : LocallyOfFiniteType fb :=
    hatlasStr W.presentation.bundle W.presentation.bundleDM.2.2 Ab
  let fC : Uc ⟶ Spec (CommRingCat.of K) := j ≫ fb
  haveI : AlgebraicGeometry.IsClosedImmersion j := hj_closed
  have hfC_lft : LocallyOfFiniteType fC := by
    haveI := hfb_lft
    infer_instance
  have hwC : bb.vcomp C₁.toBase = schemeStackMap fC := by
    have e1 : bb.vcomp C₁.toBase =
        (bb.vcomp (Z.inclusionOver W.presentation.bundle).left).vcomp
          W.presentation.bundle.toBase :=
      (strongTrans_vcomp_assoc bb _ _).symm
    calc bb.vcomp C₁.toBase
        = (bb.vcomp (Z.inclusionOver W.presentation.bundle).left).vcomp
            W.presentation.bundle.toBase := e1
      _ = ((schemeStackMap j).vcomp pb).vcomp W.presentation.bundle.toBase :=
            congrArg (fun f => f.vcomp W.presentation.bundle.toBase) hj_eq.symm
      _ = (schemeStackMap j).vcomp (pb.vcomp W.presentation.bundle.toBase) :=
            strongTrans_vcomp_assoc _ _ _
      _ = (schemeStackMap j).vcomp (schemeStackMap fb) :=
            congrArg _ (vcomp_eq_schemeStackMap_atlasStr Ab)
      _ = schemeStackMap fC := (schemeStackMap_comp_eq j fb).symm
  let pC : StackOver.Hom ⟨schemeStack Uc, schemeStackMap fC⟩ C₁ := Over.homMk bb hwC
  -- lift y to Uc
  obtain ⟨ι, ⟨φι⟩⟩ := SmoothAtlas.lift_geometricPoint
    (F := C₁.X.toSchPseudofunctor) ⟨Uc, bb, isRepresentableWith_smooth_of_etale hbb_et, hbb_surj⟩ y.K
    ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of y.K)))
        (op (Spec (CommRingCat.of y.K)))).symm (𝟙 _)))
  have hobj : (show ULift.{1} (Discrete (Spec (CommRingCat.of y.K) ⟶ Uc)) from ⟨⟨ι⟩⟩) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Uc)
        (op (Spec (CommRingCat.of y.K)))).symm ι := by
    apply ULift.ext
    apply Discrete.ext
    rfl
  have φ : (pC.left.app (.mk (op (Spec (CommRingCat.of y.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Uc)
          (op (Spec (CommRingCat.of y.K)))).symm ι) ≅
      (y.point.app (.mk (op (Spec (CommRingCat.of y.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of y.K)))
          (op (Spec (CommRingCat.of y.K)))).symm (𝟙 _)) :=
    (eqToIso (congrArg ((bb.app (.mk (op (Spec (CommRingCat.of y.K))))).toFunctor.obj)
      hobj.symm)) ≪≫ φι
  obtain ⟨n, -, hn⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas C₁ hC₁alg
    (Over.mk fC) pC hfC_lft hbb_et hbb_surj y (W.coneDimension y) ι φ
  rw [hn]
  exact Int.natCast_nonneg n

end HodgeAtoms.Stack
