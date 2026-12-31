module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affineEtaleChartFamily
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.etale_chart_lft
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.NoetherNormalization

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism from a Deligne–Mumford stack to an algebraic stack whose base changes to schemes
are locally of finite type admits a jointly surjective family of relative cone embedding charts. -/
@[blueprint "dm_to_artin_relative_cone_embedding_charts"]
theorem dmToArtin_relativeConeEmbeddingCharts
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S)
    (hLft : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) S),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ :
          StackOver T)) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
  intro T t x
  -- an étale chart `uu i` of `X` through the point, with a field point `a0` over `x`
  obtain ⟨ι, Ui, uu, -, huEt, hjoint⟩ := HodgeAtoms.exists_jointAffineEtaleCharts hX
  obtain ⟨i, sp0, y0, hy0⟩ := hjoint T t x
  obtain ⟨a0, ha0⟩ := Points.exists_rep y0
  obtain ⟨s0⟩ := (isSpecOfField_subsingleton a0.isSpecOfField).2
  let c0 := sp0.objOf a0.x
  let k0 : a0.S ⟶ Ui i := pt (yoneda.obj (Ui i)) c0.fst
  let τ0 : a0.S ⟶ T := sp0.toBase.app (op a0.S) a0.x
  have hτ0 : c0.snd = ULift.up (Discrete.mk τ0) := by
    have h := SpaceRep.toBase_app sp0 (op a0.S) a0.x
    exact congrArg (fun k : a0.S ⟶ T => ULift.up (Discrete.mk k)) h.symm
  -- an étale neighbourhood of `k0 s0` on which `uu i ≫ p` lifts to a smooth atlas of `S`
  obtain ⟨A⟩ := hS.nonempty_smoothAtlas
  obtain ⟨Wfam, hWfam, sfam, hetfam, hhitfam, -, -, hisofam⟩ :=
    A.etaleLocalAtlasLiftEta S ((uu i).vcomp p)
  let W : Scheme.{u} := Wfam (k0 s0)
  let e : W ⟶ Ui i := hWfam (k0 s0)
  let g : W ⟶ A.U := sfam (k0 s0)
  have : Etale e := hetfam (k0 s0)
  obtain ⟨ept, hept⟩ := hhitfam (k0 s0)
  obtain ⟨hisoEg⟩ := hisofam (k0 s0)
  have hmap : ∀ {V' V : Scheme.{u}} (φ : V' ⟶ V) (K : Scheme.{u}) (k : K ⟶ V'),
      ((HodgeAtoms.schemeStackMap φ).app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk k)) =
        ULift.up (Discrete.mk (k ≫ φ)) := by
    intro V' V φ K k
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  have hm : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap e).vcomp (uu i)) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp e (uu i) (huEt i)
  let sg : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap g
  let se : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack (Ui i)).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap e
  let su : (schemeStack (Ui i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor := uu i
  let pp : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor := p
  let am : (schemeStack A.U).toSchPseudofunctor ⟶ S.toSchPseudofunctor := A.map
  let iso : sg ≫ am ≅ se ≫ (su ≫ pp) := hisoEg
  have hg : LocallyOfFiniteType g := by
    refine locallyOfFiniteType_of_etale_atlas_lift p A (hLft A.U A.map)
      ((HodgeAtoms.schemeStackMap e).vcomp (uu i)) hm g (fun K k => ?_)
    let ev : (am.app ⟨op K⟩).toFunctor.obj
          ((sg.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk k))) ≅
        (pp.app ⟨op K⟩).toFunctor.obj ((su.app ⟨op K⟩).toFunctor.obj
          ((se.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk k)))) :=
      { hom := (iso.hom.as.app ⟨op K⟩).toNatTrans.app (ULift.up (Discrete.mk k))
        inv := (iso.inv.as.app ⟨op K⟩).toNatTrans.app (ULift.up (Discrete.mk k))
        hom_inv_id := congrArg (fun Γ => (Γ.as.app ⟨op K⟩).toNatTrans.app
          (ULift.up (Discrete.mk k))) iso.hom_inv_id
        inv_hom_id := congrArg (fun Γ => (Γ.as.app ⟨op K⟩).toNatTrans.app
          (ULift.up (Discrete.mk k))) iso.inv_hom_id }
    exact ⟨(am.app ⟨op K⟩).toFunctor.mapIso (eqToIso (hmap g K k).symm) ≪≫ ev⟩
  -- a closed embedding of an affine neighbourhood into a scheme smooth over the atlas
  obtain ⟨V0o, hV0aff, hV0mem, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := A.U) (x := g ept) (U := ⊤) (by simp)
  obtain ⟨Uo, hUomem, hUV, D, j, gg, hjclosed, hgsmoothdim, hjg⟩ :=
    Stacks.AlgebraicGeometry.exists_closedImmersion_smoothFactorization
      g ept ⟨V0o, hV0aff⟩ hV0mem _ rfl
  have : Smooth gg := hgsmoothdim.smooth
  let ιU : Uo.val.toScheme ⟶ W := Uo.val.ι
  have : Etale ιU := inferInstanceAs (Etale Uo.val.ι)
  let upt : Uo.val.toScheme := ⟨ept, hUomem⟩
  have hφupt : (ιU ≫ e) upt = k0 s0 := hept
  have hsm : ∀ {P' P : Scheme.{u}} (q : P' ⟶ P) [Smooth q],
      IsRepresentableWith (HoldsViaSome @Smooth) (HodgeAtoms.schemeStackMap q) := by
    intro P' P q hq
    rw [HodgeAtoms.schemeStackMap_def]
    exact schemeMap_isRepresentableWith q hq
  have hj : j ≫ gg ≫ V0o.ι = ιU ≫ g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V0o.ι) hjg).trans
      (Scheme.Hom.resLE_comp_ι g hUV))
  let cchart : RelativeConeEmbeddingChart p :=
    { U := Uo.val.toScheme
      toSource := (HodgeAtoms.schemeStackMap (ιU ≫ e)).vcomp (uu i)
      etale := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact isRepresentableWith_etale_ofPresheafHom_vcomp (ιU ≫ e) (uu i) (huEt i)
      P := D
      toTarget := (HodgeAtoms.schemeStackMap gg).vcomp
        ((HodgeAtoms.schemeStackMap V0o.ι).vcomp A.map)
      smooth := compositionRepresentableSmooth _ _ (hsm gg)
        (compositionRepresentableSmooth _ _ (hsm V0o.ι) A.isSmooth)
      i := j
      isClosedImmersion := hjclosed
      overTarget := by
        let sj : (schemeStack Uo.val.toScheme).toSchPseudofunctor ⟶
            (schemeStack D).toSchPseudofunctor := HodgeAtoms.schemeStackMap j
        let sgg : (schemeStack D).toSchPseudofunctor ⟶
            (schemeStack V0o.toScheme).toSchPseudofunctor := HodgeAtoms.schemeStackMap gg
        let sv : (schemeStack V0o.toScheme).toSchPseudofunctor ⟶
            (schemeStack A.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap V0o.ι
        let sι : (schemeStack Uo.val.toScheme).toSchPseudofunctor ⟶
            (schemeStack W).toSchPseudofunctor := HodgeAtoms.schemeStackMap ιU
        let sφ : (schemeStack Uo.val.toScheme).toSchPseudofunctor ⟶
            (schemeStack (Ui i)).toSchPseudofunctor := HodgeAtoms.schemeStackMap (ιU ≫ e)
        have h1 : (sj ≫ sgg) ≫ sv = sι ≫ sg := by
          have a1 : HodgeAtoms.schemeStackMap (j ≫ gg ≫ V0o.ι) = (sj ≫ sgg) ≫ sv := by
            rw [← Category.assoc, schemeStackMap_comp_eq, schemeStackMap_comp_eq]
            rfl
          have a2 : HodgeAtoms.schemeStackMap (ιU ≫ g) = sι ≫ sg := schemeStackMap_comp_eq _ _
          rw [← a1, ← a2, hj]
        have h2 : sφ = sι ≫ se := schemeStackMap_comp_eq _ _
        have c : sj ≫ (sgg ≫ (sv ≫ am)) ≅ (sφ ≫ su) ≫ pp :=
          (α_ sj sgg (sv ≫ am)).symm ≪≫ (α_ (sj ≫ sgg) sv am).symm ≪≫
            whiskerRightIso (eqToIso h1) am ≪≫ α_ sι sg am ≪≫ whiskerLeftIso sι iso ≪≫
            (α_ sι se (su ≫ pp)).symm ≪≫ (α_ (sι ≫ se) su pp).symm ≪≫
            whiskerRightIso (whiskerRightIso (eqToIso h2.symm) su) pp
        exact eqToIso (by
          rw [show HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) = sj from
            (HodgeAtoms.schemeStackMap_def j).symm]
          rfl) ≪≫ c }
  -- the point of the representing space over `x`
  obtain ⟨R, -⟩ := cchart.etale.2.2 T t
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ιU ≫ e) (g := k0) upt s0 hφupt
  let K : Scheme.{u} := Spec ((Limits.pullback (ιU ≫ e) k0).residueField z)
  have hK : IsSpecOfField K := IsSpecOfField.ofSpec _ (Field.toIsField _)
  let a : K ⟶ Uo.val.toScheme :=
    (Limits.pullback (ιU ≫ e) k0).fromSpecResidueField z ≫ Limits.pullback.fst _ _
  let c : K ⟶ a0.S :=
    (Limits.pullback (ιU ≫ e) k0).fromSpecResidueField z ≫ Limits.pullback.snd _ _
  have hac : a ≫ (ιU ≫ e) = c ≫ k0 := by
    simp only [a, c, Category.assoc (obj := Scheme.{u})]
    rw [Limits.pullback.condition]
  let sk : (schemeStack (Ui i)).toSchPseudofunctor.obj ⟨op a0.S⟩ := ULift.up (Discrete.mk k0)
  have θ : (cchart.toSource.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk a)) ≅
      (t.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk (c ≫ τ0))) := by
    have h3 : ((HodgeAtoms.schemeStackMap (ιU ≫ e)).app ⟨op K⟩).toFunctor.obj
          (ULift.up (Discrete.mk a)) =
        ((schemeStack (Ui i)).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj sk :=
      (hmap (ιU ≫ e) K a).trans
        (congrArg (fun k : K ⟶ Ui i => ULift.up (Discrete.mk k)) hac)
    exact ((uu i).app ⟨op K⟩).toFunctor.mapIso (eqToIso h3) ≪≫
      (Cat.Hom.toNatIso ((uu i).naturality c.op.toLoc)).app sk ≪≫
      (X.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso
        (c0.iso ≪≫ (t.app ⟨op a0.S⟩).toFunctor.mapIso (eqToIso hτ0)) ≪≫
      ((Cat.Hom.toNatIso (t.naturality c.op.toLoc)).app (ULift.up (Discrete.mk τ0))).symm
  obtain ⟨s, -, hs⟩ := R.exists_map_of_iso a (c ≫ τ0) θ
  refine ⟨cchart, R, Points.mk ⟨K, hK, s.app (op K) (𝟙 K)⟩, ?_⟩
  have h4 : R.toBase.app (op K) (s.app (op K) (𝟙 K)) = c ≫ τ0 := by
    change (s ≫ R.toBase).app (op K) (𝟙 K) = c ≫ τ0
    rw [hs]
    exact Category.id_comp (obj := Scheme.{u}) (c ≫ τ0)
  have h5 : Points.map R.toBase (Points.mk ⟨K, hK, s.app (op K) (𝟙 K)⟩) =
      Points.map sp0.toBase (Points.mk a0) := by
    rw [Points.map_mk, Points.map_mk, h4]
    apply Points.sound
    exact ⟨K, hK, 𝟙 K, c, Category.id_comp (obj := Scheme.{u}) (c ≫ τ0)⟩
  rw [h5, ha0]
  exact hy0

end HodgeAtoms.Stack
