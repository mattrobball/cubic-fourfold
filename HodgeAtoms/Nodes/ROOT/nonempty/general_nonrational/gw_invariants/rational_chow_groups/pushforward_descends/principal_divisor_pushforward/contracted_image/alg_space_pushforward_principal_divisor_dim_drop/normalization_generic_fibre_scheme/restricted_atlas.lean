module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.scheme_dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting the atlas scheme of the normalization source along the dense open `B` in
`M₂`: the pullback scheme is reduced of dimension `k + 1`, open in the atlas scheme, and its
morphism to `B` is dominant. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.restricted_atlas"]
theorem normalizationGenericFibre_atlas_restrict {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (U : Scheme.{u}) (hUred : AlgebraicGeometry.IsReduced U)
    (pU : U ⟶ Spec (CommRingCat.of K)) (hpU : LocallyOfFiniteType pU)
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hUdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (hφ_dense : DenseRange (Points.map φ)) :
    ∃ (X₁ : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced X₁)
      (i₁ : X₁ ⟶ U) (_ : IsOpenImmersion i₁)
      (f₁ : X₁ ⟶ B) (_ : IsDominant f₁)
      (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
      (_ : LocallyOfFiniteType pX₁) (_ : LocallyOfFiniteType pB),
      f₁ ≫ pB = pX₁ ∧
      IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB ∧
      topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a) := by
  classical
  let X₁ : Scheme.{u} := hjB_open.rep.pullback φ
  let i₁ : X₁ ⟶ U := hjB_open.rep.snd φ
  let f₁ : X₁ ⟶ B := hjB_open.rep.fst' φ
  have hi₁open : IsOpenImmersion i₁ := hjB_open.property_snd φ
  haveI : IsOpenImmersion i₁ := hi₁open
  have hsq0 : IsPullback (yoneda.map f₁) (yoneda.map i₁) jB φ :=
    hjB_open.rep.isPullback' φ
  have hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB := hsq0.flip
  let pB : B ⟶ Spec (CommRingCat.of K) := yoneda.preimage (jB ≫ M₂.hom.hom)
  let pX₁ : X₁ ⟶ Spec (CommRingCat.of K) := f₁ ≫ pB
  have hpBmap : yoneda.map pB = jB ≫ M₂.hom.hom := yoneda.map_preimage _
  have hpX₁map : yoneda.map pX₁ = yoneda.map i₁ ≫ (φ ≫ M₂.hom.hom) := by
    have hw := congrArg (· ≫ M₂.hom.hom) hsq0.w
    simp only [pX₁, CategoryTheory.Functor.map_comp, hpBmap, Category.assoc]
    exact hw
  have hagree : ∀ {T : Scheme.{u}}
      (π : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace M₂.left)) (z : T),
      coarseOpenPointMap π
          (StackPoints.ofScheme
            (CategoryTheory.Pseudofunctor.StrongTrans.id
              (schemeStack T).toSchPseudofunctor) z)
        = Points.map (homOfStrongTrans π) (schemePoint T z) := by
    intro T π z
    simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
      coarseOpenPointMap, StackPoints.lift, Quot.lift_mk, schemePoint_eq, Points.map_mk]
    simp [schemeStack_toSchPseudofunctor, homOfStrongTrans, pt,
      Pseudofunctor.ofPresheaf_map_obj]
    congr 1
  have schemePoints_eq_pullback : ∀ {M : SchemePresheaf.{u}} {V U' : Scheme.{u}}
      (g : yoneda.obj V ⟶ M) (hg : (@IsOpenImmersion).presheaf g)
      (u : yoneda.obj U' ⟶ M) (y : V) (z : U'),
      Points.map g (schemePoint V y) = Points.map u (schemePoint U' z) ↔
        ∃ p : hg.rep.pullback u, hg.rep.fst' u p = y ∧ hg.rep.snd u p = z := by
    intro M V U' g hg u y z
    constructor
    · intro heq
      let xy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
      let xz : Spec (U'.residueField z) ⟶ U' := U'.fromSpecResidueField z
      obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
        (a := ⟨Spec (V.residueField y), ⟨V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          g.app _ xy⟩)
        (b := ⟨Spec (U'.residueField z), ⟨U'.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xz⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using heq)
      have hEq : g.app (op L) (i ≫ xy) = u.app (op L) (k ≫ xz) := by
        calc g.app (op L) (i ≫ xy)
            = g.app (op L) ((yoneda.obj V).map i.op xy) := by simp
          _ = M.map i.op (g.app _ xy) := by
              simpa using (g.naturality_apply i.op xy)
          _ = M.map k.op (u.app _ xz) := he
          _ = u.app (op L) ((yoneda.obj U').map k.op xz) := by
              simpa using (u.naturality_apply k.op xz).symm
          _ = u.app (op L) (k ≫ xz) := by simp
      have hnat : yoneda.map (i ≫ xy) ≫ g = yoneda.map (k ≫ xz) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hg.rep.pullback u := hg.rep.lift' (i ≫ xy) (k ≫ xz) hnat
      let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨ℓ pt, ?_, ?_⟩
      · rw [← Scheme.Hom.comp_apply ℓ (hg.rep.fst' u), hg.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat,
          Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply y (i pt)
      · rw [← Scheme.Hom.comp_apply ℓ (hg.rep.snd u), hg.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat,
          Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply z (k pt)
    · rintro ⟨p, hpy, hpz⟩
      have hw : yoneda.map (hg.rep.fst' u) ≫ g = yoneda.map (hg.rep.snd u) ≫ u := by
        simpa [hg.rep.map_fst' u] using hg.rep.w u
      calc Points.map g (schemePoint V y)
          = Points.map g (schemePoint V (hg.rep.fst' u p)) := by rw [hpy]
        _ = Points.map g (Points.map (yoneda.map (hg.rep.fst' u))
            (schemePoint (hg.rep.pullback u) p)) := by rw [← schemePoint_map]
        _ = Points.map u (schemePoint U' (hg.rep.snd u p)) := by
            rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
        _ = Points.map u (schemePoint U' z) := by rw [hpz]
  have chartImage_isOpen : ∀ {M : SchemePresheaf.{u}} {V : Scheme.{u}}
      (g : yoneda.obj V ⟶ M) (hg : (@IsOpenImmersion).presheaf g)
      {W : Set V} (hW : IsOpen W),
      IsOpen ((fun y : V => Points.map g (schemePoint V y)) '' W) := by
    intro M V g hg W hW
    rw [isOpen_iSup_iff]
    intro U'
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced]
    have hset :
        (fun z : U' => Points.map u (schemePoint U' z)) ⁻¹'
          ((fun y : V => Points.map g (schemePoint V y)) '' W) =
        hg.rep.snd u '' (hg.rep.fst' u ⁻¹' W) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hyW, hyz⟩ := hz
        obtain ⟨p, hpy, hpz⟩ := (schemePoints_eq_pullback g hg u y z).1 hyz
        refine ⟨p, ?_, hpz⟩
        rw [Set.mem_preimage, hpy]
        exact hyW
      · intro hz
        obtain ⟨p, hp, rfl⟩ := hz
        refine ⟨hg.rep.fst' u p, hp, ?_⟩
        exact (schemePoints_eq_pullback g hg u (hg.rep.fst' u p) (hg.rep.snd u p)).2 ⟨p, rfl, rfl⟩
    rw [hset]
    have hpre : IsOpen (hg.rep.fst' u ⁻¹' W) := hW.preimage (hg.rep.fst' u).continuous
    have hsnd : IsOpenImmersion (hg.rep.snd u) := hg.property_snd u
    exact (hg.rep.snd u).isOpenEmbedding.isOpenMap _ hpre
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hpt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op W))),
      pt G (((ofPresheafHom α).app (.mk (op W))).toFunctor.obj x)
        = α.app (op W) (pt F x) := by
    intro F G α W x
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj α x
  have hstr_eq : ∀ {B' : Scheme.{u}} (S : StackOver B') {U' : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack U') S.X),
      S.str ((p.app (.mk (op U'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩))
        = yoneda.preimage (homOfStrongTrans (p.vcomp S.toBase)) := by
    intro B' S U' p
    apply Functor.map_injective yoneda
    rw [yoneda.map_preimage]
    ext T g
    let φ := homOfStrongTrans (p.vcomp S.toBase)
    change g ≫ φ.app (op U') (𝟙 U') = φ.app T g
    have hnat := NatTrans.naturality_apply φ g.op (𝟙 U')
    have hid : (yoneda.obj U').map g.op (𝟙 U') = g := by simp
    rw [hid] at hnat
    exact hnat.symm
  have hjB_etale : MorphismProperty.presheaf @Etale jB := by
    refine MorphismProperty.relative_monotone
      (P := @IsOpenImmersion) (P' := @Etale) ?_ jB hjB_open
    intro X Y f hf
    haveI := hf
    infer_instance
  have hjBrepE : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom jB) :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := M₂.left) jB hjB_etale
  have hpBchart := HodgeAtoms.Stack.IntegralSubstack.chart_locallyOfFiniteType
    (StackOver.ofAlgSpace M₂) hM₂.2.2 B (ofPresheafHom jB) hjBrepE
  have hpB_lft : LocallyOfFiniteType pB := by
    have hstrid : (StackOver.ofAlgSpace M₂).str
        (((ofPresheafHom jB).app (.mk (op B))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩))
        = M₂.hom.hom.app (op B) (jB.app (op B) (𝟙 B)) := by
      have h1 := StackOver.ofAlgSpace_str M₂
        (((ofPresheafHom jB).app (.mk (op B))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩))
      rw [h1]
      congr 1
    have hpeq : (StackOver.ofAlgSpace M₂).str
        (((ofPresheafHom jB).app (.mk (op B))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩)) = pB := by
      apply Functor.map_injective yoneda
      rw [hpBmap]
      ext ⟨t⟩ g
      change g ≫ (StackOver.ofAlgSpace M₂).str
          (((ofPresheafHom jB).app (.mk (op B))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩))
        = (jB ≫ M₂.hom.hom).app (op t) g
      have hnat := NatTrans.naturality_apply (jB ≫ M₂.hom.hom) g.op (𝟙 B)
      have hgmap : (yoneda.obj B).map g.op (𝟙 B) = g := by simp
      rw [hgmap] at hnat
      rw [hnat, hstrid]
      change g ≫ M₂.hom.hom.app (op B) (jB.app (op B) (𝟙 B))
        = (yoneda.obj (Spec (CommRingCat.of K))).map g.op
          (M₂.hom.hom.app (op B) (jB.app (op B) (𝟙 B)))
      simp
    rwa [hpeq] at hpBchart
  have hf₁dom : IsDominant f₁ := by
    refine ⟨?_⟩
    unfold DenseRange
    rw [dense_iff_inter_open]
    intro W hWopen hWne
    have hOopen : IsOpen ((fun y : B => Points.map jB (schemePoint B y)) '' W) :=
      chartImage_isOpen jB hjB_open hWopen
    have hOne : ((fun y : B => Points.map jB (schemePoint B y)) '' W).Nonempty := by
      obtain ⟨y, hy⟩ := hWne
      exact ⟨_, y, hy, rfl⟩
    obtain ⟨q, hqimg⟩ := hφ_dense.exists_mem_open hOopen hOne
    obtain ⟨z, hz⟩ := hschemePoint_surj U q
    obtain ⟨y, hyW, hyq⟩ := hqimg
    obtain ⟨p, hpy, hpz⟩ := (schemePoints_eq_pullback jB hjB_open φ y z).1 (by
      rw [hz]; exact hyq)
    refine ⟨f₁ p, ?_, ⟨p, rfl⟩⟩
    show (hjB_open.rep.fst' φ) p ∈ W
    rw [hpy]; exact hyW
  haveI : AlgebraicGeometry.IsReduced U := hUred
  have hred : AlgebraicGeometry.IsReduced X₁ :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion i₁
  have hi₁etale : Etale i₁ := inferInstance
  have hi₁presheaf_etale : MorphismProperty.presheaf @Etale (yoneda.map i₁) :=
    MorphismProperty.relative_map_iff.mpr hi₁etale
  have hi₁rep : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)) :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf
      (W := AlgSpace.ofScheme.obj U) (yoneda.map i₁) hi₁presheaf_etale
  have hetale : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a) :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ a hi₁rep haE
  have hpX₁chart := HodgeAtoms.Stack.IntegralSubstack.chart_locallyOfFiniteType
    (νM₁.sourceWhole.W.toStackOver νM₁.source)
    (HodgeAtoms.Stack.closedSubstack_is_finite_type νM₁.source νM₁.sourceWhole)
    X₁ ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a) hetale
  have hpX₁_lft : LocallyOfFiniteType pX₁ := by
    have hpX₁eq : (νM₁.sourceWhole.W.toStackOver νM₁.source).str
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a).app (.mk (op X₁))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (X₁ ⟶ X₁)) from ⟨⟨𝟙 X₁⟩⟩)) = pX₁ := by
      set x1 := (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a).app
        (.mk (op X₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (X₁ ⟶ X₁)) from ⟨⟨𝟙 X₁⟩⟩) with hx1
      have e1 : (νM₁.sourceWhole.W.toStackOver νM₁.source).str x1
          = νM₁.source.str
            (((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.app
              (.mk (op X₁))).toFunctor.obj x1) :=
        (StackOver.Hom.str_app
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W) X₁ x1).symm
      set x2 := ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.app
        (.mk (op X₁))).toFunctor.obj x1 with hx2
      have e2 : νM₁.source.str x2 = (StackOver.ofAlgSpace M₁).str
          ((((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).app
            (.mk (op X₁))).toFunctor.obj x2) :=
        (StackOver.Hom.str_app
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) X₁ x2).symm
      set x3 := (((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).app
          (.mk (op X₁))).toFunctor.obj x2 with hx3
      have e3 : (StackOver.ofAlgSpace M₁).str x3 = (StackOver.ofAlgSpace M₂).str
          ((gStack.left.app (.mk (op X₁))).toFunctor.obj x3) :=
        (StackOver.Hom.str_app gStack X₁ x3).symm
      set x4 := (gStack.left.app (.mk (op X₁))).toFunctor.obj x3 with hx4
      have e4 : (StackOver.ofAlgSpace M₂).str x4
          = M₂.hom.hom.app (op X₁) (pt M₂.left.obj x4) :=
        StackOver.ofAlgSpace_str M₂ x4
      have e5 : pt M₂.left.obj x4 = φ.app (op X₁) i₁ := by
        rw [hx4, hx3, hx2, hx1, hφ]
        simp only [homOfStrongTrans, pt]
        congr 1
      have e6 : M₂.hom.hom.app (op X₁) (φ.app (op X₁) i₁) = pX₁ := by
        have h : (yoneda.map pX₁).app (op X₁) (𝟙 X₁)
            = M₂.hom.hom.app (op X₁) (φ.app (op X₁) i₁) := by
          rw [hpX₁map]
          show M₂.hom.hom.app (op X₁)
              (φ.app (op X₁) ((yoneda.map i₁).app (op X₁) (𝟙 X₁)))
            = M₂.hom.hom.app (op X₁) (φ.app (op X₁) i₁)
          have hmap : (yoneda.map i₁).app (op X₁) (𝟙 X₁) = i₁ := by simp
          rw [hmap]
        have h2 : pX₁ = M₂.hom.hom.app (op X₁) (φ.app (op X₁) i₁) := by
          simpa using h
        exact h2.symm
      rw [e1, e2, e3, e4, e5, e6]
    convert hpX₁chart using 1
    exact hpX₁eq.symm
  have hcoarse_vcomp : ∀ {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
      (g : StackInGroupoids.Hom Y (ofAlgSpace M₂.left)) (q : StackPoints X),
      coarseOpenPointMap g (stackPointsMap f q) = coarseOpenPointMap (f.vcomp g) q := by
    intro X Y f g q
    induction q using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      simp [coarseOpenPointMap, StackPoints.lift, stackPointsMap_mk, Quot.lift_mk]
      congr 1
  set β : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M₂.left) :=
    ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left.vcomp
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).vcomp
      gStack.left with hβdef
  have hE : ∀ z : U, coarseOpenPointMap β (StackPoints.ofScheme a z)
      = Points.map φ (schemePoint U z) := by
    intro z
    calc coarseOpenPointMap β (StackPoints.ofScheme a z)
        = coarseOpenPointMap β (stackPointsMap a
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) z)) := by
          congr 1
          rw [stackPointsMap_ofScheme_comp]
          simp only [StackPoints.ofScheme_eq_ofObj]
          congr 1
      _ = coarseOpenPointMap (a.vcomp β)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) z) :=
          hcoarse_vcomp a β _
      _ = Points.map (homOfStrongTrans (a.vcomp β)) (schemePoint U z) := hagree _ z
      _ = Points.map φ (schemePoint U z) := by
          congr 1
          rw [hφ]
          apply congrArg homOfStrongTrans
          apply strongTrans_eq_of_pt
          intro T x
          rw [hβdef]
          rfl
  have hΨcont : Continuous (coarseOpenPointMap β) := by
    rw [continuous_def]
    intro O hO
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T t
    have heq : (StackPoints.ofScheme t) ⁻¹' ((coarseOpenPointMap β) ⁻¹' O)
        = (fun z : T => Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z)) ⁻¹' O := by
      ext z
      simp only [Set.mem_preimage]
      have hcalc : coarseOpenPointMap β (StackPoints.ofScheme t z)
          = Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z) := by
        calc coarseOpenPointMap β (StackPoints.ofScheme t z)
            = coarseOpenPointMap β (stackPointsMap t
                (StackPoints.ofScheme
                  (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) z)) := by
              congr 1
              rw [stackPointsMap_ofScheme_comp]
              simp only [StackPoints.ofScheme_eq_ofObj]
              congr 1
          _ = coarseOpenPointMap (t.vcomp β)
                (StackPoints.ofScheme
                  (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) z) :=
              hcoarse_vcomp t β _
          _ = Points.map (homOfStrongTrans (t.vcomp β)) (schemePoint T z) := hagree _ z
      rw [hcalc]
    rw [heq]
    have hO' := hO
    rw [isOpen_iSup_iff] at hO'
    specialize hO' T
    rw [isOpen_iSup_iff] at hO'
    specialize hO' (homOfStrongTrans (t.vcomp β))
    rw [isOpen_coinduced] at hO'
    exact hO'
  have haopen : IsOpenMap (StackPoints.ofScheme a) := by
    apply HodgeAtoms.Stack.etaleAtlas_isOpenMap
    refine ⟨haE.1, haE.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := haE.2.2 T t
    refine ⟨R, ?_⟩
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).1 hR
    refine (holdsViaSome_iff_exists _).2 ⟨π, ?_⟩
    haveI := hπ
    exact ⟨inferInstance, inferInstance⟩
  haveI : IrreducibleSpace (StackPoints νM₁.sourceWhole.W.toStack) :=
    νM₁.sourceWhole.irreducible
  have hOopen : IsOpen ((fun y : B => Points.map jB (schemePoint B y)) '' Set.univ) :=
    chartImage_isOpen jB hjB_open isOpen_univ
  have hOne : ((fun y : B => Points.map jB (schemePoint B y)) '' Set.univ).Nonempty := by
    obtain ⟨y⟩ := hB_ne
    exact ⟨_, y, Set.mem_univ y, rfl⟩
  have hΨdense : DenseRange (coarseOpenPointMap β) := by
    have hdense : Dense (Set.range (fun z : U => Points.map φ (schemePoint U z))) := by
      have hrange : Set.range (fun z : U => Points.map φ (schemePoint U z))
          = Set.range (Points.map φ) := by
        have hfun : (fun z : U => Points.map φ (schemePoint U z))
            = Points.map φ ∘ schemePoint U := rfl
        rw [hfun, Set.range_comp, (hschemePoint_surj U).range_eq, Set.image_univ]
      rwa [hrange]
    have hsub : Set.range (fun z : U => Points.map φ (schemePoint U z))
        ⊆ Set.range (coarseOpenPointMap β) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨StackPoints.ofScheme a z, hE z⟩
    intro x
    exact closure_mono hsub (hdense x)
  have hDdense : Dense ((coarseOpenPointMap β) ⁻¹'
      ((fun y : B => Points.map jB (schemePoint B y)) '' Set.univ)) := by
    obtain ⟨q, hq⟩ := hΨdense.exists_mem_open hOopen hOne
    exact (hOopen.preimage hΨcont).dense ⟨q, hq⟩
  have hpre_dense : Dense ((StackPoints.ofScheme a) ⁻¹' ((coarseOpenPointMap β) ⁻¹'
      ((fun y : B => Points.map jB (schemePoint B y)) '' Set.univ))) := by
    rw [dense_iff_inter_open]
    intro W hWopen hWne
    obtain ⟨w₀, hw₀⟩ := hWne
    obtain ⟨_, hmemD, hmemimg⟩ := hDdense.exists_mem_open (haopen W hWopen)
      ⟨StackPoints.ofScheme a w₀, w₀, hw₀, rfl⟩
    obtain ⟨w, hwW, rfl⟩ := hmemimg
    exact ⟨w, hwW, hmemD⟩
  have hrange : Set.range (⇑i₁)
      = (StackPoints.ofScheme a) ⁻¹' ((coarseOpenPointMap β) ⁻¹'
        ((fun y : B => Points.map jB (schemePoint B y)) '' Set.univ)) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      show coarseOpenPointMap β (StackPoints.ofScheme a ((hjB_open.rep.snd φ) p)) ∈
        (fun y : B => Points.map jB (schemePoint B y)) '' Set.univ
      rw [hE]
      refine ⟨(hjB_open.rep.fst' φ) p, Set.mem_univ _, ?_⟩
      rw [← schemePoint_map, ← pointsMap_comp, ← hsq0.w, pointsMap_comp, schemePoint_map]
    · intro hz
      simp only [Set.mem_preimage] at hz
      rw [hE] at hz
      obtain ⟨y, -, hy⟩ := hz
      obtain ⟨p, -, hpz⟩ := (schemePoints_eq_pullback jB hjB_open φ y z).1 hy
      exact ⟨p, hpz⟩
  have hi₁dense : Dense (Set.range (⇑i₁)) := hrange ▸ hpre_dense
  have hdimX₁ : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) := by
    haveI : LocallyOfFiniteType pU := hpU
    have hdimW : topologicalKrullDim (i₁.opensRange) = topologicalKrullDim U :=
      HodgeAtoms.scheme_denseOpen_dimension_eq pU i₁.opensRange (by
        rw [Scheme.Hom.coe_opensRange]
        exact hi₁dense)
    have hdimXE : topologicalKrullDim X₁ = topologicalKrullDim (i₁.opensRange) :=
      IsHomeomorph.topologicalKrullDim_eq _
        (Scheme.Hom.homeomorph (i₁.isoOpensRange).hom).isHomeomorph
    rw [hdimXE, hdimW, hUdim]
  refine ⟨X₁, hred, i₁, hi₁open, f₁, hf₁dom, pX₁, pB, hpX₁_lft, hpB_lft,
    rfl, hsq, hdimX₁, hetale⟩

end HodgeAtoms.Stack
