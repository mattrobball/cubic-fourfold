module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import TauCeti.Algebra.Category.Grp.Limits

/-!
# A tensor power of an invertible module has a nonzero rational section, given its triviality on a dense open

Step of `def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists`: starting from the
data of its child `…tensor_power_rational_section_exists_child1` (a power `L^{⊗N}` which is
isomorphic to `𝒪_X` on the dense open étale subcategory over `A`), the image of the unit section
is a generator of the germ of sections over `A`; its germ is nonzero. What remains for the proof:
transport of the unit section along the given isomorphism, and that the germ is nonzero (the point
space is nonempty and irreducible, so every dense open carries an étale object with nonzero
structure ring).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Given an isomorphism `e` on the dense open étale subcategory over `A` between the
`N`-fold tensor power of `L` and the unit module, the family `W ↦ e.inv_W (1)` is a
compatible section of the tensor power viewed over the structure sheaf, i.e. a rational
section representative on `A`; applying `e.hom` componentwise returns `1`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child2.representative"]
theorem tensorPower_rationalSectionRepresentative_of_iso {B : Scheme.{u}} (X : StackOver B)
    (L : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor))))
    [TauCeti.SheafOfModules.IsInvertible (C := AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)
      (J := etaleTopology X.X.toSchPseudofunctor) L]
    (N : ℕ)
    (A : {s : Set (dmFiniteTypeProperStacks.points X.X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X.X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X.X) s})
    (e : @Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory X.X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))
          L N).1.val)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj
        (SheafOfModules.unit _).val)) :
    let α : structureSheaf X.X.toSchPseudofunctor ⟶ TauCeti.SheafOfModules.ringCatSheaf
        ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
          (structurePresheaf X.X.toSchPseudofunctor)) :=
      ((sheafificationAdjunction (etaleTopology X.X.toSchPseudofunctor)
          RingCat.{u + 1}).homEquiv _ _).symm
        (Functor.whiskerRight
          (toSheafify (etaleTopology X.X.toSchPseudofunctor)
            (structurePresheaf X.X.toSchPseudofunctor))
          (forget₂ CommRingCat RingCat))
    let LN : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars α).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))
          L N).1
    ∃ r : rationalSectionRepresentative X.X LN, ∃ hr : r.denseOpen = A,
      letI : Category (denseOpenEtaleSubcategory X.X A) :=
        ObjectProperty.FullSubcategory.category _
      ∀ W : (denseOpenEtaleSubcategory X.X A)ᵒᵖ,
        (ConcreteCategory.hom (e.hom.app W))
          (r.sectionData.val (op ⟨W.unop.1, fun T g t => by
            rw [congrArg Subtype.val hr]
            exact W.unop.2 T g t⟩))
          = (1 : ((ObjectProperty.ι _).op ⋙
            (TauCeti.SheafOfModules.ringCatSheaf
              ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
                (structurePresheaf X.X.toSchPseudofunctor))).obj).obj W) := by
  intro α LN
  letI : Category (denseOpenEtaleSubcategory X.X A) :=
    ObjectProperty.FullSubcategory.category _
  refine ⟨⟨A, ⟨fun W =>
    (ConcreteCategory.hom (e.inv.app W))
      (1 : ((ObjectProperty.ι _).op ⋙
        (TauCeti.SheafOfModules.ringCatSheaf
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))).obj).obj W), ?_⟩⟩, rfl, ?_⟩
  · intro j j' f
    have hunit : (ConcreteCategory.hom
        ((PresheafOfModules.pushforward₀Obj (ObjectProperty.ι _)
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj
          (SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
                (structurePresheaf X.X.toSchPseudofunctor)))).val).map f))
        (1 : ((ObjectProperty.ι _).op ⋙
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj).obj j)
        = (1 : ((ObjectProperty.ι _).op ⋙
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj).obj j') := by
      rw [PresheafOfModules.pushforward₀Obj_map]
      exact PresheafOfModules.unit_map_one _ _
    have hnat := PresheafOfModules.naturality_apply e.inv f
      (1 : ((ObjectProperty.ι _).op ⋙
        (TauCeti.SheafOfModules.ringCatSheaf
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))).obj).obj j)
    exact hnat.symm.trans (congrArg _ hunit)
  · intro W
    have hid : (e.inv ≫ e.hom).app W = 𝟙 _ := by
      rw [e.inv_hom_id]
      rfl
    exact ConcreteCategory.congr_hom hid
      (1 : ((ObjectProperty.ι _).op ⋙
        (TauCeti.SheafOfModules.ringCatSheaf
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))).obj).obj W)

/-- Let `X` be a stack over a scheme `B` which is separated, of finite type and Deligne–Mumford
and integral (an `IntegralClosedSubstack X` whose closed substack is all of `X`), and let `L` be an
invertible module over the sheafification `𝒪_X` of `structurePresheaf X`. Given `N ≥ 1`, a dense
open subset `A` of the point space, and an isomorphism on the dense open étale subcategory over `A`
between the restriction of `L^{⊗N}` and the restriction of `𝒪_X` (the data of
`exists_tensorPower_iso_structureSheaf_on_denseOpen`), the `N`-fold tensor power `L^{⊗N}`, viewed
as a `structureSheaf X`-module through the canonical comparison `structureSheaf X ⟶ 𝒪_X`, has a
rational section different from the germ of the zero section on the whole point space. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child2"]
theorem tensorPower_nonzero_rationalSection_of_iso {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    (L : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor))))
    [TauCeti.SheafOfModules.IsInvertible (C := AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)
      (J := etaleTopology X.X.toSchPseudofunctor) L]
    (N : ℕ) (_ : 1 ≤ N)
    (A : {s : Set (dmFiniteTypeProperStacks.points X.X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X.X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X.X) s})
    (_hiso : Nonempty (@Iso _ (@PresheafOfModules.instCategory (denseOpenEtaleSubcategory X.X A)
        (ObjectProperty.FullSubcategory.category _) _)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))
          L N).1.val)
      (@PresheafOfModules.pushforward₀Obj (denseOpenEtaleSubcategory X.X A)
          (ObjectProperty.FullSubcategory.category _) _ _ (ObjectProperty.ι _)
          (TauCeti.SheafOfModules.ringCatSheaf
            ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
              (structurePresheaf X.X.toSchPseudofunctor))).obj
        (SheafOfModules.unit _).val))) :
    let α : structureSheaf X.X.toSchPseudofunctor ⟶ TauCeti.SheafOfModules.ringCatSheaf
        ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
          (structurePresheaf X.X.toSchPseudofunctor)) :=
      ((sheafificationAdjunction (etaleTopology X.X.toSchPseudofunctor)
          RingCat.{u + 1}).homEquiv _ _).symm
        (Functor.whiskerRight
          (toSheafify (etaleTopology X.X.toSchPseudofunctor)
            (structurePresheaf X.X.toSchPseudofunctor))
          (forget₂ CommRingCat RingCat))
    let LN : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars α).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
            (structurePresheaf X.X.toSchPseudofunctor))
          L N).1
    ∃ s : rationalSection X.X LN,
      s ≠ zeroRationalSection X.X LN := by
  obtain ⟨e⟩ := _hiso
  intro α LN
  obtain ⟨r, hrA, hmap⟩ :=
    tensorPower_rationalSectionRepresentative_of_iso X L N A e
  refine ⟨rationalSection.mk r, ?_⟩
  intro hmk
  -- The canonical zero representative: the zero section over the whole point space.
  let zeroRep : rationalSectionRepresentative X.X LN :=
    let zeroFamily {J : Type _} [Category J] (G : J ⥤ AddCommGrpCat.{u + 1}) :
        (G ⋙ forget AddCommGrpCat).sections :=
      let F := G ⋙ forget₂ AddCommGrpCat AddGrpCat
      letI := AddGrpCat.sectionsAddGroup F
      (0 : (F ⋙ forget AddGrpCat).sections)
    rationalSectionRepresentative.mk
      ⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X.X),
        @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X.X)⟩
      (zeroFamily ((ObjectProperty.ι _).op ⋙ LN.val.presheaf))
  have hmk' : rationalSection.mk r = rationalSection.mk zeroRep := hmk
  obtain ⟨B, hBA, heq⟩ :=
    rationalSectionGerm_eqvgen X.X LN r zeroRep (rationalSection.mk_eq_mk.1 hmk')
  -- A Deligne–Mumford étale atlas of `X`, repackaged as a smooth atlas.
  obtain ⟨U, p, hpEt, hpSurj⟩ := hX.isDeligneMumford.exists_etale_atlas
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨h1, h2, h3⟩ := hpEt
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T t
    refine ⟨R, π, ?_⟩
    haveI := hπ
    infer_instance
  let A0 : SmoothAtlas X.X.toSchPseudofunctor := ⟨U, p, hpSmooth, hpSurj⟩
  have hcont : @Continuous A0.U (dmFiniteTypeProperStacks.points X.X) inferInstance
      (dmFiniteTypeProperStacks.pointsTopology X.X)
      (fun s => dmFiniteTypeProperStacks.pointOfScheme X.X A0.U A0.map s) :=
    smoothAtlas_pointOfScheme_continuous X.X A0
  have hsurj : Function.Surjective
      (fun s : A0.U => dmFiniteTypeProperStacks.pointOfScheme X.X A0.U A0.map s) :=
    smoothAtlas_pointOfScheme_surjective X.X A0
  -- The point space of `X` is nonempty, so the dense open `B` is nonempty.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points hX.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology hX.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points hX.W.toStack) := hX.irreducible
  obtain ⟨wpt⟩ : Nonempty (dmFiniteTypeProperStacks.points hX.W.toStack) := inferInstance
  have hxpt : dmFiniteTypeProperStacks.points X.X :=
    ClosedSubstack.pointsMap hX.W wpt
  obtain ⟨bpt, hbpt⟩ : B.1.Nonempty := by
    have hmem : hxpt ∈ @closure _ (dmFiniteTypeProperStacks.pointsTopology X.X) B.1 :=
      B.2.2 hxpt
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hmem
  -- Pull `B` back to an open subscheme of the atlas scheme.
  obtain ⟨s0, hs0⟩ := hsurj bpt
  let Wopen : U.Opens :=
    ⟨(fun s => dmFiniteTypeProperStacks.pointOfScheme X.X U p s) ⁻¹' B.1,
      @Continuous.isOpen_preimage _ _ inferInstance
        (dmFiniteTypeProperStacks.pointsTopology X.X) _ hcont B.1 B.2.1⟩
  have hs0W : s0 ∈ Wopen.1 := by
    show dmFiniteTypeProperStacks.pointOfScheme X.X U p s0 ∈ B.1
    have h1 : dmFiniteTypeProperStacks.pointOfScheme X.X U p s0 = bpt := hs0
    rw [h1]
    exact hbpt
  let W : Scheme.{u} := Wopen.toScheme
  let ι : W ⟶ U := Wopen.ι
  haveI : IsOpenImmersion ι := inferInstance
  have hetι : Etale ι := inferInstance
  let q : (schemeStack W).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    (ofPresheafHom (yoneda.map ι)).vcomp p
  have hqEt : IsRepresentableWith (HoldsViaSome @Etale) q :=
    compositionRepresentableEtale _ _
      (schemeMap_isRepresentableWith ι hetι) hpEt
  let Vchart : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W, q, hqEt⟩
  have hVmemB : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Vchart.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X.X T
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Vchart.v) t ∈ B.1 := by
    intro T g t
    let a : T ⟶ W := yoneda.preimage g.hom
    have ha : yoneda.map a = g.hom := yoneda.map_preimage _
    show dmFiniteTypeProperStacks.pointOfScheme X.X T
      ((ofPresheafHom g.hom).vcomp ((ofPresheafHom (yoneda.map ι)).vcomp p)) t ∈ B.1
    rw [← ha]
    have hpt : dmFiniteTypeProperStacks.pointOfScheme X.X T
        ((ofPresheafHom (yoneda.map a)).vcomp ((ofPresheafHom (yoneda.map ι)).vcomp p)) t
        = dmFiniteTypeProperStacks.pointOfScheme X.X U p (ι (a t)) :=
      (dmFiniteTypeProperStacks_pointOfScheme _ _).trans
        ((StackPoints.ofScheme_precomp _ _ _).trans
          ((StackPoints.ofScheme_precomp _ _ _).trans
            (dmFiniteTypeProperStacks_pointOfScheme _ _).symm))
    have hmem : dmFiniteTypeProperStacks.pointOfScheme X.X U p (ι (a t)) ∈ B.1 :=
      (a t).2
    convert hmem using 2
    exact hpt
  have hVmemR : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Vchart.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X.X T
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Vchart.v) t ∈ r.denseOpen.val :=
    fun T g t ↦ (hBA (hVmemB T g t)).1
  have hVmemA : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Vchart.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X.X T
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Vchart.v) t ∈ A.1 :=
    fun T g t ↦ (congrArg Subtype.val hrA) ▸ hVmemR T g t
  -- The chart over `B`, seen over `B`, over `r.denseOpen` and over `A`.
  let VB : (denseOpenEtaleSubcategory X.X B)ᵒᵖ := op ⟨Vchart, hVmemB⟩
  let VR : (denseOpenEtaleSubcategory X.X r.denseOpen)ᵒᵖ := op ⟨Vchart, hVmemR⟩
  let VA : (denseOpenEtaleSubcategory X.X A)ᵒᵖ := op ⟨Vchart, hVmemA⟩
  have heqV : r.sectionData.val VR =
      zeroRep.sectionData.val (op ⟨Vchart, fun T g t ↦ (hBA (hVmemB T g t)).2⟩) :=
    heq VB
  letI : Category (denseOpenEtaleSubcategory X.X A) :=
    ObjectProperty.FullSubcategory.category _
  have h01 := hmap VA
  change (ConcreteCategory.hom (e.hom.app VA)) (r.sectionData.val VR) = _ at h01
  rw [heqV] at h01
  have hz0 := AddGrpCat.sections_zero_val
    (F := (ObjectProperty.ι
      (fun V : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor =>
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme X.X T
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) V.v) t ∈
            zeroRep.denseOpen.val)).op ⋙
        LN.val.presheaf ⋙ forget₂ AddCommGrpCat AddGrpCat)
    (op ⟨Vchart, fun T g t ↦ (hBA (hVmemB T g t)).2⟩)
  rw [hz0] at h01
  -- The structure presheaf is a sheaf, so sheafification at the chart is an isomorphism
  -- from global functions on `W`.
  have hsh : Presheaf.IsSheaf (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor) := by
    have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
      (forget RingCat)).1 (structurePresheaf_isSheaf X.X)
    exact (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor) (forget CommRingCat)).2 h1
  have key : (1 : globalFunctions (yoneda.obj W)) = 0 := by
    have he0 := map_zero (ConcreteCategory.hom (e.hom.app VA))
    have h01' := he0.symm.trans h01
    exact (map_one (ConcreteCategory.hom
        ((isoSheafify (etaleTopology X.X.toSchPseudofunctor) hsh).inv.app
          (op Vchart)))).symm.trans
      ((congrArg (ConcreteCategory.hom
          ((isoSheafify (etaleTopology X.X.toSchPseudofunctor) hsh).inv.app
            (op Vchart))) h01'.symm).trans
        (map_zero (ConcreteCategory.hom
          ((isoSheafify (etaleTopology X.X.toSchPseudofunctor) hsh).inv.app
            (op Vchart)))))
  haveI : Nonempty (↥(⊤ : W.Opens)) := ⟨⟨⟨s0, hs0W⟩, trivial⟩⟩
  have key2 : (1 : Γ(W, ⊤)) = 0 := by
    have h3 := congrArg (representedGlobalSectionsEvaluation W) key
    exact (map_one (representedGlobalSectionsEvaluation W)).symm.trans
      (h3.trans (map_zero (representedGlobalSectionsEvaluation W)))
  exact one_ne_zero key2

end HodgeAtoms.Stack
