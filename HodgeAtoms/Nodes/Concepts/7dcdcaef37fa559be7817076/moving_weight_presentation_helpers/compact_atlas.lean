module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Hironaka.Scheme.Smooth.EtaleCover
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A separated finite-type Deligne–Mumford stack has compact space of stack points. -/
theorem compactSpace_stackPoints_of_isFiniteTypeStack
    {k : Type u} [Field k] {F : FppfSliceStack (Spec (CommRingCat.of k))}
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (OnBase F)) :
    @CompactSpace _ (StackPoints.instTopologicalSpace (OnBase F).X) := by
  classical
  obtain ⟨-, A, hqc, -⟩ :=
    (HodgeAtoms.Stack.dmFiniteTypeProperStacks_isFiniteTypeStack_iff (OnBase F)).1 hFT
  have hcompU : CompactSpace A.U :=
    QuasiCompact.compactSpace_of_compactSpace ((OnBase F).atlasStr A)
  have h := (HodgeAtoms.Stack.points_atlas_and_space_agreement).2 A
  let f : A.U → dmFiniteTypeProperStacks.points (OnBase F).X :=
    dmFiniteTypeProperStacks.pointOfScheme (OnBase F).X A.U A.map
  have hfc : @Continuous _ _ inferInstance
      (dmFiniteTypeProperStacks.pointsTopology (OnBase F).X) f := h.1
  have hfs : Function.Surjective f := h.2.2
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (OnBase F).X) :=
    dmFiniteTypeProperStacks.pointsTopology (OnBase F).X
  have hcomp : IsCompact (Set.univ : Set (dmFiniteTypeProperStacks.points (OnBase F).X)) := by
    have himg : IsCompact (f '' (Set.univ : Set A.U)) :=
      (isCompact_univ (X := A.U)).image hfc
    have hrange : f '' (Set.univ : Set A.U) = Set.univ := by
      rw [Set.image_univ]
      exact Set.range_eq_univ.mpr hfs
    rwa [hrange] at himg
  rw [← HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointsTopology (OnBase F).X]
  exact isCompact_univ_iff.mp hcomp

/-- A Deligne–Mumford stack with compact space of stack points has an affine étale atlas. -/
theorem existsAffineEtaleAtlas_of_compactSpace
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hXqc : @CompactSpace _ (StackPoints.instTopologicalSpace X)) :
    ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X),
      IsAffine T ∧
        IsRepresentableWith (HoldsViaSome @Etale) t ∧
        IsRepresentableWith (HoldsViaSome @Surjective) t := by
  classical
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hX.exists_etale_atlas
  have hSm₀ : IsRepresentableWith (HoldsViaSome @Smooth) p₀ := by
    refine ⟨hEt₀.1, hEt₀.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt₀.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A₀ : SmoothAtlas X.toSchPseudofunctor := ⟨U₀, p₀, hSm₀, hSurj₀⟩
  have hS_comp : @CompactSpace (dmFiniteTypeProperStacks.points X)
      (dmFiniteTypeProperStacks.pointsTopology X) := by
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointsTopology X]
    exact hXqc
  have hcover : ∃ (s : Finset U₀.affineOpens),
      ∀ y : dmFiniteTypeProperStacks.points X, ∃ V ∈ s, ∃ u ∈ (V : Set U₀),
        dmFiniteTypeProperStacks.pointOfScheme X U₀ p₀ u = y := by
    have hp₀_props := points_atlas_and_space_agreement.2 A₀
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
      dmFiniteTypeProperStacks.pointsTopology X
    have hopen_i : ∀ V : U₀.affineOpens,
        IsOpen (dmFiniteTypeProperStacks.pointOfScheme X U₀ p₀ '' (V : Set U₀)) :=
      fun V => hp₀_props.2.1 _ V.1.isOpen
    have hcov_univ : (Set.univ : Set (dmFiniteTypeProperStacks.points X)) ⊆
        ⋃ V : U₀.affineOpens,
          dmFiniteTypeProperStacks.pointOfScheme X U₀ p₀ '' (V : Set U₀) := by
      intro y _
      obtain ⟨u, rfl⟩ := hp₀_props.2.2 y
      obtain ⟨_, ⟨W, hW, rfl⟩, huW, -⟩ :=
        U₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, u, huW, rfl⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun V : U₀.affineOpens =>
        dmFiniteTypeProperStacks.pointOfScheme X U₀ p₀ '' (V : Set U₀))
      hopen_i hcov_univ
    refine ⟨s, fun y => ?_⟩
    have hy := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨V, hVs, u, huV, rfl⟩ := hy
    exact ⟨V, hVs, u, huV, rfl⟩
  obtain ⟨s, hs⟩ := hcover
  let V : s → Scheme.{u} := fun i => i.1.1.toScheme
  let j : ∀ i : s, V i ⟶ U₀ := fun i => i.1.1.ι
  have : ∀ i : s, IsAffine (V i) := fun i => i.1.2
  have : ∀ i : s, IsOpenImmersion (j i) := fun i => inferInstance
  let Tfin : Scheme.{u} := Limits.sigmaObj V
  have hT_aff : IsAffine Tfin := inferInstance
  let φ : Tfin ⟶ U₀ := Limits.Sigma.desc j
  have hφ_et : Etale φ := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover V)]
    intro i
    change Etale (Limits.Sigma.ι V i ≫ Limits.Sigma.desc j)
    have hcomp : Limits.Sigma.ι V i ≫ Limits.Sigma.desc j = j i :=
      Limits.Sigma.ι_comp_desc j i
    rw [hcomp]
    infer_instance
  let tfin : StackInGroupoids.Hom (schemeStack Tfin) X :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap φ) p₀
  have hφ_rep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap φ) := by
    have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
      fun W T => isGroupoid (yoneda.obj W) T
    refine ⟨hgpd Tfin, hgpd U₀, fun T t => ?_⟩
    let g : T ⟶ U₀ := yoneda.preimage (homOfStrongTrans t)
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hφ_hom : homOfStrongTrans (schemeStackMap φ) = yoneda.map φ := by
      ext b x
      rfl
    have hp : IsPullback (yoneda.map (Limits.pullback.fst φ g))
        (yoneda.map (Limits.pullback.snd φ g))
        (homOfStrongTrans (schemeStackMap φ)) (homOfStrongTrans t) := by
      rw [hφ_hom, ← hg]
      exact (IsPullback.of_hasPullback φ g).map yoneda
    obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := Spaces.AlgSpace.ofScheme.obj Tfin) (Y := Spaces.AlgSpace.ofScheme.obj U₀)
      (m := schemeStackMap φ) (t := t)
      (Spaces.IsAlgebraicSpace.yoneda_obj (Limits.pullback φ g)) hp
    let e : yoneda.obj (Limits.pullback φ g) ≅ R.space := (eqToIso he).symm
    let π : EtalePresentation R.space :=
      ⟨Limits.pullback φ g, e.hom, (Spaces.EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
    refine ⟨R, π, ?_⟩
    have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd φ g) := by
      rw [htoBase]
      simp [π, e]
    change Etale (yoneda.preimage (π.a ≫ R.toBase))
    rw [hcomp, yoneda.preimage_map]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback φ g) hφ_et
  have hp_et : IsRepresentableWith (HoldsViaSome @Etale) tfin :=
    compositionRepresentableEtale (schemeStackMap φ) p₀ hφ_rep hEt₀
  have hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) tfin := by
    refine ⟨hp_et.1, hp_et.2.1, fun T t => ?_⟩
    obtain ⟨Q, π, -⟩ := hp_et.2.2 T t
    refine ⟨Q, π, ?_⟩
    let q : π.U ⟶ T := yoneda.preimage (π.a ≫ Q.toBase)
    have hq_map : yoneda.map q = π.a ≫ Q.toBase := yoneda.map_preimage _
    change Surjective q
    refine ⟨fun x => ?_⟩
    obtain ⟨W, hWs, u₀_pt, hu₀W, hu₀_eq⟩ :=
      hs (dmFiniteTypeProperStacks.pointOfScheme X T t x)
    let i : s := ⟨W, hWs⟩
    let v : V i := ⟨u₀_pt, hu₀W⟩
    let u_pt : Tfin := (Limits.Sigma.ι V i).base v
    have hφu : φ.base u_pt = u₀_pt := by
      change (Limits.Sigma.ι V i ≫ φ).base v = u₀_pt
      simp only [φ, Limits.Sigma.ι_comp_desc]
      rfl
    have hpt_eq : StackPoints.ofScheme tfin u_pt = StackPoints.ofScheme p₀ u₀_pt := by
      rw [← hφu]
      refine Quot.sound ⟨Spec (Tfin.residueField u_pt),
        ⟨Tfin.residueField u_pt, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (φ.residueFieldMap u_pt), ⟨?_⟩⟩
      let c := Tfin.fromSpecResidueField u_pt
      have hcomm : Spec.map (φ.residueFieldMap u_pt) ≫ U₀.fromSpecResidueField (φ.base u_pt) =
          c ≫ φ :=
        φ.SpecMap_residueFieldMap_fromSpecResidueField u_pt
      let y₀ := (p₀.app (.mk (Opposite.op U₀))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      let e_id := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId
        (.mk (Opposite.op (Spec (Tfin.residueField u_pt)))))).app
        ((X.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
          ((tfin.app (.mk (Opposite.op Tfin))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Tfin ⟶ Tfin)) from ⟨⟨𝟙 Tfin⟩⟩)))
      let e_comp₁ := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
        φ.op.toLoc c.op.toLoc)).app y₀
      let e_comp₂ := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
        (U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc
        (Spec.map (φ.residueFieldMap u_pt)).op.toLoc)).app y₀
      have hφ_obj : ((schemeStack U₀).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩) =
          (show ULift.{u + 1} (Discrete (Tfin ⟶ U₀)) from ⟨⟨φ⟩⟩) := by
        apply pt_injective
        change φ ≫ 𝟙 U₀ = φ
        exact Category.comp_id φ
      let e_nat := (Cat.Hom.toNatIso (p₀.naturality φ.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      have hφ_id : ((schemeStackMap φ).app (.mk (Opposite.op Tfin))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Tfin ⟶ Tfin)) from ⟨⟨𝟙 Tfin⟩⟩) =
          (show ULift.{u + 1} (Discrete (Tfin ⟶ U₀)) from ⟨⟨φ⟩⟩) := by
        apply pt_injective
        change 𝟙 Tfin ≫ φ = φ
        exact Category.id_comp φ
      have hEq_base : (tfin.app (.mk (Opposite.op Tfin))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Tfin ⟶ Tfin)) from ⟨⟨𝟙 Tfin⟩⟩) =
          (p₀.app (.mk (Opposite.op Tfin))).toFunctor.obj
          (((schemeStack U₀).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)) := by
        change (p₀.app (.mk (Opposite.op Tfin))).toFunctor.obj
          (((schemeStackMap φ).app (.mk (Opposite.op Tfin))).toFunctor.obj _) = _
        rw [hφ_id, hφ_obj]
      have hEq_mor : (φ.op.toLoc ≫ c.op.toLoc :
          LocallyDiscrete.mk (Opposite.op U₀) ⟶
            LocallyDiscrete.mk (Opposite.op (Spec (Tfin.residueField u_pt)))) =
          (U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc ≫
            (Spec.map (φ.residueFieldMap u_pt)).op.toLoc := by
        have h1 : (φ.op.toLoc ≫ c.op.toLoc :
            LocallyDiscrete.mk (Opposite.op U₀) ⟶
              LocallyDiscrete.mk (Opposite.op (Spec (Tfin.residueField u_pt)))) =
            (c ≫ φ).op.toLoc := rfl
        have h2 : ((U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc ≫
            (Spec.map (φ.residueFieldMap u_pt)).op.toLoc :
            LocallyDiscrete.mk (Opposite.op U₀) ⟶
              LocallyDiscrete.mk (Opposite.op (Spec (Tfin.residueField u_pt)))) =
            (Spec.map (φ.residueFieldMap u_pt) ≫
              U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc := rfl
        rw [h1, h2, hcomm]
      exact e_id ≪≫
        (X.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso
          ((eqToIso hEq_base) ≪≫ e_nat) ≪≫
        e_comp₁.symm ≪≫
        eqToIso (congrArg (fun m => (X.toSchPseudofunctor.map m).toFunctor.obj y₀) hEq_mor) ≪≫
        e_comp₂
    have hStackEq : StackPoints.ofScheme tfin u_pt = StackPoints.ofScheme t x :=
      hpt_eq.trans hu₀_eq
    obtain ⟨L, hL, iU, jT, -, hjT, ⟨eIso⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint tfin t u_pt x hStackEq
    let cObj : Limits.CategoricalPullback (tfin.app ⟨Opposite.op L⟩).toFunctor
        (t.app ⟨Opposite.op L⟩).toFunctor :=
      ⟨⟨⟨iU⟩⟩, ⟨⟨jT⟩⟩, eIso⟩
    have : (Q.equiv (Opposite.op L)).IsEquivalence := Q.isEquivalence (Opposite.op L)
    let ξ₀ := (Q.equiv (Opposite.op L)).asEquivalence.inverse.obj cObj
    let ξ : Q.space.obj (Opposite.op L) := pt Q.space (T := L) ξ₀
    have hξ_base : Q.toBase.app (Opposite.op L) ξ = jT := by
      have hc := (Q.equiv (Opposite.op L)).asEquivalence.counitIso.app cObj
      exact hom_eq (yoneda.obj T) hc.hom.snd
    let ξ_hom : yoneda.obj L ⟶ Q.space := yonedaEquiv.symm ξ
    have hξ_comp : ξ_hom ≫ Q.toBase = yoneda.map jT := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      change Q.toBase.app (Opposite.op L) ξ = yonedaEquiv (yoneda.map jT)
      rw [hξ_base]
      simp [yonedaEquiv]
    let Z : Scheme.{u} := π.isEtaleAtlas.relativelyRepresentable.pullback ξ_hom
    let fU : Z ⟶ π.U := yoneda.preimage (π.isEtaleAtlas.relativelyRepresentable.fst ξ_hom)
    let fL : Z ⟶ L := π.isEtaleAtlas.relativelyRepresentable.snd ξ_hom
    have hfL_surj : Surjective fL := π.isEtaleAtlas.surjective_snd ξ_hom
    have hsq : yoneda.map fU ≫ π.a = yoneda.map fL ≫ ξ_hom := by
      rw [yoneda.map_preimage]
      exact (π.isEtaleAtlas.relativelyRepresentable.isPullback ξ_hom).w
    have hfq : fU ≫ q = fL ≫ jT := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hq_map, ← Category.assoc, hsq, Category.assoc, hξ_comp,
        ← Functor.map_comp]
    obtain ⟨K, hK, ⟨eL⟩⟩ := hL
    let _ : Field K := hK.toField
    have hneL : Nonempty L := ⟨eL.inv.base (IsLocalRing.closedPoint K)⟩
    obtain ⟨l⟩ := hneL
    obtain ⟨z, hz⟩ := hfL_surj.surj l
    refine ⟨fU.base z, ?_⟩
    have h1 : q.base (fU.base z) = (fU ≫ q).base z := rfl
    rw [h1, hfq]
    change jT.base (fL.base z) = x
    rw [hz]
    exact hjT l
  exact ⟨Tfin, tfin, inferInstance, hp_et, hp_surj⟩

end HodgeAtoms
