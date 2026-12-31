module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Hironaka.Scheme.Smooth.EtaleCover
import Mathlib.RingTheory.Valuation.ValuationRing
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# An affine étale atlas of finite type

A Deligne–Mumford stack of finite type over a quasi-compact, quasi-separated scheme has an étale
surjective atlas by a single affine scheme, locally of finite type over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A Deligne–Mumford stack `X` of finite type over a quasi-compact, quasi-separated scheme `S` has
an étale surjective atlas `h_U ⟶ X` over `S` with `U` affine and locally of finite type over `S`.
Stacks Theorem 101.21.6 (06N3) gives the étale atlas `U0 ⟶ X` from the Deligne–Mumford hypothesis;
finite type (`IsFiniteTypeStack`: algebraic with a smooth atlas `A ⟶ X` whose structure map to `S`
is quasi-compact and locally of finite type, per 06FR Definition 101.17.1) gives the quasi-compact
`A`; the sketch's finite cover refines to the affine `U`. Verbatim: `stacks_excerpt_06N3_06FR.txt`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas"]
theorem exists_affine_etale_atlas {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (X : StackOver S) (hDM : IsDeligneMumford X.X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ (U : Over S) (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X),
      IsAffine U.left ∧ LocallyOfFiniteType U.hom ∧
        IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p.left := by
  classical
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hDM.exists_etale_atlas
  have hSm₀ : IsRepresentableWith (HoldsViaSome @Smooth) p₀ := by
    refine ⟨hEt₀.1, hEt₀.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt₀.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A₀ : SmoothAtlas X.X.toSchPseudofunctor := ⟨U₀, p₀, hSm₀, hSurj₀⟩
  let u₀ : U₀ ⟶ S :=
    X.str ((p₀.app (.mk (Opposite.op U₀))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
  have hcrit := finite_type_atlas_criterion X hDM.isAlgebraicStack
  have hft_equiv := (hcrit.2 ‹CompactSpace S› ‹QuasiSeparatedSpace S›).1 hFT
  have hu₀_lft : LocallyOfFiniteType u₀ := (hcrit.1.2 hft_equiv.1) A₀
  have hX_comp : @CompactSpace (dmFiniteTypeProperStacks.points X.X)
      (dmFiniteTypeProperStacks.pointsTopology X.X) := hft_equiv.2
  have hcover : ∃ (s : Finset U₀.affineOpens),
      ∀ y : dmFiniteTypeProperStacks.points X.X, ∃ V ∈ s, ∃ u ∈ (V : Set U₀),
        dmFiniteTypeProperStacks.pointOfScheme X.X U₀ p₀ u = y := by
    have hp₀_props := points_atlas_and_space_agreement.2 A₀
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    have hopen_i : ∀ V : U₀.affineOpens,
        IsOpen (dmFiniteTypeProperStacks.pointOfScheme X.X U₀ p₀ '' (V : Set U₀)) :=
      fun V => hp₀_props.2.1 _ V.1.isOpen
    have hcov_univ : (Set.univ : Set (dmFiniteTypeProperStacks.points X.X)) ⊆
        ⋃ V : U₀.affineOpens,
          dmFiniteTypeProperStacks.pointOfScheme X.X U₀ p₀ '' (V : Set U₀) := by
      intro y _
      obtain ⟨u, rfl⟩ := hp₀_props.2.2 y
      obtain ⟨_, ⟨W, hW, rfl⟩, huW, -⟩ :=
        U₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, u, huW, rfl⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun V : U₀.affineOpens =>
        dmFiniteTypeProperStacks.pointOfScheme X.X U₀ p₀ '' (V : Set U₀))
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
  let U_sch : Scheme.{u} := Limits.sigmaObj V
  have hU_aff : IsAffine U_sch := inferInstance
  let φ : U_sch ⟶ U₀ := Limits.Sigma.desc j
  have hφ_et : Etale φ := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover V)]
    intro i
    change Etale (Limits.Sigma.ι V i ≫ Limits.Sigma.desc j)
    have hcomp : Limits.Sigma.ι V i ≫ Limits.Sigma.desc j = j i :=
      Limits.Sigma.ι_comp_desc j i
    rw [hcomp]
    infer_instance
  have hφ_lft : LocallyOfFiniteType φ := inferInstance
  let u : U_sch ⟶ S := φ ≫ u₀
  have hu_lft : LocallyOfFiniteType u := MorphismProperty.comp_mem _ φ u₀ hφ_lft hu₀_lft
  let U : Over S := Over.mk u
  let p_left : StackInGroupoids.Hom (schemeStack U.left) X.X :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap φ) p₀
  let p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X :=
    StackOver.Hom.mk' p_left (by
      intro T x
      obtain ⟨⟨g⟩⟩ := x
      let gf : T ⟶ U₀ := g ≫ φ
      have hobj : ((schemeStack U₀).toSchPseudofunctor.map gf.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩) =
          (show ULift.{u + 1} (Discrete (T ⟶ U₀)) from ⟨⟨gf⟩⟩) := by
        apply pt_injective
        change gf ≫ 𝟙 U₀ = gf
        exact Category.comp_id gf
      let e₁ := (Cat.Hom.toNatIso (p₀.naturality gf.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      let e₂ := (Cat.Hom.toNatIso (X.toBase.naturality gf.op.toLoc)).app
        ((p₀.app (.mk (Opposite.op U₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
      let e₃ := (X.toBase.app (.mk (Opposite.op T))).toFunctor.mapIso e₁ ≪≫ e₂
      have heq := hom_eq (yoneda.obj S) e₃.hom
      change X.str ((p₀.app (.mk (Opposite.op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U₀)) from ⟨⟨gf⟩⟩)) = g ≫ φ ≫ u₀
      rw [← hobj]
      refine heq.trans ?_
      change gf ≫ u₀ = g ≫ φ ≫ u₀
      exact Category.assoc g φ u₀)
  have hφ_rep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap φ) := by
    have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
      fun W T => isGroupoid (yoneda.obj W) T
    refine ⟨hgpd U.left, hgpd U₀, fun T t => ?_⟩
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
      (X := Spaces.AlgSpace.ofScheme.obj U.left) (Y := Spaces.AlgSpace.ofScheme.obj U₀)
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
  have hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left :=
    compositionRepresentableEtale (schemeStackMap φ) p₀ hφ_rep hEt₀
  have hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left := by
    refine ⟨hp_et.1, hp_et.2.1, fun T t => ?_⟩
    obtain ⟨Q, π, -⟩ := hp_et.2.2 T t
    refine ⟨Q, π, ?_⟩
    let q : π.U ⟶ T := yoneda.preimage (π.a ≫ Q.toBase)
    have hq_map : yoneda.map q = π.a ≫ Q.toBase := yoneda.map_preimage _
    change Surjective q
    refine ⟨fun x => ?_⟩
    obtain ⟨W, hWs, u₀_pt, hu₀W, hu₀_eq⟩ :=
      hs (dmFiniteTypeProperStacks.pointOfScheme X.X T t x)
    let i : s := ⟨W, hWs⟩
    let v : V i := ⟨u₀_pt, hu₀W⟩
    let u_pt : U.left := (Limits.Sigma.ι V i).base v
    have hφu : φ.base u_pt = u₀_pt := by
      change (Limits.Sigma.ι V i ≫ φ).base v = u₀_pt
      simp only [φ, Limits.Sigma.ι_comp_desc]
      rfl
    have hpt_eq : StackPoints.ofScheme p.left u_pt = StackPoints.ofScheme p₀ u₀_pt := by
      rw [← hφu]
      refine Quot.sound ⟨Spec (U.left.residueField u_pt),
        ⟨U.left.residueField u_pt, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (φ.residueFieldMap u_pt), ⟨?_⟩⟩
      let c := U.left.fromSpecResidueField u_pt
      have hcomm : Spec.map (φ.residueFieldMap u_pt) ≫ U₀.fromSpecResidueField (φ.base u_pt) =
          c ≫ φ :=
        φ.SpecMap_residueFieldMap_fromSpecResidueField u_pt
      let y₀ := (p₀.app (.mk (Opposite.op U₀))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      let e_id := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (Opposite.op (Spec (U.left.residueField u_pt)))))).app
        ((X.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
          ((p_left.app (.mk (Opposite.op U.left))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left ⟶ U.left)) from ⟨⟨𝟙 U.left⟩⟩)))
      let e_comp₁ := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp
        φ.op.toLoc c.op.toLoc)).app y₀
      let e_comp₂ := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp
        (U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc
        (Spec.map (φ.residueFieldMap u_pt)).op.toLoc)).app y₀
      have hφ_obj : ((schemeStack U₀).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩) =
          (show ULift.{u + 1} (Discrete (U.left ⟶ U₀)) from ⟨⟨φ⟩⟩) := by
        apply pt_injective
        change φ ≫ 𝟙 U₀ = φ
        exact Category.comp_id φ
      let e_nat := (Cat.Hom.toNatIso (p₀.naturality φ.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      have hφ_id : ((schemeStackMap φ).app (.mk (Opposite.op U.left))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left ⟶ U.left)) from ⟨⟨𝟙 U.left⟩⟩) =
          (show ULift.{u + 1} (Discrete (U.left ⟶ U₀)) from ⟨⟨φ⟩⟩) := by
        apply pt_injective
        change 𝟙 U.left ≫ φ = φ
        exact Category.id_comp φ
      have hEq_base : (p_left.app (.mk (Opposite.op U.left))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left ⟶ U.left)) from ⟨⟨𝟙 U.left⟩⟩) =
          (p₀.app (.mk (Opposite.op U.left))).toFunctor.obj
          (((schemeStack U₀).toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)) := by
        change (p₀.app (.mk (Opposite.op U.left))).toFunctor.obj
          (((schemeStackMap φ).app (.mk (Opposite.op U.left))).toFunctor.obj _) = _
        rw [hφ_id, hφ_obj]
      have hEq_mor : (φ.op.toLoc ≫ c.op.toLoc :
          LocallyDiscrete.mk (Opposite.op U₀) ⟶
            LocallyDiscrete.mk (Opposite.op (Spec (U.left.residueField u_pt)))) =
          (U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc ≫
            (Spec.map (φ.residueFieldMap u_pt)).op.toLoc := by
        have h1 : (φ.op.toLoc ≫ c.op.toLoc :
            LocallyDiscrete.mk (Opposite.op U₀) ⟶
              LocallyDiscrete.mk (Opposite.op (Spec (U.left.residueField u_pt)))) =
            (c ≫ φ).op.toLoc := rfl
        have h2 : ((U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc ≫
            (Spec.map (φ.residueFieldMap u_pt)).op.toLoc :
            LocallyDiscrete.mk (Opposite.op U₀) ⟶
              LocallyDiscrete.mk (Opposite.op (Spec (U.left.residueField u_pt)))) =
            (Spec.map (φ.residueFieldMap u_pt) ≫
              U₀.fromSpecResidueField (φ.base u_pt)).op.toLoc := rfl
        rw [h1, h2, hcomm]
      exact e_id ≪≫
        (X.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso
          ((eqToIso hEq_base) ≪≫ e_nat) ≪≫
        e_comp₁.symm ≪≫
        eqToIso (congrArg (fun m => (X.X.toSchPseudofunctor.map m).toFunctor.obj y₀) hEq_mor) ≪≫
        e_comp₂
    have hStackEq : StackPoints.ofScheme p.left u_pt = StackPoints.ofScheme t x :=
      hpt_eq.trans hu₀_eq
    obtain ⟨L, hL, iU, jT, -, hjT, ⟨eIso⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint p.left t u_pt x hStackEq
    let cObj : Limits.CategoricalPullback (p.left.app ⟨Opposite.op L⟩).toFunctor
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
  exact ⟨U, p, hU_aff, hu_lft, hp_et, hp_surj⟩

end HodgeAtoms.Stack
