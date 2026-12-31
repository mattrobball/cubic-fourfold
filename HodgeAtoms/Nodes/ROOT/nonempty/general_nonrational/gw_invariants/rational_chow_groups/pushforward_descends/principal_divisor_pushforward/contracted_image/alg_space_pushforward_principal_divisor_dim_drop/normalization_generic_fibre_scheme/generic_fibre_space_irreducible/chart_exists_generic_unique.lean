module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Basic
import TauCeti.Topology.Sober
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsStandardAffineStage
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Chart generic-uniqueness step: with `V` and `ψ` as in the chart-map step, generic
points of `V` lie over generic points of components of `X₁` and of the atlas `U`, whose images
in the normalization source are its unique generic point; since the target `M₂` is an algebraic
space, all generic points of `V` give the same point of `R.space`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_generic_unique"]
theorem normalizationGenericFibre_space_irreducible_chart_exists_generic_unique {K : Type u} [Field K]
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
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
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
    (hφ_dense : DenseRange (Points.map φ))
    (X₁ : Scheme.{u}) (hX₁red : AlgebraicGeometry.IsReduced X₁)
    (i₁ : X₁ ⟶ U) (hi₁ : IsOpenImmersion i₁)
    (f₁ : X₁ ⟶ B) (hf₁ : IsDominant f₁)
    (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
    (hpX₁ : LocallyOfFiniteType pX₁) (hpB : LocallyOfFiniteType pB)
    (hfp : f₁ ≫ pB = pX₁)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hX₁dim : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (ha₁E : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (V : Scheme.{u}) (ψ : yoneda.obj V ⟶ R.space) (q : V ⟶ X₁)
    (r : V ⟶ Spec (B.residueField (genericPoint B)))
    (hpull : IsPullback q r f₁ (B.fromSpecResidueField (genericPoint B)))
    (hcompat : ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj V).obj b),
          Nonempty ((R.objOf (ψ.app b z)).fst ≅
            ((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).app
              ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((yoneda.map (q ≫ i₁)).app b z)))) ∧
          (R.objOf (ψ.app b z)).snd =
            ULift.up (Discrete.mk ((yoneda.map r).app b z))) :
    ∀ v w : V, v ∈ genericPoints V → w ∈ genericPoints V →
      Points.map ψ (schemePoint V v) = Points.map ψ (schemePoint V w) := by
  classical
  intro v w hv hw
  -- Generic points of `V` map to generic points of the atlas `U`.
  have hugen : ∀ z : V, z ∈ genericPoints V → (q ≫ i₁) z ∈ genericPoints U := by
    intro z hz
    haveI : AlgebraicGeometry.Flat (B.fromSpecResidueField (genericPoint B)) :=
      Stacks.AlgebraicGeometry.flat_fromSpecResidueField_genericPoint B
    haveI : AlgebraicGeometry.Flat q := by
      rw [← hpull.isoPullback_hom_fst]
      exact Stacks.AlgebraicGeometry.flat_isoComp _ (by infer_instance)
    have h1 : q z ∈ genericPoints X₁ :=
      Stacks.AlgebraicGeometry.Scheme.Hom.mem_genericPoints_of_flat q hz
    haveI : AlgebraicGeometry.Flat i₁ := by
      have := hi₁
      infer_instance
    exact Stacks.AlgebraicGeometry.Scheme.Hom.mem_genericPoints_of_flat i₁ h1
  -- Their stack points in the normalization source are generic, hence equal.
  have hWprops := closedSubstack_inherits_stack_properties νM₁.source νM₁.sourceWhole
  haveI : QuasiSober (StackPoints νM₁.sourceWhole.W.toStack) :=
    stackPoints_quasiSober (νM₁.sourceWhole.W.toStackOver νM₁.source)
      ⟨hWprops.1, hWprops.2.1, hWprops.2.2⟩
  haveI : IrreducibleSpace (StackPoints νM₁.sourceWhole.W.toStack) :=
    νM₁.sourceWhole.irreducible
  have hξgen : ∀ z : V, z ∈ genericPoints V →
      StackPoints.ofScheme a ((q ≫ i₁) z) ∈
        genericPoints (StackPoints νM₁.sourceWhole.W.toStack) := by
    intro z hz
    have hnog : ∀ y : StackPoints νM₁.sourceWhole.W.toStack,
        y ⤳ StackPoints.ofScheme a ((q ≫ i₁) z) →
          y = StackPoints.ofScheme a ((q ≫ i₁) z) := by
      intro y hy
      obtain ⟨u', hu', hu'eq⟩ := etaleAtlas_lift_generization
        (νM₁.sourceWhole.W.toStackOver νM₁.source)
        ⟨hWprops.1, hWprops.2.1, hWprops.2.2⟩ a haE haS ((q ≫ i₁) z) y hy
      have hunique : u' = (q ≫ i₁) z :=
        TauCeti.mem_genericPoints_iff.mp (hugen z hz) u' hu'
      exact hu'eq.symm.trans (congrArg (StackPoints.ofScheme a) hunique)
    refine ⟨isIrreducible_singleton.closure, fun t ht hxt => ?_⟩
    have hgen := ht.isGenericPoint_genericPoint_closure
    have hxmem : StackPoints.ofScheme a ((q ≫ i₁) z) ∈ t :=
      hxt (subset_closure (Set.mem_singleton _))
    have heq : ht.genericPoint = StackPoints.ofScheme a ((q ≫ i₁) z) :=
      hnog _ (hgen.specializes (subset_closure hxmem))
    calc t ⊆ closure t := subset_closure
      _ = closure {ht.genericPoint} := hgen.def.symm
      _ = closure {StackPoints.ofScheme a ((q ≫ i₁) z)} := by rw [heq]
  have hξeq : StackPoints.ofScheme a ((q ≫ i₁) v) =
      StackPoints.ofScheme a ((q ≫ i₁) w) := by
    have hgen : ∀ z : V, z ∈ genericPoints V →
        IsGenericPoint (StackPoints.ofScheme a ((q ≫ i₁) z)) Set.univ := by
      intro z hz
      exact Set.eq_univ_of_forall fun y =>
        (hξgen z hz).2 (IrreducibleSpace.isIrreducible_univ _)
          (Set.subset_univ _) (Set.mem_univ y)
    exact rationalCycleBasisT0 (νM₁.sourceWhole.W.toStackOver νM₁.source)
      ⟨hWprops.1, hWprops.2.1, hWprops.2.2⟩ _ _
      ((hgen v hv).def.trans (hgen w hw).def.symm)
  -- The field object of the sourceWhole chart at `z` represents that stack point.
  have hrep : ∀ z : V,
      StackPoints.mk ⟨Spec (V.residueField z),
        ⟨V.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (a.app (.mk (op (Spec (V.residueField z))))).toFunctor.obj
          (ULift.up (Discrete.mk
            ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField z)))
              (V.fromSpecResidueField z))))⟩ =
        StackPoints.ofScheme a ((q ≫ i₁) z) := by
    intro z
    obtain ⟨t0⟩ : Nonempty (Spec (V.residueField z)) := inferInstance
    have hm : ∀ t : Spec (V.residueField z),
        (V.fromSpecResidueField z ≫ (q ≫ i₁)) t = (q ≫ i₁) z := by
      intro t
      simp
    rw [← hm t0, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    apply StackPoints.sound
    rw [StackPoints.rel_iff]
    refine ⟨Spec ((Spec (V.residueField z)).residueField t0),
      ⟨(Spec (V.residueField z)).residueField t0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (Spec (V.residueField z)).fromSpecResidueField t0,
      Spec.map ((V.fromSpecResidueField z ≫ (q ≫ i₁)).residueFieldMap t0), ⟨?_⟩⟩
    let F := νM₁.sourceWhole.W.toStack.toSchPseudofunctor
    let y := (a.app (.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))
    have hcomm : (Spec (V.residueField z)).fromSpecResidueField t0 ≫
          (V.fromSpecResidueField z ≫ (q ≫ i₁)) =
        Spec.map ((V.fromSpecResidueField z ≫ (q ≫ i₁)).residueFieldMap t0) ≫
          U.fromSpecResidueField ((V.fromSpecResidueField z ≫ (q ≫ i₁)) t0) :=
      ((V.fromSpecResidueField z ≫ (q ≫ i₁)).SpecMap_residueFieldMap_fromSpecResidueField
        t0).symm
    exact (F.map ((Spec (V.residueField z)).fromSpecResidueField t0).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (a.naturality
          (V.fromSpecResidueField z ≫ (q ≫ i₁)).op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 U)))) ≪≫
      ((Cat.Hom.toNatIso (F.mapComp (V.fromSpecResidueField z ≫ (q ≫ i₁)).op.toLoc
          ((Spec (V.residueField z)).fromSpecResidueField t0).op.toLoc)).app y).symm ≪≫
      eqToIso (congrArg (fun f => (F.map f).toFunctor.obj y)
        (congrArg (fun f => f.op.toLoc) hcomm)) ≪≫
      (Cat.Hom.toNatIso (F.mapComp
          (U.fromSpecResidueField ((V.fromSpecResidueField z ≫ (q ≫ i₁)) t0)).op.toLoc
          (Spec.map ((V.fromSpecResidueField z ≫ (q ≫ i₁)).residueFieldMap t0)).op.toLoc)).app y
  -- Hence the two chart objects become isomorphic over a common field spectrum.
  obtain ⟨Ωsp, hΩf, iΩ, jΩ, ⟨eW⟩⟩ :
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
        (i : L ⟶ Spec (V.residueField v)) (j : L ⟶ Spec (V.residueField w)),
        Nonempty (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((a.app (.mk (op (Spec (V.residueField v))))).toFunctor.obj
              (ULift.up (Discrete.mk
                ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField v)))
                  (V.fromSpecResidueField v)))))
          ≅ ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            ((a.app (.mk (op (Spec (V.residueField w))))).toFunctor.obj
              (ULift.up (Discrete.mk
                ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField w)))
                  (V.fromSpecResidueField w)))))) := by
    have hmk_eq : StackPoints.mk ⟨Spec (V.residueField v),
          ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (a.app (.mk (op (Spec (V.residueField v))))).toFunctor.obj
            (ULift.up (Discrete.mk
              ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField v)))
                (V.fromSpecResidueField v))))⟩ =
        StackPoints.mk ⟨Spec (V.residueField w),
          ⟨V.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (a.app (.mk (op (Spec (V.residueField w))))).toFunctor.obj
            (ULift.up (Discrete.mk
              ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField w)))
                (V.fromSpecResidueField w))))⟩ :=
      (hrep v).trans (hξeq.trans (hrep w).symm)
    have heqv : ∀ {a b : StackFieldPoint νM₁.sourceWhole.W.toStack.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
      intro a b h
      induction h with
      | rel a b hab => exact hab
      | refl a =>
        exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
      | symm a b _ ih =>
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | trans a b c _ _ ihab ihbc =>
        exact StackPoints.rel_iff.mpr
          (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
    exact StackPoints.rel_iff.mp (heqv (StackPoints.mk_eq_mk.mp hmk_eq))
  -- The first components of the fibre-product objects over `Ωsp` are isomorphic.
  have efst : Nonempty (((νM₁.source.X.toSchPseudofunctor).map iΩ.op.toLoc).toFunctor.obj
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source
              νM₁.sourceWhole.W).left).app (.mk (op (Spec (V.residueField v))))).toFunctor.obj
          (ULift.up (Discrete.mk
            ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField v)))
              (V.fromSpecResidueField v)))))
      ≅ ((νM₁.source.X.toSchPseudofunctor).map jΩ.op.toLoc).toFunctor.obj
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source
              νM₁.sourceWhole.W).left).app (.mk (op (Spec (V.residueField w))))).toFunctor.obj
          (ULift.up (Discrete.mk
            ((yoneda.map (q ≫ i₁)).app (op (Spec (V.residueField w)))
              (V.fromSpecResidueField w)))))) := by
    exact ⟨((ClosedSubstack.inclusionOver νM₁.source
      νM₁.sourceWhole.W).left.app (.mk (op Ωsp))).toFunctor.mapIso eW⟩
  -- The second components over `Ωsp` agree: both are the generic point of `B`.
  have hKB : iΩ ≫ (V.fromSpecResidueField v ≫ r) =
      jΩ ≫ (V.fromSpecResidueField w ≫ r) := by
    -- The two composites to `M₂` agree: both factor through `φ` at the two chart objects,
    -- which become isomorphic over `Ωsp` by `eW`.
    have eΩ : ((a.app (.mk (op Ωsp))).toFunctor.obj
          (ULift.up (Discrete.mk (iΩ ≫ (V.fromSpecResidueField v ≫ (q ≫ i₁)))))) ≅
        ((a.app (.mk (op Ωsp))).toFunctor.obj
          (ULift.up (Discrete.mk (jΩ ≫ (V.fromSpecResidueField w ≫ (q ≫ i₁)))))) :=
      (Cat.Hom.toNatIso (a.naturality iΩ.op.toLoc)).app
          (ULift.up (Discrete.mk (V.fromSpecResidueField v ≫ (q ≫ i₁)))) ≪≫ eW ≪≫
        ((Cat.Hom.toNatIso (a.naturality jΩ.op.toLoc)).app
          (ULift.up (Discrete.mk (V.fromSpecResidueField w ≫ (q ≫ i₁))))).symm
    have eM2 := ((((ClosedSubstack.inclusionOver νM₁.source
          νM₁.sourceWhole.W).left.vcomp
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).vcomp
        gStack.left).app (.mk (op Ωsp))).toFunctor.mapIso eΩ
    have hφeq : φ.app (op Ωsp) (iΩ ≫ (V.fromSpecResidueField v ≫ (q ≫ i₁))) =
        φ.app (op Ωsp) (jΩ ≫ (V.fromSpecResidueField w ≫ (q ≫ i₁))) := by
      rw [hφ]
      exact hom_eq M₂.left.obj eM2.hom
    have hnat : ∀ (T : Scheme.{u}) (s : T ⟶ Ωsp) (t : Ωsp ⟶ U),
        φ.app (op T) (s ≫ t) =
          M₂.left.obj.map s.op (φ.app (op Ωsp) t) := by
      intro T s t
      exact ConcreteCategory.congr_hom (φ.naturality s.op) t
    have step : ∀ (z : V) (i : Ωsp ⟶ Spec (V.residueField z)),
        yoneda.map (i ≫ (V.fromSpecResidueField z ≫ r)) ≫
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) =
          yoneda.map (i ≫ (V.fromSpecResidueField z ≫ (q ≫ i₁))) ≫ φ := by
      intro z i
      calc yoneda.map (i ≫ (V.fromSpecResidueField z ≫ r)) ≫
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
          = yoneda.map i ≫ yoneda.map (V.fromSpecResidueField z ≫ r) ≫
              yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB := by
            simp [yoneda.map_comp]
        _ = yoneda.map i ≫ yoneda.map (V.fromSpecResidueField z ≫ (q ≫ f₁)) ≫ jB := by
            congr 1
            rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, ← hpull.w]
        _ = yoneda.map i ≫ yoneda.map (V.fromSpecResidueField z ≫ (q ≫ i₁)) ≫ φ := by
            simp only [yoneda.map_comp, Category.assoc, ← hsq.w]
        _ = yoneda.map (i ≫ (V.fromSpecResidueField z ≫ (q ≫ i₁))) ≫ φ := by
            simp [yoneda.map_comp]
    have hpres : yoneda.map (iΩ ≫ (V.fromSpecResidueField v ≫ r)) ≫
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) =
        yoneda.map (jΩ ≫ (V.fromSpecResidueField w ≫ r)) ≫
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) := by
      rw [step v iΩ, step w jΩ]
      ext b x
      show φ.app b (x ≫ (iΩ ≫ (V.fromSpecResidueField v ≫ (q ≫ i₁)))) =
        φ.app b (x ≫ (jΩ ≫ (V.fromSpecResidueField w ≫ (q ≫ i₁))))
      rw [hnat b.unop x, hnat b.unop x, hφeq]
    haveI : Mono jB :=
      MorphismProperty.presheaf_mono_of_le (P := @AlgebraicGeometry.IsOpenImmersion.{u}) (by
        intro X Y f hf
        haveI := hf
        exact AlgebraicGeometry.IsOpenImmersion.mono f) hjB_open
    have hpres2 : yoneda.map (iΩ ≫ (V.fromSpecResidueField v ≫ r)) ≫
          yoneda.map (B.fromSpecResidueField (genericPoint B)) =
        yoneda.map (jΩ ≫ (V.fromSpecResidueField w ≫ r)) ≫
          yoneda.map (B.fromSpecResidueField (genericPoint B)) := by
      rw [← Category.assoc, ← Category.assoc] at hpres
      exact (cancel_mono jB).mp hpres
    rw [← yoneda.map_comp, ← yoneda.map_comp] at hpres2
    have hcomp : (iΩ ≫ (V.fromSpecResidueField v ≫ r)) ≫
          B.fromSpecResidueField (genericPoint B) =
        (jΩ ≫ (V.fromSpecResidueField w ≫ r)) ≫ B.fromSpecResidueField (genericPoint B) :=
      CategoryTheory.Functor.Faithful.map_injective hpres2
    exact (cancel_mono (B.fromSpecResidueField (genericPoint B))).mp hcomp
  -- Therefore the points of `R.space` over `Ωsp` agree.
  have hR : R.space.map iΩ.op
        (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)) =
      R.space.map jΩ.op
        (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)) := by
    have hptv : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
        (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)))) =
      R.space.map iΩ.op
        (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)) := by
      rw [R.pointOf_restrict, R.pointOf_objOf]
    have hptw : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
        (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))) =
      R.space.map jΩ.op
        (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)) := by
      rw [R.pointOf_restrict, R.pointOf_objOf]
    have hfst : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)))).fst ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))).fst) := by
      obtain ⟨e1⟩ := (hcompat (op (Spec (V.residueField v))) (V.fromSpecResidueField v)).1
      obtain ⟨e2⟩ := (hcompat (op (Spec (V.residueField w))) (V.fromSpecResidueField w)).1
      obtain ⟨ee⟩ := efst
      exact ⟨((νM₁.source.X.toSchPseudofunctor.map iΩ.op.toLoc).toFunctor.mapIso e1) ≪≫ ee ≪≫
        ((νM₁.source.X.toSchPseudofunctor.map jΩ.op.toLoc).toFunctor.mapIso e2.symm)⟩
    have hsnd : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)))).snd ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))).snd) := by
      refine ⟨eqToIso ?_⟩
      have hsndv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
            (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)))).snd =
          ((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
            iΩ.op.toLoc).toFunctor.obj
            (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v))).snd :=
        rfl
      have hsndw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
            (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))).snd =
          ((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
            jΩ.op.toLoc).toFunctor.obj
            (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w))).snd :=
        rfl
      rw [hsndv, hsndw,
        (hcompat (op (Spec (V.residueField v))) (V.fromSpecResidueField v)).2,
        (hcompat (op (Spec (V.residueField w))) (V.fromSpecResidueField w)).2]
      exact congrArg (fun g : Ωsp ⟶ Spec (B.residueField (genericPoint B)) =>
        ULift.up (Discrete.mk g)) hKB
    obtain ⟨ef⟩ := hfst
    obtain ⟨es⟩ := hsnd
    have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v)))) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))) :=
      CategoryTheory.Limits.CategoricalPullback.mkIso ef es (by
        have hsub : ∀ {a b : (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.obj
            (.mk (op Ωsp))}, Subsingleton (a ⟶ b) :=
          fun {a b} => ⟨fun h₁ h₂ => by rcases h₁ with ⟨h₁⟩; rcases h₂ with ⟨h₂⟩; rfl⟩
        exact (hsub (a := _) (b := _)).elim _ _)
    have hiv : Nonempty (R.objOf (R.space.map iΩ.op
          (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v))) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ iΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v))))) :=
      (R.pointOf_eq_iff).mp (by rw [R.pointOf_objOf, hptv])
    have hiw : Nonempty (R.objOf (R.space.map jΩ.op
          (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w))) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ jΩ.op).obj
          (R.objOf (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w))))) :=
      (R.pointOf_eq_iff).mp (by rw [R.pointOf_objOf, hptw])
    obtain ⟨evi⟩ := hiv
    obtain ⟨ewi⟩ := hiw
    rw [← R.pointOf_objOf (R.space.map iΩ.op
        (ψ.app (op (Spec (V.residueField v))) (V.fromSpecResidueField v))),
      ← R.pointOf_objOf (R.space.map jΩ.op
        (ψ.app (op (Spec (V.residueField w))) (V.fromSpecResidueField w)))]
    exact (R.pointOf_eq_iff).2 ⟨evi ≪≫ hiso ≪≫ ewi.symm⟩
  rw [schemePoint_eq, Points.map_mk, schemePoint_eq, Points.map_mk]
  exact Points.sound ⟨Ωsp, hΩf, iΩ, jΩ, hR⟩

end HodgeAtoms.Stack
