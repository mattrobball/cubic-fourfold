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
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Chart surjectivity step: with `V` and `ψ` as in the chart-map step, every field point
of `R.space` lifts through the étale atlas of the normalization source, over the generic point
of `B`, to a point of `X₁` and hence of `V`; so `ψ` is surjective on points. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.chart_exists_surjective"]
theorem normalizationGenericFibre_space_irreducible_chart_exists_surjective {K : Type u} [Field K]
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
    Function.Surjective (Points.map ψ) := by
  classical
  intro p
  induction p using Points.ind with
  | mk a =>
    obtain ⟨S, hS, z⟩ := a
    -- Abbreviations for the composite `U -> M₂` and the generic-point map to `M₂`.
    let inclS : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.StrongTrans
        νM₁.source.X.toSchPseudofunctor :=
      (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
    let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
      show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
    let fcomp : νM₁.source.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
    let tκ : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
    let aS : (schemeStack U).toSchPseudofunctor.StrongTrans
        νM₁.source.X.toSchPseudofunctor := a.vcomp inclS
    let leftassoc : (schemeStack U).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
      ((a.vcomp inclS).vcomp iν.left).vcomp gStack.left
    -- The first component of the fibre-product object of `z`, as an object of the whole
    -- substack `sourceWhole` (which is whole, so every source object comes from it).
    let sW : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ :=
      ⟨(R.objOf z).fst, by rw [νM₁.source_is_whole]; trivial⟩
    have hsW_incl : (inclS.app ⟨op S⟩).toFunctor.obj sW = (R.objOf z).fst := rfl
    -- The second component of the fibre-product object of `z`, as a scheme point.
    let sndMapS : S ⟶ Spec (B.residueField (genericPoint B)) :=
      pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) (R.objOf z).snd
    -- Restricting the second component along `s : T ⟶ S` gives the composite point.
    have hsnd_eq : ∀ {T : Scheme.{u}} (s : T ⟶ S),
        ((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
            s.op.toLoc).toFunctor.obj (R.objOf z).snd =
          ULift.up (Discrete.mk (s ≫ sndMapS)) := by
      intro T s
      apply pt_injective (P := yoneda.obj (Spec (B.residueField (genericPoint B))))
      exact pt_map (yoneda.obj (Spec (B.residueField (genericPoint B)))) s (R.objOf z).snd
    -- The étale surjective atlas `a` is surjective on stack points (smooth atlas assembly).
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) a := by
      refine ⟨haE.1, haE.2.1, fun T t => ?_⟩
      obtain ⟨R₁, π, hπ⟩ := haE.2.2 T t
      exact ⟨R₁, π, by letI := hπ; infer_instance⟩
    let A : SmoothAtlas νM₁.sourceWhole.W.toStack.toSchPseudofunctor :=
      { U := U, map := a, isSmooth := hsmooth, isSurjective := haS }
    obtain ⟨u, hu⟩ := smoothAtlas_pointOfScheme_surjective νM₁.sourceWhole.W.toStack A
      (StackPoints.mk ⟨S, hS, sW⟩)
    have hu' : StackPoints.ofScheme a u = StackPoints.mk ⟨S, hS, sW⟩ := by
      have h : dmFiniteTypeProperStacks.pointOfScheme νM₁.sourceWhole.W.toStack U a u =
          StackPoints.mk ⟨S, hS, sW⟩ := hu
      rwa [dmFiniteTypeProperStacks_pointOfScheme] at h
    -- The residue-field representative of `ofScheme a u`.
    have hrep : StackPoints.mk ⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (a.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (U.fromSpecResidueField u)))⟩ =
        StackPoints.ofScheme a u := by
      obtain ⟨t0⟩ : Nonempty (Spec (U.residueField u)) := inferInstance
      have hm : ∀ t : Spec (U.residueField u), (U.fromSpecResidueField u) t = u := by
        intro t
        simp
      conv_rhs => rw [← hm t0]
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      apply StackPoints.sound
      rw [StackPoints.rel_iff]
      refine ⟨Spec ((Spec (U.residueField u)).residueField t0),
        ⟨(Spec (U.residueField u)).residueField t0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Spec (U.residueField u)).fromSpecResidueField t0,
        Spec.map ((U.fromSpecResidueField u).residueFieldMap t0), ⟨?_⟩⟩
      let F := νM₁.sourceWhole.W.toStack.toSchPseudofunctor
      let y := (a.app (.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))
      have hcomm : (Spec (U.residueField u)).fromSpecResidueField t0 ≫
            U.fromSpecResidueField u =
          Spec.map ((U.fromSpecResidueField u).residueFieldMap t0) ≫
            U.fromSpecResidueField ((U.fromSpecResidueField u) t0) :=
        ((U.fromSpecResidueField u).SpecMap_residueFieldMap_fromSpecResidueField t0).symm
      exact (F.map ((Spec (U.residueField u)).fromSpecResidueField t0).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (a.naturality
            (U.fromSpecResidueField u).op.toLoc)).app
              (ULift.up (Discrete.mk (𝟙 U)))) ≪≫
        ((Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField u).op.toLoc
          ((Spec (U.residueField u)).fromSpecResidueField t0).op.toLoc)).app y).symm ≪≫
        eqToIso (congrArg (fun f => (F.map f).toFunctor.obj y)
          (congrArg (fun f => f.op.toLoc) hcomm)) ≪≫
        (Cat.Hom.toNatIso (F.mapComp
          (U.fromSpecResidueField ((U.fromSpecResidueField u) t0)).op.toLoc
          (Spec.map ((U.fromSpecResidueField u).residueFieldMap t0)).op.toLoc)).app y
    -- Equality of stack points collapses to a single common field spectrum.
    have hcollapse : ∀ {p q : StackFieldPoint νM₁.sourceWhole.W.toStack.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel p q → StackPoints.Rel p q := by
      intro p q h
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
    obtain ⟨Ω, hΩ, iΩ, jΩ, ⟨eW⟩⟩ :
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
          (i : L ⟶ Spec (U.residueField u)) (j : L ⟶ S),
          Nonempty (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
              ((a.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (U.fromSpecResidueField u))))
            ≅ ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj sW) := by
      have hmk : StackPoints.mk ⟨Spec (U.residueField u),
            ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (a.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (U.fromSpecResidueField u)))⟩ =
          StackPoints.mk ⟨S, hS, sW⟩ := hrep.trans hu'
      exact StackPoints.rel_iff.mp (hcollapse (StackPoints.mk_eq_mk.mp hmk))
    -- Compatibility key: an atlas object and `sW` becoming isomorphic over `T` forces
    -- the corresponding `U`-point and `B`-point to have the same image in `M₂`.
    have hφkey : ∀ (T : Scheme.{u}) (i : T ⟶ Spec (U.residueField u)) (j : T ⟶ S),
        Nonempty (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((a.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (U.fromSpecResidueField u))))
          ≅ ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj sW) →
        φ.app (op T) (i ≫ U.fromSpecResidueField u) =
          jB.app (op T) ((j ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)) := by
      intro T i j hne
      obtain ⟨e⟩ := hne
      have hpt_hom : ∀ {W : Scheme.{u}}
          (η : (schemeStack W).toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor) (S' : Scheme.{u})
          (y : (yoneda.obj W).obj (op S')),
          (homOfStrongTrans η).app (op S') y =
            pt M₂.left.obj
              ((η.app ⟨op S'⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op S')).symm y)) := by
        intro W η S' y
        simp only [homOfStrongTrans, HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
        rfl
      have hφapp : ∀ (S' : Scheme.{u}) (y : S' ⟶ U),
          (homOfStrongTrans (aS.vcomp fcomp)).app (op S') y = φ.app (op S') y := by
        intro S' y
        have e := CategoryTheory.Pseudofunctor.StrongTrans.associator aS
          (show νM₁.source.X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from iν.left)
          (show (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from gStack.left)
        have hpt : pt M₂.left.obj (((aS.vcomp fcomp).app ⟨op S'⟩).toFunctor.obj ⟨⟨y⟩⟩) =
            pt M₂.left.obj ((leftassoc.app ⟨op S'⟩).toFunctor.obj ⟨⟨y⟩⟩) :=
          Pseudofunctor.ofPresheaf.eq_of_hom ((e.inv.as.app ⟨op S'⟩).toNatTrans.app ⟨⟨y⟩⟩)
        calc (homOfStrongTrans (aS.vcomp fcomp)).app (op S') y
            = pt M₂.left.obj
                (((aS.vcomp fcomp).app ⟨op S'⟩).toFunctor.obj ⟨⟨y⟩⟩) := hpt_hom _ _ _
          _ = pt M₂.left.obj ((leftassoc.app ⟨op S'⟩).toFunctor.obj ⟨⟨y⟩⟩) := hpt
          _ = (homOfStrongTrans leftassoc).app (op S') y := (hpt_hom leftassoc S' y).symm
          _ = φ.app (op S') y := by
              have hh : homOfStrongTrans leftassoc = φ := hφ.symm
              rw [hh]
      have htκ : homOfStrongTrans tκ =
          yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB := by
        ext S' y
        rfl
      -- The isomorphism in `M₂` over `T` between the atlas composite and the generic map.
      have ea : (a.app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (i ≫ U.fromSpecResidueField u))) ≅
          ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((a.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (U.fromSpecResidueField u)))) :=
        (Cat.Hom.toNatIso (a.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (U.fromSpecResidueField u)))
      have eb : (inclS.app ⟨op T⟩).toFunctor.obj
            ((a.app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (i ≫ U.fromSpecResidueField u)))) ≅
          ((νM₁.source.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (R.objOf z).fst) :=
        (inclS.app ⟨op T⟩).toFunctor.mapIso ea ≪≫
          (inclS.app ⟨op T⟩).toFunctor.mapIso e ≪≫
          (Cat.Hom.toNatIso (inclS.naturality j.op.toLoc)).app sW ≪≫
          eqToIso (congrArg ((νM₁.source.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj)
            hsW_incl)
      have ec : ((aS.vcomp fcomp).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (i ≫ U.fromSpecResidueField u))) ≅
          (tκ.app ⟨op T⟩).toFunctor.obj
            (((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
              j.op.toLoc).toFunctor.obj (R.objOf z).snd) :=
        (fcomp.app ⟨op T⟩).toFunctor.mapIso eb ≪≫
          (Cat.Hom.toNatIso (fcomp.naturality j.op.toLoc)).app (R.objOf z).fst ≪≫
          ((StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
            (R.objOf z).iso ≪≫
          ((Cat.Hom.toNatIso (tκ.naturality j.op.toLoc)).app (R.objOf z).snd).symm
      have hpt1 : φ.app (op T) (i ≫ U.fromSpecResidueField u) =
          pt M₂.left.obj (((aS.vcomp fcomp).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (i ≫ U.fromSpecResidueField u)))) := by
        rw [← hφapp T (i ≫ U.fromSpecResidueField u)]
        exact hpt_hom (aS.vcomp fcomp) T (i ≫ U.fromSpecResidueField u)
      have hpt2 : pt M₂.left.obj ((tκ.app ⟨op T⟩).toFunctor.obj
            (((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
              j.op.toLoc).toFunctor.obj (R.objOf z).snd)) =
          jB.app (op T) ((j ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)) := by
        rw [hsnd_eq j]
        calc pt M₂.left.obj ((tκ.app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (j ≫ sndMapS))))
            = (homOfStrongTrans tκ).app (op T) (j ≫ sndMapS) :=
              (hpt_hom tκ T (j ≫ sndMapS)).symm
          _ = jB.app (op T) ((j ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)) := by
              rw [htκ]
              rfl
      exact hpt1.trans ((hom_eq M₂.left.obj ec.hom).trans hpt2)
    -- Hence the scheme points of `u` and of the generic point of `B` agree in `M₂`.
    have hpBeq : Points.map φ (schemePoint U u) =
        Points.map jB (schemePoint B (genericPoint B)) := by
      rw [schemePoint_eq, schemePoint_eq, Points.map_mk, Points.map_mk]
      apply points_mk_eq_iff.mpr
      refine ⟨Ω, hΩ, iΩ, jΩ ≫ sndMapS, ?_⟩
      have e1 : M₂.left.obj.map iΩ.op
            (φ.app (op (Spec (U.residueField u))) (U.fromSpecResidueField u)) =
          φ.app (op Ω) (iΩ ≫ U.fromSpecResidueField u) :=
        (NatTrans.naturality_apply φ iΩ.op (U.fromSpecResidueField u)).symm
      have e2 : M₂.left.obj.map (jΩ ≫ sndMapS).op
            (jB.app (op (Spec (B.residueField (genericPoint B))))
              (B.fromSpecResidueField (genericPoint B))) =
          jB.app (op Ω) ((jΩ ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)) :=
        (NatTrans.naturality_apply jB (jΩ ≫ sndMapS).op
          (B.fromSpecResidueField (genericPoint B))).symm
      show M₂.left.obj.map iΩ.op _ = M₂.left.obj.map (jΩ ≫ sndMapS).op _
      rw [e1, e2, hφkey Ω iΩ jΩ ⟨eW⟩]
    obtain ⟨qX, hqX1⟩ := exists_points_lift_of_isPullback hsq
      (EtaleAtlas.of_isIso (𝟙 (yoneda.obj X₁))) (schemePoint U u)
      (schemePoint B (genericPoint B)) hpBeq
    have hqX2 : Points.map (yoneda.map f₁) qX = schemePoint B (genericPoint B) := by
      apply pointsMap_injective_of_presheaf_isOpenImmersion hjB_open
      calc Points.map jB (Points.map (yoneda.map f₁) qX)
          = Points.map (yoneda.map f₁ ≫ jB) qX := (pointsMap_comp _ _ _).symm
        _ = Points.map (yoneda.map i₁ ≫ φ) qX := by rw [hsq.w]
        _ = Points.map φ (Points.map (yoneda.map i₁) qX) := pointsMap_comp _ _ _
        _ = Points.map φ (schemePoint U u) := by
            have h1 : Points.map (yoneda.map i₁) qX = schemePoint U u := by
              simpa using hqX1
            rw [h1]
        _ = Points.map jB (schemePoint B (genericPoint B)) := hpBeq
    have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
      intro T p
      obtain ⟨ξp, rfl⟩ := Points.exists_rep p
      obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξp.isSpecOfField
      let s : ξp.S := Classical.choice hne
      let m : ξp.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξp.x)
      refine ⟨m s, ?_⟩
      rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
      apply Points.sound
      refine ⟨Spec (ξp.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        ξp.S.fromSpecResidueField s, ?_⟩
      simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
    obtain ⟨x, hx⟩ := hschemePoint_surj X₁ qX
    have hfx : f₁ x = genericPoint B := by
      apply schemePoint_injective B
      calc schemePoint B (f₁ x) = Points.map (yoneda.map f₁) (schemePoint X₁ x) :=
            (schemePoint_map f₁ x).symm
        _ = Points.map (yoneda.map f₁) qX := by rw [hx]
        _ = schemePoint B (genericPoint B) := hqX2
    have hix : i₁ x = u := by
      apply schemePoint_injective U
      calc schemePoint U (i₁ x) = Points.map (yoneda.map i₁) (schemePoint X₁ x) :=
            (schemePoint_map i₁ x).symm
        _ = Points.map (yoneda.map i₁) qX := by rw [hx]
        _ = schemePoint U u := by simpa using hqX1
    subst hix
    -- The point of `V` over the residue field of `x`, from the pullback square.
    -- The second component is the residue-field map, transported along `f₁ x = genericPoint B`.
    let uκ : Spec (X₁.residueField x) ⟶ Spec (B.residueField (genericPoint B)) :=
      Spec.map (f₁.residueFieldMap x) ≫
        eqToHom (congrArg (fun y : B => Spec (B.residueField y)) hfx)
    have huκgen : uκ ≫ B.fromSpecResidueField (genericPoint B) =
        Spec.map (f₁.residueFieldMap x) ≫ B.fromSpecResidueField (f₁ x) := by
      have key : ∀ y : B, ∀ h : y = genericPoint B,
          (eqToHom (congrArg (fun t : B => Spec (B.residueField t)) h)) ≫
            B.fromSpecResidueField (genericPoint B) = B.fromSpecResidueField y := by
        intro y h
        subst h
        simp
      simp only [uκ, Category.assoc]
      rw [key (f₁ x) hfx]
    have hSpecMap : X₁.fromSpecResidueField x ≫ f₁ =
        uκ ≫ B.fromSpecResidueField (genericPoint B) :=
      (f₁.SpecMap_residueFieldMap_fromSpecResidueField x).symm.trans huκgen.symm
    let vκ : Spec (X₁.residueField x) ⟶ V :=
      hpull.lift (X₁.fromSpecResidueField x) uκ hSpecMap
    have hvq : vκ ≫ q = X₁.fromSpecResidueField x := hpull.lift_fst _ _ _
    have hvr : vκ ≫ r = uκ := hpull.lift_snd _ _ _
    refine ⟨Points.mk ⟨Spec (X₁.residueField x),
      ⟨X₁.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, vκ⟩, ?_⟩
    rw [Points.map_mk]
    -- A common field spectrum for the atlas object at `x` and `sW`.
    have hSpecMap_i1 : X₁.fromSpecResidueField x ≫ i₁ =
        Spec.map (i₁.residueFieldMap x) ≫ U.fromSpecResidueField (i₁ x) :=
      (i₁.SpecMap_residueFieldMap_fromSpecResidueField x).symm
    have hrepκ : StackPoints.mk ⟨Spec (X₁.residueField x),
        ⟨X₁.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (a.app ⟨op (Spec (X₁.residueField x))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (X₁.fromSpecResidueField x ≫ i₁)))⟩ =
        StackPoints.mk ⟨S, hS, sW⟩ := by
      have h1 : StackPoints.mk ⟨Spec (X₁.residueField x),
          ⟨X₁.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (a.app ⟨op (Spec (X₁.residueField x))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (X₁.fromSpecResidueField x ≫ i₁)))⟩ =
          StackPoints.mk ⟨Spec (U.residueField (i₁ x)),
            ⟨U.residueField (i₁ x), Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (a.app ⟨op (Spec (U.residueField (i₁ x)))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (U.fromSpecResidueField (i₁ x))))⟩ := by
        obtain ⟨t0⟩ : Nonempty (Spec (X₁.residueField x)) := inferInstance
        apply StackPoints.sound
        rw [StackPoints.rel_iff]
        refine ⟨Spec ((Spec (X₁.residueField x)).residueField t0),
          ⟨(Spec (X₁.residueField x)).residueField t0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Spec (X₁.residueField x)).fromSpecResidueField t0,
          (Spec (X₁.residueField x)).fromSpecResidueField t0 ≫
            Spec.map (i₁.residueFieldMap x), ⟨?_⟩⟩
        have hcomm : (Spec (X₁.residueField x)).fromSpecResidueField t0 ≫
              (X₁.fromSpecResidueField x ≫ i₁) =
            ((Spec (X₁.residueField x)).fromSpecResidueField t0 ≫
              Spec.map (i₁.residueFieldMap x)) ≫ U.fromSpecResidueField (i₁ x) := by
          rw [hSpecMap_i1, Category.assoc]
        exact ((Cat.Hom.toNatIso (a.naturality
            ((Spec (X₁.residueField x)).fromSpecResidueField t0).op.toLoc)).app
              (ULift.up (Discrete.mk (X₁.fromSpecResidueField x ≫ i₁)))).symm ≪≫
          eqToIso (congrArg (fun m =>
            (a.app ⟨op (Spec ((Spec (X₁.residueField x)).residueField t0))⟩).toFunctor.obj
              (ULift.up (Discrete.mk m))) hcomm) ≪≫
          (Cat.Hom.toNatIso (a.naturality
            (((Spec (X₁.residueField x)).fromSpecResidueField t0 ≫
              Spec.map (i₁.residueFieldMap x)).op.toLoc))).app
            (ULift.up (Discrete.mk (U.fromSpecResidueField (i₁ x))))
      rw [h1, hrep, hu']
    obtain ⟨Ω', hΩ', i'κ, j', ⟨eW'⟩⟩ :
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
          (i : L ⟶ Spec (X₁.residueField x)) (j : L ⟶ S),
          Nonempty (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
              ((a.app ⟨op (Spec (X₁.residueField x))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (X₁.fromSpecResidueField x ≫ i₁))))
            ≅ ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj sW) :=
      StackPoints.rel_iff.mp (hcollapse (StackPoints.mk_eq_mk.mp hrepκ))
    apply Points.sound
    refine ⟨Ω', hΩ', i'κ, j', ?_⟩
    -- The points of `R.space` over `Ω'` agree: first components by `eW'`, second by
    -- the compatibility key and `jB` a monomorphism.
    have hptv : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
        (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ))) =
      R.space.map i'κ.op (ψ.app (op (Spec (X₁.residueField x))) vκ) := by
      rw [R.pointOf_restrict, R.pointOf_objOf]
    have hptz : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj
        (R.objOf z)) = R.space.map j'.op z := by
      rw [R.pointOf_restrict, R.pointOf_objOf]
    have hfst : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
          (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ))).fst ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj (R.objOf z)).fst) := by
      obtain ⟨e1⟩ := (hcompat (op (Spec (X₁.residueField x))) vκ).1
      have hκ : (yoneda.map (q ≫ i₁)).app (op (Spec (X₁.residueField x))) vκ =
          X₁.fromSpecResidueField x ≫ i₁ := by
        show vκ ≫ (q ≫ i₁) = X₁.fromSpecResidueField x ≫ i₁
        rw [← Category.assoc, hvq]
      rw [hκ] at e1
      exact ⟨((νM₁.source.X.toSchPseudofunctor.map i'κ.op.toLoc).toFunctor.mapIso e1) ≪≫
        ((Cat.Hom.toNatIso (inclS.naturality i'κ.op.toLoc)).app
          ((a.app ⟨op (Spec (X₁.residueField x))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (X₁.fromSpecResidueField x ≫ i₁))))).symm ≪≫
        (inclS.app ⟨op Ω'⟩).toFunctor.mapIso eW' ≪≫
        (Cat.Hom.toNatIso (inclS.naturality j'.op.toLoc)).app sW ≪≫
        eqToIso (congrArg ((νM₁.source.X.toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj)
          hsW_incl)⟩
    have hmorph : i'κ ≫ uκ = j' ≫ sndMapS := by
      have eΩ' : ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map
            (i'κ ≫ Spec.map (i₁.residueFieldMap x)).op.toLoc).toFunctor.obj
            ((a.app ⟨op (Spec (U.residueField (i₁ x)))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (U.fromSpecResidueField (i₁ x))))) ≅
          ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map j'.op.toLoc).toFunctor.obj sW :=
        (Cat.Hom.toNatIso ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.mapComp
          (Spec.map (i₁.residueFieldMap x)).op.toLoc i'κ.op.toLoc)).app _ ≪≫
          (((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i'κ.op.toLoc).toFunctor.mapIso
            ((Cat.Hom.toNatIso (a.naturality
              (Spec.map (i₁.residueFieldMap x)).op.toLoc)).app
                (ULift.up (Discrete.mk (U.fromSpecResidueField (i₁ x))))).symm) ≪≫
          eqToIso (congrArg (fun m =>
            ((νM₁.sourceWhole.W.toStack).toSchPseudofunctor.map i'κ.op.toLoc).toFunctor.obj
              ((a.app ⟨op (Spec (X₁.residueField x))⟩).toFunctor.obj
                (ULift.up (Discrete.mk m)))) hSpecMap_i1.symm) ≪≫ eW'
      have hφΩ' := hφkey Ω' (i'κ ≫ Spec.map (i₁.residueFieldMap x)) j' ⟨eΩ'⟩
      have harg : (i'κ ≫ Spec.map (i₁.residueFieldMap x)) ≫ U.fromSpecResidueField (i₁ x) =
          i'κ ≫ X₁.fromSpecResidueField x ≫ i₁ := by
        rw [Category.assoc, ← hSpecMap_i1]
      rw [harg] at hφΩ'
      have hpb : φ.app (op Ω') (i'κ ≫ X₁.fromSpecResidueField x ≫ i₁) =
          jB.app (op Ω') (i'κ ≫ X₁.fromSpecResidueField x ≫ f₁) := by
        have h := congrArg (fun (θ : yoneda.obj X₁ ⟶ M₂.left.obj) =>
          θ.app (op Ω') (i'κ ≫ X₁.fromSpecResidueField x)) hsq.w
        simpa using h
      have hnat : ∀ (T : Scheme.{u}) (s : T ⟶ Ω') (t : Ω' ⟶ B),
          jB.app (op T) (s ≫ t) = M₂.left.obj.map s.op (jB.app (op Ω') t) :=
        fun T s t => ConcreteCategory.congr_hom (jB.naturality s.op) t
      have hBgen : i'κ ≫ X₁.fromSpecResidueField x ≫ f₁ =
          (j' ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B) := by
        haveI : Mono jB :=
          MorphismProperty.presheaf_mono_of_le (P := @AlgebraicGeometry.IsOpenImmersion.{u}) (by
            intro X Y f hf
            haveI := hf
            exact AlgebraicGeometry.IsOpenImmersion.mono f) hjB_open
        have hpres : yoneda.map (i'κ ≫ X₁.fromSpecResidueField x ≫ f₁) ≫ jB =
            yoneda.map ((j' ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)) ≫ jB := by
          ext b y
          show jB.app b (y ≫ (i'κ ≫ X₁.fromSpecResidueField x ≫ f₁)) =
            jB.app b (y ≫ ((j' ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B)))
          rw [hnat b.unop y, hnat b.unop y, ← hpb, hφΩ']
        have h2 := (cancel_mono jB).mp hpres
        exact CategoryTheory.Functor.Faithful.map_injective h2
      apply (cancel_mono (B.fromSpecResidueField (genericPoint B))).mp
      calc (i'κ ≫ uκ) ≫ B.fromSpecResidueField (genericPoint B)
          = i'κ ≫ X₁.fromSpecResidueField x ≫ f₁ := by
            rw [Category.assoc, ← hSpecMap]
        _ = (j' ≫ sndMapS) ≫ B.fromSpecResidueField (genericPoint B) := hBgen
    have hsnd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
          (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ))).snd =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj (R.objOf z)).snd := by
      have hsndv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
            (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ))).snd =
          ((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
            i'κ.op.toLoc).toFunctor.obj
            (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ)).snd :=
        rfl
      have hsndw : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj
            (R.objOf z)).snd =
          ((schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.map
            j'.op.toLoc).toFunctor.obj (R.objOf z).snd :=
        rfl
      have hrv : (yoneda.map r).app (op (Spec (X₁.residueField x))) vκ = uκ := hvr
      rw [hsndv, hsndw, (hcompat (op (Spec (X₁.residueField x))) vκ).2, hrv, hsnd_eq j']
      exact congrArg (fun g : Ω' ⟶ Spec (B.residueField (genericPoint B)) =>
        ULift.up (Discrete.mk g)) hmorph
    obtain ⟨ef⟩ := hfst
    have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
          (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ))) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj (R.objOf z)) :=
      CategoryTheory.Limits.CategoricalPullback.mkIso ef (eqToIso hsnd) (by
        have hsub : ∀ {a b : (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.obj
            (.mk (op Ω'))}, Subsingleton (a ⟶ b) :=
          fun {a b} => ⟨fun h₁ h₂ => by rcases h₁ with ⟨h₁⟩; rcases h₂ with ⟨h₂⟩; rfl⟩
        exact (hsub (a := _) (b := _)).elim _ _)
    have hiv : Nonempty (R.objOf (R.space.map i'κ.op
          (ψ.app (op (Spec (X₁.residueField x))) vκ)) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ i'κ.op).obj
          (R.objOf (ψ.app (op (Spec (X₁.residueField x))) vκ)))) :=
      (R.pointOf_eq_iff).mp (by rw [R.pointOf_objOf, hptv])
    have hiw : Nonempty (R.objOf (R.space.map j'.op z) ≅
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ j'.op).obj (R.objOf z))) :=
      (R.pointOf_eq_iff).mp (by rw [R.pointOf_objOf, hptz])
    obtain ⟨evi⟩ := hiv
    obtain ⟨ewi⟩ := hiw
    have hR : R.space.map i'κ.op (ψ.app (op (Spec (X₁.residueField x))) vκ) =
        R.space.map j'.op z := by
      rw [← R.pointOf_objOf (R.space.map i'κ.op
          (ψ.app (op (Spec (X₁.residueField x))) vκ)),
        ← R.pointOf_objOf (R.space.map j'.op z)]
      exact (R.pointOf_eq_iff).2 ⟨evi ≪≫ hiso ≪≫ ewi.symm⟩
    exact hR

end HodgeAtoms.Stack
