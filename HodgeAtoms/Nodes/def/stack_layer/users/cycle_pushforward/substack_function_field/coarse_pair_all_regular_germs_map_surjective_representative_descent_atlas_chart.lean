module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Atlas chart over the coarse preimage of a chart open: in the coarse-pair setting,
an étale surjective atlas of `W` (from the Deligne-Mumford property) pulled back along
`π` to the nonempty affine open `U` of `V` gives a scheme `D` with an open immersion
into the atlas scheme and a morphism `q : D ⟶ U` making `D` the pullback of the atlas
over `U` in `M`, a compatible morphism from the associated étale chart to `h_U`, and
every point of that chart lies over the coarse preimage of `U`. This is the étale
presentation of the open part of `W` over `U` used for descent. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_chart"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasChart {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    [IsIntegral V]
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i] :
    ∃ (T0 D : Scheme.{u})
      (p0 : StackInGroupoids.Hom (schemeStack T0) W.W.toStack)
      (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
      (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
      (ι : D ⟶ T0) (hι : IsOpenImmersion ι) (q : D ⟶ U.1)
      (φ0 : (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj ⟶ yoneda.obj U.1),
      IsPullback (yoneda.map q) (yoneda.map ι)
          (yoneda.map i ≫ j)
          (homOfStrongTrans (X := yoneda.obj T0) (Y := M.obj) (p0.vcomp π)) ∧
        φ0 ≫ (yoneda.map i ≫ j) =
          homOfStrongTrans (X := (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj)
            (Y := M.obj) ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π) ∧
        ∀ (T : Scheme.{u})
          (g : AlgSpace.ofScheme.obj T ⟶ (atlasOpenChart T0 p0 hEt0 D ι hι).V) (t : T),
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom)
                (atlasOpenChart T0 p0 hEt0 D ι hι).v) t ∈
            coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) := by
  obtain ⟨T0, p0, hEt0, hSurj0⟩ := hDM.exists_etale_atlas
  have hi_pres : (@IsOpenImmersion).presheaf (yoneda.map i) :=
    MorphismProperty.relative_map (P := @IsOpenImmersion) (F := yoneda) inferInstance
  have hg : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j) :=
    MorphismProperty.comp_mem _ _ _ hi_pres hj
  let f0 : yoneda.obj T0 ⟶ M.obj :=
    homOfStrongTrans (X := yoneda.obj T0) (Y := M.obj) (p0.vcomp π)
  let D : Scheme.{u} := hg.rep.pullback f0
  let ι : D ⟶ T0 := hg.rep.snd f0
  let q : D ⟶ U.1 := hg.rep.fst' f0
  have hι : IsOpenImmersion ι :=
    MorphismProperty.relative.property_snd hg f0
  have hpb : IsPullback (yoneda.map q) (yoneda.map ι)
      (yoneda.map i ≫ j) f0 :=
    hg.rep.isPullback' f0
  have hVobj : (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D := by
    rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
    exact AlgSpace.ofScheme_obj_obj D
  let φ0 : (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj ⟶ yoneda.obj U.1 :=
    eqToHom hVobj ≫ yoneda.map q
  have hφ2 : φ0 ≫ (yoneda.map i ≫ j) =
      homOfStrongTrans (X := (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj)
        (Y := M.obj) ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π) := by
    have hchart := atlasOpenChart_homOfStrongTrans_vcomp T0 p0 hEt0 D ι hι π
    rw [hchart]
    show (eqToHom hVobj ≫ yoneda.map q) ≫ (yoneda.map i ≫ j) = _
    rw [Category.assoc, hpb.w]
  refine ⟨T0, D, p0, hEt0, hSurj0, ι, hι, q, φ0, ?_, ?_, ?_⟩
  · exact hpb
  · exact hφ2
  · intro T g t
    have hclaim : coarseOpenPointMap π
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) t) =
        Points.map (homOfStrongTrans
          (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).vcomp π)) (schemePoint T t) := by
      have hscheme : Points.map (homOfStrongTrans
            (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
              (atlasOpenChart T0 p0 hEt0 D ι hι).v).vcomp π)) (schemePoint T t) =
          coarseOpenPointMap π
            (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                (atlasOpenChart T0 p0 hEt0 D ι hι).v) t) := by
        let c := T.fromSpecResidueField t
        have hL : Points.map (homOfStrongTrans
              (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                (atlasOpenChart T0 p0 hEt0 D ι hι).v).vcomp π)) (schemePoint T t) =
            Points.mk ⟨Spec (T.residueField t),
              ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (homOfStrongTrans
                (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                  (atlasOpenChart T0 p0 hEt0 D ι hι).v).vcomp π)).app
                (op (Spec (T.residueField t))) c⟩ := by
          rw [schemePoint_eq]
          exact Points.map_mk _ _
        have hR : coarseOpenPointMap π
            (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                (atlasOpenChart T0 p0 hEt0 D ι hι).v) t) =
            Points.mk ⟨Spec (T.residueField t),
              ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              pt M.obj ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
                ((W.W.toStack.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
                  ((((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                    (atlasOpenChart T0 p0 hEt0 D ι hι).v).app ⟨op T⟩).toFunctor.obj
                    (ULift.up (Discrete.mk (𝟙 T))))))⟩ := by
          change coarseOpenPointMap π
            (StackPoints.ofScheme
              ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
                (atlasOpenChart T0 p0 hEt0 D ι hι).v) t) = _
          simp only [coarseOpenPointMap, StackPoints.ofScheme, StackPoints.ofObj,
            ← HodgeAtoms.Stack.StackPoints.mk_eq_quot_mk,
            HodgeAtoms.Stack.StackPoints.lift_mk]
          rfl
        rw [hL, hR]
        congr 1
        refine congrArg (FieldPoint.mk (Spec (T.residueField t))
          ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩) ?_
        let idObj : (CategoryTheory.Pseudofunctor.ofPresheaf
            (AlgSpace.ofScheme.obj T).obj).obj ⟨op T⟩ :=
          ULift.up (Discrete.mk (𝟙 T))
        let cObj : (CategoryTheory.Pseudofunctor.ofPresheaf
            (AlgSpace.ofScheme.obj T).obj).obj ⟨op (Spec (T.residueField t))⟩ :=
          ULift.up (Discrete.mk c)
        have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
            (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩)
            (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
          intro P S x y f₁ f₂
          cases f₁; cases f₂; congr
        have hcomp_id : ((CategoryTheory.Pseudofunctor.ofPresheaf
            (AlgSpace.ofScheme.obj T).obj).map c.op.toLoc).toFunctor.obj idObj ≅
            cObj :=
          ⟨homOfEq (yoneda.obj T) (Category.comp_id c),
            homOfEq (yoneda.obj T) (Category.comp_id c).symm,
            discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
        have hnat := (Cat.Hom.toNatIso
          ((((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).naturality
            c.op.toLoc))).inv.app idObj
        exact (hom_eq M.obj ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.map
          (hnat ≫ (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).app
              ⟨op (Spec (T.residueField t))⟩).toFunctor.map
            hcomp_id.hom))).symm
      exact hscheme.symm
    have hmap : g.hom ≫ homOfStrongTrans
        (X := (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj) (Y := M.obj)
          ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π) =
        homOfStrongTrans
          (((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v).vcomp π) := by
      ext c x
      rfl
    have hmem : coarseOpenPointMap π
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) t) ∈
        Set.range (Points.map (yoneda.map i ≫ j)) := by
      rw [hclaim, ← hmap, ← hφ2, ← Category.assoc]
      erw [pointsMap_comp]
      exact ⟨Points.map (g.hom ≫ φ0) (schemePoint T t), rfl⟩
    exact hmem

end HodgeAtoms.Stack
