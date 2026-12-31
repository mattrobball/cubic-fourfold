module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedZariskiOpenSquare

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Opposite StacksBridge
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

/-- An algebraic stack with a morphism to a scheme whose relative diagonal is representable by
algebraic spaces with projections unramified after an étale presentation is a Deligne–Mumford
stack. -/
@[blueprint "dm_of_separated_unramified_diagonal_over_scheme"]
theorem isDeligneMumford_of_separatedUnramifiedDiagonal
    {Y : StackInGroupoids.{u}} {T : Scheme.{u}} (hY : IsAlgebraicStack Y)
    (q : StackInGroupoids.Hom Y (schemeStack T))
    (hq : IsRepresentableWith (fun _ _ q => HoldsViaSome @Unramified q)
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (X := Y.toSchPseudofunctor)
        (Y := (schemeStack T).toSchPseudofunctor) q :
          StackInGroupoids.Hom Y (twoFibreProductStack q q))) :
    IsDeligneMumford Y := by
  classical
  let YT : StackOver T := ⟨Y, q⟩
  let TT : StackOver T := ⟨schemeStack T, 𝟙 (schemeStack T)⟩
  let Q : StackOver.Hom YT TT :=
    Over.homMk (U := Over.mk (show Y ⟶ schemeStack T from q))
      (V := Over.mk (𝟙 (schemeStack T))) q
      (Category.comp_id (show Y ⟶ schemeStack T from q))
  obtain ⟨eA, eB, he⟩ := relativeStackDiagonal_projectionIsos Q
  apply etale_atlas_of_unramified_diagonal Y hY
  intro V a b R
  let p : Y.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor := q
  obtain ⟨f, hf, -⟩ := schemeStackHom_representation (T := V) (B := T) (a ≫ p)
  obtain ⟨g, hg, -⟩ := schemeStackHom_representation (T := V) (B := T) (b ≫ p)
  rw [HodgeAtoms.schemeStackMap_def] at hf hg
  let E := equalizer f g
  let j : E ⟶ V := equalizer.ι f g
  have hj : IsImmersion j :=
    MorphismProperty.of_isPullback (P := @IsImmersion)
      (isPullback_equalizer_diagonal (terminal.from T)
        (show f ≫ terminal.from T = g ≫ terminal.from T from terminal.hom_ext _ _)).flip
      (by infer_instance)
  -- Every isomorphism over V lies over the scheme equalizer of the two maps to T.
  have hw : R.isomToBase ≫ yoneda.map f = R.isomToBase ≫ yoneda.map g := by
    obtain ⟨e, h, -⟩ := isomSpace_iso_isomPointwise R
    apply NatTrans.ext
    funext W
    refine ConcreteCategory.ext_apply fun x => ?_
    obtain ⟨i, -⟩ := h W x
    have hfg : ((a ≫ p).app ⟨W⟩).toFunctor.obj (mapObj (R.isomToBase.app W x)) =
        ((b ≫ p).app ⟨W⟩).toFunctor.obj (mapObj (R.isomToBase.app W x)) :=
      eq_of_hom_schemeFibre ((p.app ⟨W⟩).toFunctor.map i.hom)
    rw [hf, hg, mapObj_eq] at hfg
    exact congrArg (fun z : ULift.{u + 1} (Discrete (W.unop ⟶ T)) => z.down.as) hfg
  have hfst : IsIso (pullback.fst R.isomToBase (yoneda.map j)) := by
    apply Stacks.Adequate.isIso_pullback_fst_of_eq_comp
      (equalizer.lift R.isomToBase hw ≫ inv (equalizerComparison f g yoneda))
    rw [Category.assoc, ← equalizerComparison_comp_π f g yoneda, IsIso.inv_hom_id_assoc,
      equalizer.lift_ι]
  let J : (schemeStack E).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap (yoneda.map j)
  have hθ : J ≫ (a ≫ p) ≅ J ≫ (b ≫ p) := by
    rw [hf, hg]
    exact Pseudofunctor.ofPresheafMapCompIsoOfEq (f := yoneda.map j) (g := yoneda.map j)
      (α := yoneda.map f) (β := yoneda.map g)
      (by rw [← yoneda.map_comp, ← yoneda.map_comp, equalizer.condition])
  let θ := (α_ J a p) ≪≫ hθ ≪≫ (α_ J b p).symm
  let t := twoFibreProductLift.{u, u + 1} p p (J ≫ a) (J ≫ b) θ
  obtain ⟨Rδ, S, U, mU, sU, iΔ, -, hmU, hsU, hpb⟩ :=
    relativeDiagonalTest_isomPullback hY (schemeStack_isDeligneMumford T).isAlgebraicStack
      p (relativeStackDiagonal.{u, u + 1} p) eA eB he E t
  have hπδ : ∃ π : EtalePresentation Rδ.space,
      Unramified (yoneda.preimage (π.a ≫ Rδ.toBase)) := by
    obtain ⟨R', hR'⟩ := hq.2.2 E t
    obtain ⟨eδ, heδ⟩ := space_representation_iso_over_base Rδ R'
    obtain ⟨π', hπ'⟩ := (holdsViaSome_iff_exists R'.toBase).mp hR'
    refine ⟨⟨π'.U, π'.a ≫ eδ.inv, π'.isEtaleAtlas.comp_iso eδ.symm⟩, ?_⟩
    show Unramified (yoneda.preimage ((π'.a ≫ eδ.inv) ≫ Rδ.toBase))
    have hpre : yoneda.preimage ((π'.a ≫ eδ.inv) ≫ Rδ.toBase) =
        yoneda.preimage (π'.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_preimage, Category.assoc]
      congr 1
      rw [← heδ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hpre]
    exact hπ'
  obtain ⟨πδ, hπδunr⟩ := hπδ
  -- The target is a scheme, so its fibre isomorphisms are unique.
  have hmono : Mono U.isomToBase := by
    obtain ⟨e, h, -⟩ := isomSpace_iso_isomPointwise U
    rw [NatTrans.mono_iff_mono_app]
    intro W
    rw [mono_iff_injective]
    intro x y hxy
    apply (mono_iff_injective (e.hom.app W)).mp inferInstance
    obtain ⟨i, hi⟩ := h W x
    obtain ⟨k, hk⟩ := h W y
    rw [hi, hk]
    exact Sigma.ext hxy (by
      generalize U.isomToBase.app W x = r at i hxy
      generalize U.isomToBase.app W y = s at k hxy
      cases hxy
      exact heq_of_eq (Iso.ext (hom_schemeFibre_eq _ _)))
  have hs : IsIso sU := ⟨⟨U.isomToBase, hsU, by
    apply (cancel_mono U.isomToBase).mp
    rw [Category.assoc, hsU, Category.comp_id, Category.id_comp]⟩⟩
  have hi : IsIso iΔ := hpb.isIso_fst_of_isIso
  have hbase : iΔ ≫ S.isomToBase = Rδ.toBase := by
    rw [← hmU, ← Category.assoc, hpb.w, Category.assoc, hsU, Category.comp_id]
  -- Pulling back along j changes only the base of the Isom presheaf.
  obtain ⟨e, he'⟩ := pullback_isomToBase_iso_of_etale_cover S (𝟙 E) j R
    (by
      let u := twoFibreProductLift_fstIso.{u, u + 1} p p (J ≫ a) (J ≫ b) θ
      refine ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp u ⟨op E⟩)).app
        (show ULift.{u + 1} (Discrete (E ⟶ E)) from ⟨⟨𝟙 E⟩⟩) ≪≫ ?_⟩
      exact (a.app ⟨op E⟩).toFunctor.mapIso (eqToIso
        (congrArg (fun z : E ⟶ V => ULift.up.{u + 1} (Discrete.mk z)) (Category.id_comp j))))
    (by
      let u := twoFibreProductLift_sndIso.{u, u + 1} p p (J ≫ a) (J ≫ b) θ
      refine ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp u ⟨op E⟩)).app
        (show ULift.{u + 1} (Discrete (E ⟶ E)) from ⟨⟨𝟙 E⟩⟩) ≪≫ ?_⟩
      exact (b.app ⟨op E⟩).toFunctor.mapIso (eqToIso
        (congrArg (fun z : E ⟶ V => ULift.up.{u + 1} (Discrete.mk z)) (Category.id_comp j))))
  let l := pullback.fst S.isomToBase (yoneda.map (𝟙 E))
  have hl : IsIso l := by dsimp [l]; rw [yoneda.map_id]; infer_instance
  let d : Rδ.space ≅ R.isomSpace := asIso iΔ ≪≫ (asIso l).symm ≪≫ e ≪≫
    asIso (pullback.fst R.isomToBase (yoneda.map j))
  have hd : d.hom ≫ R.isomToBase = Rδ.toBase ≫ yoneda.map j := by
    have hl' : l ≫ S.isomToBase = pullback.snd S.isomToBase (yoneda.map (𝟙 E)) := by
      exact (pullback.condition (f := S.isomToBase) (g := yoneda.map (𝟙 E))).trans
        (by rw [yoneda.map_id, Category.comp_id])
    simp only [d, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
    rw [pullback.condition, ← Category.assoc e.hom, he', ← hl', Category.assoc l, IsIso.inv_hom_id_assoc,
      ← Category.assoc, hbase]
  refine ⟨⟨πδ.U, πδ.a ≫ d.hom, πδ.isEtaleAtlas.comp_iso d⟩, ?_⟩
  have hpre : yoneda.preimage ((πδ.a ≫ d.hom) ≫ R.isomToBase) =
      yoneda.preimage (πδ.a ≫ Rδ.toBase) ≫ j := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage,
      Category.assoc, hd, Category.assoc]
  rw [hpre]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
