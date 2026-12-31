module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Every big flat test admits a small cover whose members have arrows to chart points. -/
theorem normalSmallChartCover {S : Scheme.{0}} {I : Type*}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (Y : StackOver S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X Y.X)
    (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T)
        (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (W : AsSmall.{1} F.CoGrothendieck) :
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    ∃ (A : Type) (V : A → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, V i ⟶ W),
      Sieve.ofArrows V f ∈ J W ∧ ∀ i, ∃ j, Nonempty (V i ⟶
        (schemeChartToBigFlat F ⋙ AsSmall.up).obj (normalSheafChartEtaleObject (charts j))) := by
  intro J
  let X := (StackOver.ofSlice F hF hStk).X
  let U := (AsSmall.down.obj W).base
  let z : X.toSchPseudofunctor.obj ⟨op U.left⟩ := ⟨AsSmall.down.obj W, rfl⟩
  let t := Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor U.left z
  obtain ⟨V, q, c, r, hq, hs, hc⟩ := exists_small_chart_cover p charts joint U.left t
  let b : X.toSchPseudofunctor.CoGrothendieck := ⟨U.left, z⟩
  let d (i : U.left) : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V i, (X.toSchPseudofunctor.map (q i).op.toLoc).toFunctor.obj z⟩
  let g (i : U.left) : d i ⟶ b := ⟨q i, 𝟙 _⟩
  let E := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}
  let Xfam (i : U.left) := E.obj (d i)
  let ffam (i : U.left) : Xfam i ⟶ W := E.map (g i)
  have hfppf : Sieve.ofArrows V q ∈ Scheme.fppfTopology U.left := by
    let 𝒰 : U.left.Cover Scheme.fppfPrecoverage :=
      Scheme.Cover.mkOfCovers _ _ q (fun i => ⟨i, hs i⟩) (fun i => by
        have : Etale (q i) := hq i
        exact ⟨inferInstance, inferInstance⟩)
    exact Precoverage.generate_mem_toGrothendieck 𝒰.mem₀
  have hcover : Sieve.ofArrows Xfam ffam ∈ J W := by
    have h1 : (Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down ∈
        site.siteTopology (AsSmall.down.obj W) := by
      rw [site.siteTopology_eq, cotangentForget_mem_inducedTopology_iff]
      show Sieve.overEquiv (AsSmall.down.obj W).base
          (((Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down).functorPushforward
            (Pseudofunctor.CoGrothendieck.forget F)) ∈
        Scheme.fppfTopology (AsSmall.down.obj W).base.left
      show (((Sieve.ofArrows Xfam ffam).functorPushforward AsSmall.down).functorPushforward
          (Pseudofunctor.CoGrothendieck.forget F)).functorPushforward (Over.forget S) ∈
        Scheme.fppfTopology (AsSmall.down.obj W).base.left
      rw [← Sieve.functorPushforward_comp, ← Sieve.functorPushforward_comp,
        Sieve.functorPushforward_ofArrows]
      apply Scheme.fppfTopology.superset_covering _ hfppf
      intro Z a ha
      obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists ha
      apply (Sieve.mem_ofArrows_iff _ _ _).mpr
      refine ⟨i, k ≫ eqToHom (d i).fiber.2.symm, ?_⟩
      have he := HodgeAtoms.sliceExtensionTotalComparison_map_base_left F (g i)
      erw [show eqToHom b.fiber.2 = 𝟙 U.left from rfl, Category.comp_id] at he
      rw [Category.assoc]
      exact congrArg (k ≫ ·) he.symm
    have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsCoverDense site.siteTopology)
    have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFaithful
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFaithful site.siteTopology)
    have : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsLocallyFull
        site.siteTopology :=
      inferInstanceAs (AsSmall.equiv.inverse.IsLocallyFull site.siteTopology)
    exact (CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense
      (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ Pseudofunctor.CoGrothendieck F)
      site.siteTopology (Sieve.ofArrows Xfam ffam)).mpr h1
  refine ⟨U.left, Xfam, ffam, hcover, ?_⟩
  intro i
  let a := charts (c i)
  let y : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨a.U, (a.toSource.app ⟨op a.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 a.U)))⟩
  refine ⟨c i, ⟨E.map (show d i ⟶ y from ⟨r i, ?_⟩)⟩⟩
  letI : Category (Pseudofunctor.StrongTrans (schemeStack (V i)).toSchPseudofunctor
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) := Bicategory.homCategory
        (schemeStack (V i)).toSchPseudofunctor (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
  exact (chartPoint_iso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) z
    (q i) p a (r i) t rfl (hc i).some.symm).hom ≫
    (a.toSource.naturality (r i).op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 a.U)))

end HodgeAtoms.Stack
