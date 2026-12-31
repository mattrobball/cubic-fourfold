module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- The projection to the scheme factor gives a map of presentations to
the identity atlases. Its source chart is determined by the source comparison. -/
theorem productAtlasProjection {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    (d : D.toSchPseudofunctor ⟶ (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor) (π : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (v : B.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) (et : p ≫ v ≅ t)
    (dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d)
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    (hi : IsIso T.chartComparison.sourceMap) (m : G.base.U ⟶ Y)
    (s : F.base.U ⟶ Spec (CommRingCat.of K))
    (em : SchemeMap m ≅ G.base.map ≫ v) (es : SchemeMap s ≅ F.base.map ≫ d)
    (hp : IsPullback m T.chartComparison.baseMap y s) :
    ∃ (A : RelativeDmCotangentPresentation (schemeStackMap y))
      (I : RelativeDmCotangentPresentationMap A F t d dt) (m : G.base.U ⟶ A.source.U),
      IsPullback m T.chartComparison.baseMap A.chartMap I.baseMap ∧
      Nonempty (SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v) ∧
      T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m ∧
      A.base = schemeStackSmoothAtlas (Spec (CommRingCat.of K)) ∧ A.source = schemeStackSmoothAtlas Y := by
  let P := T.chartComparison
  let i := P.sourceMap
  obtain ⟨q, ⟨eq⟩⟩ := exists_schemeStackMap_iso (F.source.map ≫ t)
  have hq : i ≫ q = G.chartMap ≫ m := by
    apply eq_of_schemeStackMap_iso
    exact (schemeStackMapCompIso i q _ rfl).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (SchemeMap i) eq.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (SchemeMap i) F.source.map t).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (P.sourceComm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map)) t ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) G.source.map et.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) G.source.map p v).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) G.chartComm.symm v ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (SchemeMap G.chartMap) G.base.map v) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (SchemeMap G.chartMap) em.symm ≪≫
      schemeStackMapCompIso G.chartMap m _ rfl
  have hc : q ≫ y = F.chartMap ≫ s := by
    have : IsIso i := hi
    apply (cancel_epi i).mp
    rw [← Category.assoc, hq, Category.assoc, hp.w, ← Category.assoc,
      ← Category.assoc, P.chartsComm, Category.assoc]
  obtain ⟨⟨U,u,hu,hu'⟩,hU,eu,ha⟩ := schemeStackSmoothAtlas_spec (Spec (CommRingCat.of K))
  change U = _ at hU
  subst U
  obtain rfl : u = _ := eq_of_heq eu
  obtain ⟨⟨V,w,hw,hw'⟩,hV,ew,hb⟩ := schemeStackSmoothAtlas_spec Y
  change V = _ at hV
  subst V
  obtain rfl : w = _ := eq_of_heq ew
  let a : SmoothAtlas (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor :=
    ⟨Spec (CommRingCat.of K), Pseudofunctor.StrongTrans.id (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor, hu, hu'⟩
  let b : SmoothAtlas (schemeStack Y).toSchPseudofunctor := ⟨Y, Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor, hw, hw'⟩
  let e : SchemeMap y ≫ a.map ≅ b.map ≫ schemeStackMap y :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)) ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)).symm
  let A : RelativeDmCotangentPresentation (schemeStackMap y) :=
    ⟨a,b,y,e,HodgeAtoms.bigJFixed_target_presentation _ a b ha hb y e⟩
  refine ⟨A, ⟨q,s,(Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (SchemeMap q)) ≪≫ eq.symm,(Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (SchemeMap s)) ≪≫ es,hc,?_⟩,
    m,hp,⟨(Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (SchemeMap m)) ≪≫ em⟩,hq,ha,hb⟩
  ext W z
  exact HodgeAtoms.schemeStack_hom_subsingleton W _ _

end HodgeAtoms.Stack
