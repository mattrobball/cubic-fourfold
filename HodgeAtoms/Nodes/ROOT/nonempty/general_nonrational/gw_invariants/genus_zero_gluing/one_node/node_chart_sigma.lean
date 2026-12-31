module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback.is_sheaf
import TauCeti.AlgebraicGeometry.Limits.Sigma
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

private theorem chartSigmaLocal {I : Type} {U X : I → Scheme.{0}}
    (p : ∀ i, X i ⟶ U i) {F : SchemePresheaf.{0}} (hf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (q : F ⟶ yoneda.obj (∐ U)) (a : yoneda.obj (∐ X) ⟶ F)
    (ha : a ≫ q = yoneda.map (Limits.Sigma.map p))
    (h : ∀ i, IsPullback (yoneda.map (Sigma.ι X i) ≫ a) (yoneda.map (p i)) q
      (yoneda.map (Sigma.ι U i))) : IsIso a := by
  let π := yoneda.map (Limits.Sigma.map p)
  have cover : Sieve.ofArrows U (Sigma.ι U) ∈ Scheme.fppfTopology (∐ U) :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (sigmaOpenCover U).mem_grothendieckTopology
  have hx : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj (∐ X)) :=
    (Scheme.fppfTopology.yoneda.obj (∐ X)).property
  let χ {W : Scheme.{0}} (w : W ⟶ ∐ U) :=
    pullback.lift (pullback.fst π (yoneda.map w) ≫ a) (pullback.snd π (yoneda.map w))
      (by rw [Category.assoc, ha]; exact pullback.condition)
  refine isIso_of_isIso_charts hx hf ha _ cover χ (fun _ => pullback.lift_fst _ _ _)
    (fun _ => pullback.lift_snd _ _ _) ?_
  rintro W _ i g rfl
  have hx' := (isPullback_sigmaι_sigmaι_sigmaMap p i).flip.map yoneda
  have hp := IsPullback.of_hasPullback (yoneda.map (p i)) (yoneda.map g)
  have hl := hp.paste_horiz hx'
  have hr := hp.paste_horiz (h i)
  rw [← yoneda.map_comp] at hl hr
  let el := hl.isoIsPullback _ _ (IsPullback.of_hasPullback π (yoneda.map (g ≫ Sigma.ι U i)))
  let er := hr.isoIsPullback _ _ (IsPullback.of_hasPullback q (yoneda.map (g ≫ Sigma.ι U i)))
  have e : el.hom ≫ χ (g ≫ Sigma.ι U i) = er.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, show χ _ ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _]
      dsimp only [el, er]
      rw [← Category.assoc, IsPullback.isoIsPullback_hom_fst,
        IsPullback.isoIsPullback_hom_fst, Category.assoc]
    · rw [Category.assoc, show χ _ ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _]
      dsimp only [el, er]
      rw [IsPullback.isoIsPullback_hom_snd, IsPullback.isoIsPullback_hom_snd]
  rw [← Iso.eq_inv_comp] at e
  rw [e]
  infer_instance

/-- A family of scheme charts of an algebraic space over a scheme presents its base change
to the disjoint union of the bases. The comparison restricts to each given chart. -/
theorem chartSigmaPullback {I : Type} {U X : I → Scheme.{0}} {T : Scheme.{0}}
    (p : ∀ i, X i ⟶ U i) (u : ∀ i, U i ⟶ T)
    {F : SchemePresheaf.{0}} (hf : IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (a : ∀ i, yoneda.obj (X i) ⟶ F)
    (h : ∀ i, IsPullback (a i) (yoneda.map (p i)) q (yoneda.map (u i))) :
    ∃ b : yoneda.obj (∐ X) ⟶ F,
      IsPullback b (yoneda.map (Limits.Sigma.map p)) q (yoneda.map (Sigma.desc u)) ∧
      ∀ i, yoneda.map (Sigma.ι X i) ≫ b = a i := by
  obtain ⟨b,hb,-⟩ := glueSigma_exists_unique hf X a
  let π := yoneda.map (Limits.Sigma.map p)
  let t := yoneda.map (Sigma.desc u)
  have hw : b ≫ q = π ≫ t := by
    obtain ⟨c, hc⟩ := yoneda.map_surjective (b ≫ q)
    rw [← hc]
    dsimp only [π,t]
    rw [← yoneda.map_comp]
    apply congrArg yoneda.map
    apply Sigma.hom_ext
    intro i
    apply yoneda.map_injective
    rw [yoneda.map_comp, hc, ← Category.assoc, hb, (h i).w, Sigma.ι_map_assoc,
      Sigma.ι_comp_desc, yoneda.map_comp]
  refine ⟨b, isPullback_of_isIso_lift hw ?_, hb⟩
  have hs := isSheaf_pullback Scheme.fppfTopology q t hf.isSheaf
    (Scheme.fppfTopology.yoneda.obj _).property (Scheme.fppfTopology.yoneda.obj _).property
  refine chartSigmaLocal p hs (pullback.snd q t) _ (pullback.lift_snd _ _ _) (fun i => ?_)
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback q t)
  · rw [Category.assoc, pullback.lift_fst, hb]
    dsimp only [t]
    rw [← yoneda.map_comp, Sigma.ι_comp_desc]
    exact h i
  · rw [Category.assoc, pullback.lift_snd]

    rw [← yoneda.map_comp, Sigma.ι_map, yoneda.map_comp]

end HodgeAtoms
