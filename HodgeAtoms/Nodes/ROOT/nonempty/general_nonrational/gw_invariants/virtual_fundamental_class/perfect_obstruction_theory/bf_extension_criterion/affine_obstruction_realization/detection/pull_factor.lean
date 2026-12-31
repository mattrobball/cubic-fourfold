module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_comp
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If a map factors after comparing the two base changes, it factors on
the section provided the two cotangent squares commute. -/
public theorem affineObstruction_pull_factor
    {U T Y Z : StackInGroupoids.{u}} (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules U)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules T)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    {i : U.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {a : T.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {d : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {s : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {g h : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {l : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {t : U.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (ha : i ≫ a = 𝟙 _) (e : s ≫ d ≅ i) (j : h ≫ g ≅ 𝟙 _)
    (α : t ≫ l ≅ g) (lm : m ≫ l ≅ d ≫ a) (θ : s ≫ m ≅ h ≫ t)
    (thin : ∀ (x y : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (μ ν : x ⟶ y), μ = ν)
    {L N : DerivedCategory (DifferentialStackModules U)}
    {B : DerivedCategory (DifferentialStackModules T)}
    {R : DerivedCategory (DifferentialStackModules Y)}
    {R' : DerivedCategory (DifferentialStackModules Z)}
    (y : (dmStackDerivedPullback l hU hY).obj L ⟶ R)
    (v : (dmStackDerivedPullback m hY hZ).obj R ⟶ R')
    (w : (dmStackDerivedPullback d hT hZ).obj B ⟶ R')
    (z : (dmStackDerivedPullback a hU hT).obj L ⟶ B)
    (δ : L ⟶ N) (b : (dmStackDerivedPullback s hZ hU).obj R' ⟶ N)
    (hc : (dmEtaleDerivedTwoMorphism hU hZ lm.symm).hom.app L ≫
        (dmDerivedPullbackCompIso l m hU hY hZ).hom.app L ≫
        (dmStackDerivedPullback m hY hZ).map y ≫ v =
      (dmDerivedPullbackCompIso a d hU hT hZ).hom.app L ≫
        (dmStackDerivedPullback d hT hZ).map z ≫ w)
    (hb : (dmEtaleDerivedTwoMorphism hU hU j).hom.app L ≫
        (dmDerivedPullbackIdentityIso U hU).hom.app L ≫ δ =
      (dmDerivedPullbackCompIso g h hU hU hU).hom.app L ≫
        (dmStackDerivedPullback h hU hU).map
          ((dmEtaleDerivedTwoMorphism hU hU α.symm).hom.app L ≫
            (dmDerivedPullbackCompIso l t hU hY hU).hom.app L) ≫
        (dmStackDerivedPullback h hU hU).map ((dmStackDerivedPullback t hY hU).map y) ≫
        (dmDerivedPullbackCompIso t h hY hU hU).inv.app R ≫
        (dmEtaleDerivedTwoMorphism hY hU θ).inv.app R ≫
        (dmDerivedPullbackCompIso m s hY hZ hU).hom.app R ≫
        (dmStackDerivedPullback s hZ hU).map v ≫ b) :
    ∃ β : (dmStackDerivedPullback i hT hU).obj B ⟶ N,
      (dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha L).hom ≫ δ =
        (dmStackDerivedPullback i hT hU).map z ≫ β := by
  obtain ⟨α', E, he⟩ := affineObstruction_section_comp hU hT hZ ha e j L
  have H := dmDerivedPullback_factorisation_coherence hU hY hZ hU hU g l (d ≫ a) t s h m
    α α' lm θ (thin _ _ _ _) L
  let P := dmStackDerivedPullback s hZ hU
  refine ⟨E.hom.app B ≫ P.map w ≫ b, ?_⟩
  have n₁ := (dmDerivedPullbackCompIso t h hY hU hU).inv.naturality y
  have n₂ := (dmEtaleDerivedTwoMorphism hY hU θ).inv.naturality y
  have n₃ := (dmDerivedPullbackCompIso m s hY hZ hU).hom.naturality y
  simp only [Functor.comp_map] at n₁ n₃
  erw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% n₃, ← P.map_comp_assoc _ v] at hb
  have h₁ := congrArg (fun k => k ≫ P.map ((dmStackDerivedPullback m hY hZ).map y ≫ v) ≫ b) H
  simp only [Category.assoc] at h₁
  have hc' := congrArg P.map hc
  simp only [Functor.map_comp] at hc'
  simp only [Functor.map_comp] at h₁ hb
  simp only [Category.assoc] at h₁ hb
  erw [h₁, reassoc_of% hc'] at hb
  have h₂ := congrArg (fun k => k ≫ P.map ((dmStackDerivedPullback d hT hZ).map z) ≫ P.map w ≫ b) he
  simp only [Category.assoc] at h₂
  rw [h₂] at hb
  have n := E.hom.naturality z
  simp only [Functor.comp_map] at n
  rw [← reassoc_of% n] at hb
  replace hb := (cancel_epi _).mp hb
  replace hb := (cancel_epi _).mp hb
  rw [hb, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
