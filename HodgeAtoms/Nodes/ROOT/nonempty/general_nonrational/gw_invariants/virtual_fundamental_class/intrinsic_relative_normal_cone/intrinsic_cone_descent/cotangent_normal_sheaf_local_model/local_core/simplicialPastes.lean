module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.diagonal_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.basePastes.api

public section
open CategoryTheory CategoryTheory.Sheaf RingedToposMorphism
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack.CotangentLocal
universe u
open SimplicialSpaceEtaleSite

local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "PC" a:arg b:arg => (@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso a b) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism a).1 (pullbackFunctor_isSiteMorphism b).1
    (pullbackFunctor_isSiteMorphism (b ≫ a)).1)
set_option backward.isDefEq.respectTransparency false in
/-- For a cube of simplicial algebraic spaces, the four relative base ring
maps agree after transport by the comparison on source diagrams. -/
theorem simplicialSquarePastes
    {A B C D S T V U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : A ⟶ S) (b : B ⟶ T) (c : C ⟶ V) (d : D ⟶ U)
    (i : B ⟶ A) (h : D ⟶ B) (g : C ⟶ A) (j : D ⟶ C)
    (r : T ⟶ S) (s : U ⟶ T) (t : V ⟶ S) (l : U ⟶ V)
    (w₁ : i ≫ a = b ≫ r) (w₂ : h ≫ b = d ≫ s)
    (w₃ : g ≫ a = c ≫ t) (w₄ : j ≫ c = d ≫ l)
    (wp : h ≫ i = j ≫ g) (wq : s ≫ r = l ≫ t)
    (δ₁ : RingedToposMorphism.Iso ((R a).comp (R i)) ((R r).comp (R b)))
    (hδ₁ : δ₁.toGeometricIso.beta = PC a i ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) w₁) ≪≫ (PC r b).symm)
    (δ₂ : RingedToposMorphism.Iso ((R b).comp (R h)) ((R s).comp (R d)))
    (hδ₂ : δ₂.toGeometricIso.beta = PC b h ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) w₂) ≪≫ (PC s d).symm)
    (δ₃ : RingedToposMorphism.Iso ((R a).comp (R g)) ((R t).comp (R c)))
    (hδ₃ : δ₃.toGeometricIso.beta = PC a g ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) w₃) ≪≫ (PC t c).symm)
    (δ₄ : RingedToposMorphism.Iso ((R c).comp (R j)) ((R l).comp (R d)))
    (hδ₄ : δ₄.toGeometricIso.beta = PC c j ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) w₄) ≪≫ (PC l d).symm)
    (sq : RingedToposMorphism.Iso ((R i).comp (R h)) ((R g).comp (R j)))
    (hsq : sq.toGeometricIso.beta = PC i h ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) wp) ≪≫ (PC g j).symm) :
    let F := (ringedInverseImage (R a).geometric).obj (SimplicialSpaceEtaleSite.structureSheaf S)
    ((inverseImageCompositionComparison (R i).geometric (R h).geometric).inv.app F ≫
      (inverseImageTwoMorphismComparison sq.toGeometricIso).hom.app F ≫
      (inverseImageCompositionComparison (R g).geometric (R j).geometric).hom.app F ≫
      (ringedInverseImage (R j).geometric).map (squareBaseRingMap (R a) (R c) (R t) (R g) δ₃).1) ≫
        (squareBaseRingMap (R c) (R d) (R l) (R j) δ₄).1 =
      (ringedInverseImage (R h).geometric).map (squareBaseRingMap (R a) (R b) (R r) (R i) δ₁).1 ≫
        (squareBaseRingMap (R b) (R d) (R s) (R h) δ₂).1 := by
  have w : (h ≫ i) ≫ a = d ≫ s ≫ r := by rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc]
  obtain ⟨δ, hδ⟩ := ringedToposMorphism_square_iso a (h ≫ i) (s ≫ r) d w
  obtain ⟨σ, hσ⟩ := ringedToposMorphism_comp_iso i h (h ≫ i) rfl
  obtain ⟨τ, hτ⟩ := ringedToposMorphism_comp_iso r s (s ≫ r) rfl
  obtain ⟨υ, hυ⟩ := ringedToposMorphism_comp_iso t l (s ≫ r) wq
  have h₁ := chartCellPastes_pinned_public a b d i h (h ≫ i) r s (s ≫ r) rfl rfl w₁ w₂ w
    δ δ₁ δ₂ σ τ hδ hδ₁ hδ₂ hσ hτ
  have e : (σ.trans sq).toGeometricIso.beta =
      eqToIso (congrArg (fun m => (R m).geometric.R) wp) ≪≫ (PC g j).symm := by
    rw [ringedIso_trans_beta, hσ, hsq]
    simp
  have h₂ := chartCellPastes_pinned_public a c d g j (h ≫ i) t l (s ≫ r) wp wq w₃ w₄ w
    δ δ₃ δ₄ (σ.trans sq) υ hδ hδ₃ hδ₄ e hυ
  exact squareBaseRingMap_pastes sq h₁ h₂
end HodgeAtoms.Stack.CotangentLocal
