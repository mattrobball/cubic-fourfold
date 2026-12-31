module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.diagonal_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api

public section
open CategoryTheory CategoryTheory.Sheaf RingedToposMorphism
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack
universe u
open SimplicialSpaceEtaleSite

local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option backward.isDefEq.respectTransparency false in
/-- Pasting the ambient square with the identity and immersion squares
gives a single map on the intermediate base ring compatible with both. -/
theorem chartMiddle_ring
    {U V T W : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (d : T ⟶ U) (s : T ⟶ W) (q : W ⟶ V)
    (p : T ⟶ T) (q₀ : W ⟶ W) (t' : U ⟶ W)
    (hp : d = p ≫ d) (hq : q = q₀ ≫ q) (ht : t = t' ≫ q)
    (w : d ≫ t = s ≫ q) (w₀ : p ≫ s = s ≫ q₀) (w' : p ≫ s = d ≫ t')
    (δ : RingedToposMorphism.Iso ((R t).comp (R d)) ((R q).comp (R s)))
    (δ₀ : RingedToposMorphism.Iso ((R s).comp (R p)) ((R q₀).comp (R s)))
    (δ' : RingedToposMorphism.Iso ((R s).comp (R p)) ((R t').comp (R d)))
    (hδ : δ.toGeometricIso.beta = (@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso t d) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism t).1 (pullbackFunctor_isSiteMorphism d).1
    (pullbackFunctor_isSiteMorphism (d ≫ t)).1) ≪≫ eqToIso (congrArg (fun m => (R m).geometric.R) w) ≪≫
      ((@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso q s) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism q).1 (pullbackFunctor_isSiteMorphism s).1
    (pullbackFunctor_isSiteMorphism (s ≫ q)).1)).symm)
    (hδ₀ : δ₀.toGeometricIso.beta = (@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso s p) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism s).1 (pullbackFunctor_isSiteMorphism p).1
    (pullbackFunctor_isSiteMorphism (p ≫ s)).1) ≪≫ eqToIso (congrArg (fun m => (R m).geometric.R) w₀) ≪≫
      ((@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso q₀ s) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism q₀).1 (pullbackFunctor_isSiteMorphism s).1
    (pullbackFunctor_isSiteMorphism (s ≫ q₀)).1)).symm)
    (hδ' : δ'.toGeometricIso.beta = (@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso s p) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism s).1 (pullbackFunctor_isSiteMorphism p).1
    (pullbackFunctor_isSiteMorphism (p ≫ s)).1) ≪≫ eqToIso (congrArg (fun m => (R m).geometric.R) w') ≪≫
      ((@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso t' d) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism t').1 (pullbackFunctor_isSiteMorphism d).1
    (pullbackFunctor_isSiteMorphism (d ≫ t')).1)).symm)
    (h₀ : IsIso (R q₀).structureMap) :
    let m := squareBaseRingMap (R t) (R s) (R q) (R d) δ
    let m₀ := squareBaseRingMap (R s) (R s) (R q₀) (R p) δ₀
    let m' := squareBaseRingMap (R s) (R d) (R t') (R p) δ'
    ∃ z : (ringedInverseImage (R s).geometric).obj (structureSheaf W) ⟶
        (ringedInverseImage (R d).geometric).obj (structureSheaf U),
      z ≫ (R d).structureMap = (R s).structureMap ∧
      m.val ≫ z = (ringedInverseImage (R d).geometric).map (R t).structureMap ∧
      m₀.val ≫ z = m'.val := by
  intro m m₀ m'
  obtain ⟨σ, hσ⟩ := ringedToposMorphism_comp_iso d p d hp
  obtain ⟨τ, hτ⟩ := ringedToposMorphism_comp_iso q q₀ q hq
  obtain ⟨υ, hυ⟩ := ringedToposMorphism_comp_iso q t' t ht
  let ι := RingedToposMorphism.Iso.refl ((R t).comp (R d))
  have hι : ι.toGeometricIso.beta = (@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso t d) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism t).1 (pullbackFunctor_isSiteMorphism d).1
    (pullbackFunctor_isSiteMorphism (d ≫ t)).1) ≪≫
      eqToIso (congrArg (fun m => (R m).geometric.R) (show d ≫ t = d ≫ t from rfl)) ≪≫
      ((@CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso t d) (Type (u + 1)) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism t).1 (pullbackFunctor_isSiteMorphism d).1
    (pullbackFunctor_isSiteMorphism (d ≫ t)).1)).symm := by
    rw [(squareBaseRingMap_diagonal (R t) (R d)).1]
    simp
    rfl
  have h₁ := ringedToposChartCellPastes_baseRingMap
    (chartCellPastes_pinned_public t s s d p d q q₀ q hp hq w w₀ w
      δ δ δ₀ σ τ hδ hδ hδ₀ hσ hτ)
  have h₂ := ringedToposChartCellPastes_baseRingMap
    (chartCellPastes_pinned_public t s d d p d q t' t hp ht w w' rfl
      ι δ δ' σ υ hι hδ hδ' hσ hυ)
  have hi : IsIso m₀.val := squareBaseRingMap_isIso _ _ _ _ δ₀ h₀
  let z := inv m₀.val ≫ m'.val
  have hz : m₀.val ≫ z = m'.val := IsIso.hom_inv_id_assoc _ _
  refine ⟨z, ?_, ?_, hz⟩
  · rw [← cancel_epi m₀.val, ← Category.assoc, hz, ← m'.property, ← m₀.property]
  · refine (congrArg (· ≫ z) h₁).trans
      (Eq.trans ?_ (h₂.symm.trans (squareBaseRingMap_diagonal (R t) (R d)).2))
    rw [Category.assoc, Category.assoc, Category.assoc, hz]

end HodgeAtoms.Stack
