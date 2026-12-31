module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.cell_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces

universe u

local notation "Ringed" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "Cmp" d:arg p:arg =>
  @CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (pullbackFunctorCompIso d p) (Type _) _ (topology _) (topology _) (topology _)
    (pullbackFunctor_isSiteMorphism d).1 (pullbackFunctor_isSiteMorphism p).1
    (pullbackFunctor_isSiteMorphism (p ≫ d)).1

/-- For maps of semisimplicial spaces with `m = pJ ≫ pI = p₁ ≫ c`, the canonical squares over `pI`, `pJ` and
the canonical square over `c` paste to one and the same square over `m`. -/
@[blueprint "HodgeAtoms.Stack.SimplicialSpaceEtaleSite.exists_chartCellPastes_unit"]
theorem exists_chartCellPastes_unit {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (f : A ⟶ S) (q : T ⟶ S) (g : B ⟶ T) (a : B ⟶ A) (b : D ⟶ B) (m : D ⟶ A)
    (q' : U ⟶ T) (g' : D ⟶ U) (c : U ⟶ A)
    (hm : m = b ≫ a) (hm' : m = g' ≫ c)
    (w₁ : a ≫ f = g ≫ q) (w₂ : b ≫ g = g' ≫ q') (w₀ : c ≫ f = q' ≫ q)
    (d₁ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed a)) ((Ringed q).comp (Ringed g)))
    (d₂ : RingedToposMorphism.Iso ((Ringed g).comp (Ringed b)) ((Ringed q').comp (Ringed g')))
    (δ₀ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed c)) ((Ringed q).comp (Ringed q')))
    (σP : RingedToposMorphism.Iso (Ringed m) ((Ringed a).comp (Ringed b)))
    (σP' : RingedToposMorphism.Iso (Ringed m) ((Ringed c).comp (Ringed g')))
    (h₁ : d₁.toGeometricIso.beta = Cmp f a ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₁) ≪≫ (Cmp q g).symm)
    (h₂ : d₂.toGeometricIso.beta = Cmp g b ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₂) ≪≫ (Cmp q' g').symm)
    (h₀ : δ₀.toGeometricIso.beta = Cmp f c ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₀) ≪≫ (Cmp q q').symm)
    (hσ : σP.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hm) ≪≫ (Cmp a b).symm)
    (hσ' : σP'.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hm') ≪≫ (Cmp c g').symm) :
    ∃ δ : RingedToposMorphism.Iso ((Ringed f).comp (Ringed m))
        ((Ringed q).comp ((Ringed q').comp (Ringed g'))),
      RingedToposChartCellPastes δ d₁
        (d₂.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) σP
        (ringedToposIsoSymm (RingedToposMorphism.rightUnitor _)) ∧
      RingedToposChartCellPastes δ δ₀
        (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)) σP'
        (ringedToposIsoSymm (RingedToposMorphism.rightUnitor _)) := by
  have w : m ≫ f = g' ≫ q' ≫ q := by
    rw [hm', Category.assoc, w₀]
  obtain ⟨δ, hδ⟩ := ringedToposMorphism_square_iso f m (q' ≫ q) g' w
  obtain ⟨σQ, hσQ⟩ := ringedToposMorphism_comp_iso q q' (q' ≫ q) rfl
  obtain ⟨ι, hι⟩ := ringedToposMorphism_square_iso q' g' q' g' rfl
  have hιr : ι = RingedToposMorphism.Iso.refl _ := by
    have hb : ι.toGeometricIso.beta = Iso.refl _ := by
      rw [hι]
      exact Iso.self_symm_id _
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [RingedToposMorphism.Iso.refl_alpha]
    rw [geometricIso_beta_eq_conjugate] at hb
    have hs : ι.toGeometricIso.alpha.symm = Iso.refl _ := by
      apply (conjugateIsoEquiv _ _).injective
      rw [hb]
      apply Iso.ext
      exact (conjugateEquiv_id _).symm
    exact congrArg Iso.symm hs
  have k₁ := chartCellPastes_pinned_public f g g' a b m q q' (q' ≫ q) hm rfl w₁ w₂ w
    δ d₁ d₂ σP σQ hδ h₁ h₂ hσ hσQ
  have k₂ := chartCellPastes_pinned_public f q' g' c g' m q q' (q' ≫ q) hm' rfl w₀ rfl w
    δ δ₀ ι σP' σQ hδ h₀ hι hσ' hσQ
  rw [hιr] at k₂
  exact exists_ringedToposChartCellPastes_unit k₁ k₂

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
