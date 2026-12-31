module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_two_cell_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.base_ring_map_pulled_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.section_square_ring_map

/-!
# The base ring map of a square of Deligne-Mumford stacks on section pairs

In a square of Deligne-Mumford stacks, the ring map between the double inverse images of the
structure sheaf takes a function pulled back along two successive section pairs to the function
pulled back along two successive section pairs of the other side with the same composite.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

set_option quotPrecheck false in
local notation "Jet" X:max => etaleTopology (StackInGroupoids.toSchPseudofunctor X)

/-- Composing the map given by a section with a map of sheaves gives the map of its image. -/
private theorem secMap_comp {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) {U : C}
    {F G : Sheaf J (Type w)} (x : F.obj.obj (op U)) (k : F ⟶ G) :
    SecMap J U F x ≫ k = SecMap J U G (k.hom.app (op U) x) := by
  refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm
    (yonedaEquiv.symm x) k).symm.trans ?_
  refine congrArg ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) G).symm ?_
  apply yonedaEquiv.injective
  refine (yonedaEquiv_comp (yonedaEquiv.symm x) k.hom).trans ?_
  exact (congrArg (k.hom.app (op U)) (Equiv.apply_symm_apply yonedaEquiv x)).trans
    (Equiv.apply_symm_apply yonedaEquiv _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Let `γ : g ≫ p ≅ q ≫ h` be a square of Deligne-Mumford stacks. Let `σ`, `τ` be section pairs
along `p`, `g` and `σ'`, `τ'` section pairs along `h`, `q` such that the cell `γ` takes the composite
of the first two to the composite of the last two. Then the base ring map of the square takes the
function pulled back along `σ` and `τ` to the function pulled back along `σ'` and `τ'`. -/
@[blueprint "square_ring_map_section_pairs"]
theorem squareBaseRingMap_sectionPairs {X S Y R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y)
    (hR : IsDeligneMumford R) (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ R.toSchPseudofunctor)
    (h : R.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (γ : g ≫ p ≅ q ≫ h)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U' : AlgebraicSpaceEtaleObject R.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (σ : (sectionPairPresheaf p V hS hX).obj (op U))
    (τ : (sectionPairPresheaf g U hX hY).obj (op W))
    (σ' : (sectionPairPresheaf h V hS hR).obj (op U'))
    (τ' : (sectionPairPresheaf q U' hR hY).obj (op W))
    (H : (⟨(etaleCompositeSectionPair p g hS hX hY V U W σ τ).1,
        (etaleCompositeSectionPair p g hS hX hY V U W σ τ).2 ≪≫ Bicategory.whiskerLeftIso W.v γ⟩ :
          (sectionPairPresheaf (q ≫ h) V hS hY).obj (op W)) =
      etaleCompositeSectionPair h q hS hR hY V U' W σ' τ')
    (z : (structureSheafCommRing S.toSchPseudofunctor).obj.obj (op V)) :
    cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hX hY).geometric
        (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism p hS hX)
          (inducedEtaleRingedToposMorphism q hR hY) (inducedEtaleRingedToposMorphism h hS hR)
          (inducedEtaleRingedToposMorphism g hX hY)
          ((ringedToposIsoSymm (etaleRingedToposCompositionIso p g hS hX hY)).trans
            ((etaleRingedToposTwoCellIso hS hY γ).trans
              (etaleRingedToposCompositionIso h q hS hR hY)))).1
        ((sectionPairsToEtaleInverseImage hX hY g U).hom.app (op W) τ)
        (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism p hS hX).geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hS hX p V).hom.app (op U) σ) z) =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism q hR hY).geometric (𝟙 _)
        ((sectionPairsToEtaleInverseImage hR hY q U').hom.app (op W) τ')
        (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism h hS hR).geometric
          (inducedEtaleRingedToposMorphism h hS hR).structureMap
          ((sectionPairsToEtaleInverseImage hS hR h V).hom.app (op U') σ') z) := by
  refine squareBaseRingMap_pulledBackRingSections _ _ _ _ _ _ _ _ _ ?_ z
  let Q := (presheafToSheaf (Jet S) (Type (u + 1))).obj (yoneda.obj V)
  let L := (inducedEtaleRingedToposMorphism g hX hY).geometric.L
  let L' := (inducedEtaleRingedToposMorphism q hR hY).geometric.L
  let c₁ := etaleCompositionGeometricInverseImageIso p g hS hX hY
  let c₂ := etaleCompositionGeometricInverseImageIso h q hS hR hY
  let t := (etaleRingedToposTwoCellIso hS hY γ).toGeometricIso.alpha
  have s₁ := etaleCompositionGeometricInverseImageIso_inv_sections p g hS hX hY V U W σ τ
  have s₂ := etaleCompositionGeometricInverseImageIso_inv_sections h q hS hR hY V U' W σ' τ'
  have hα : ((ringedToposIsoSymm (etaleRingedToposCompositionIso p g hS hX hY)).trans
      ((etaleRingedToposTwoCellIso hS hY γ).trans
        (etaleRingedToposCompositionIso h q hS hR hY))).toGeometricIso.alpha.hom.app Q =
      c₁.inv.app Q ≫ t.hom.app Q ≫ c₂.hom.app Q := by
    rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      ringedToposIsoSymm_alpha, etaleRingedToposCompositionIso_toGeometricIso_alpha,
      etaleRingedToposCompositionIso_toGeometricIso_alpha]
    rfl
  have s₃ : (t.hom.app Q).hom.app (op W)
      ((sectionPairsToEtaleInverseImage hS hY (g ≫ p) V).hom.app (op W)
        (etaleCompositeSectionPair p g hS hX hY V U W σ τ)) =
      (sectionPairsToEtaleInverseImage hS hY (q ≫ h) V).hom.app (op W)
        (etaleCompositeSectionPair h q hS hR hY V U' W σ' τ') :=
    (etaleRingedToposTwoCellIso_alpha_sectionPairs hS hY γ V W _).trans
      (congrArg ((sectionPairsToEtaleInverseImage hS hY (q ≫ h) V).hom.app (op W)) H)
  refine (congrArg (fun k => _ ≫ L.map _ ≫ k) hα).trans ?_
  have r₁ := (congrArg₂ (fun x y => x ≫ L.map y ≫ c₁.inv.app Q)
    (secMap_comp (Jet Y) (U := W) (F := (sectionPairFunctor g hX hY).obj U) τ
      (sectionPairsToEtaleInverseImage hX hY g U))
    (secMap_comp (Jet X) (U := U) (F := (sectionPairFunctor p hS hX).obj V) σ
      (sectionPairsToEtaleInverseImage hS hX p V))).symm.trans
    (s₁.trans (secMap_comp (Jet Y) _ (sectionPairsToEtaleInverseImage hS hY (g ≫ p) V)))
  have r₂ := (congrArg₂ (fun x y => x ≫ L'.map y ≫ c₂.inv.app Q)
    (secMap_comp (Jet Y) (U := W) (F := (sectionPairFunctor q hR hY).obj U') τ'
      (sectionPairsToEtaleInverseImage hR hY q U'))
    (secMap_comp (Jet R) (U := U') (F := (sectionPairFunctor h hS hR).obj V) σ'
      (sectionPairsToEtaleInverseImage hS hR h V))).symm.trans
    (s₂.trans (secMap_comp (Jet Y) _ (sectionPairsToEtaleInverseImage hS hY (q ≫ h) V)))
  have s₁' := congrArg (· ≫ t.hom.app Q ≫ c₂.hom.app Q) r₁
  have s₂' := congrArg (· ≫ c₂.hom.app Q) r₂
  simp only [Category.assoc] at s₁' s₂'
  refine s₁'.trans ?_
  refine Eq.trans ?_ (s₂'.symm.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c₂.hom.app Q) ?_)
    refine (secMap_comp _ _ _).trans ?_
    exact congrArg (fun x => SecMap (Jet Y) W _ x) s₃
  · refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_app c₂ Q)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- Let `ρ : t ≅ i ≫ M` be a 2-cell of morphisms of Deligne-Mumford stacks. There is a map of sheaves of
rings from the inverse image along `t` to the inverse image along `i`, given on underlying sheaves by `ρ`
and the pullback of functions along `M`. It is compatible with the structure maps. If `ρ` takes a section
pair along `t` to the composite of section pairs along `M` and `i`, the map takes the function pulled back
along the first to the function pulled back along the other two. -/
theorem exists_twoCellRingMap {X R Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hR : IsDeligneMumford R) (hY : IsDeligneMumford Y)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (i : Y.toSchPseudofunctor ⟶ R.toSchPseudofunctor)
    (M : R.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (ρ : t ≅ i ≫ M) :
    ∃ s : (ringedInverseImage (inducedEtaleRingedToposMorphism t hX hY).geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor) ⟶
        (ringedInverseImage (inducedEtaleRingedToposMorphism i hR hY).geometric).obj
          (structureSheafCommRing R.toSchPseudofunctor),
      s ≫ (inducedEtaleRingedToposMorphism i hR hY).structureMap =
        (inducedEtaleRingedToposMorphism t hX hY).structureMap ∧
      (sheafCompose (Jet Y) (forget CommRingCat.{u + 1})).map s =
        ((etaleRingedToposTwoCellIso hX hY ρ).toGeometricIso.alpha ≪≫
            (etaleRingedToposCompositionIso M i hX hR hY).toGeometricIso.alpha).hom.app
          ((sheafCompose (Jet X) (forget CommRingCat.{u + 1})).obj
            (structureSheafCommRing X.toSchPseudofunctor)) ≫
          (inducedEtaleRingedToposMorphism i hR hY).geometric.L.map
            ((sheafCompose (Jet R) (forget CommRingCat.{u + 1})).map
              (inducedEtaleRingedToposMorphism M hX hR).structureMap) ∧
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (U' : AlgebraicSpaceEtaleObject R.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (p : (sectionPairPresheaf t V hX hY).obj (op W))
        (σ' : (sectionPairPresheaf M V hX hR).obj (op U'))
        (τ' : (sectionPairPresheaf i U' hR hY).obj (op W)),
        (⟨p.1, p.2 ≪≫ Bicategory.whiskerLeftIso W.v ρ⟩ :
            (sectionPairPresheaf (i ≫ M) V hX hY).obj (op W)) =
          etaleCompositeSectionPair M i hX hR hY V U' W σ' τ' →
        ∀ z : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V),
          cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism t hX hY).geometric s
              ((sectionPairsToEtaleInverseImage hX hY t V).hom.app (op W) p) z =
            cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i hR hY).geometric (𝟙 _)
              ((sectionPairsToEtaleInverseImage hR hY i U').hom.app (op W) τ')
              (cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism M hX hR).geometric
                (inducedEtaleRingedToposMorphism M hX hR).structureMap
                ((sectionPairsToEtaleInverseImage hX hR M V).hom.app (op U') σ') z) := by
  let e := (etaleRingedToposTwoCellIso hX hY ρ).trans (etaleRingedToposCompositionIso M i hX hR hY)
  obtain ⟨s, h₁, h₂⟩ := exists_compositeRingMap (inducedEtaleRingedToposMorphism M hX hR)
    (inducedEtaleRingedToposMorphism i hR hY) (inducedEtaleRingedToposMorphism t hX hY) e
  refine ⟨s, h₁, h₂, ?_⟩
  intro V U' W p σ' τ' H z
  refine compositeRingMap_pulledBackRingSections _ _ _ e s h₂ _ _ _ ?_ z
  let Q := (presheafToSheaf (Jet X) (Type (u + 1))).obj (yoneda.obj V)
  let L' := (inducedEtaleRingedToposMorphism i hR hY).geometric.L
  let c₂ := etaleCompositionGeometricInverseImageIso M i hX hR hY
  let q := (etaleRingedToposTwoCellIso hX hY ρ).toGeometricIso.alpha
  have s₂ := etaleCompositionGeometricInverseImageIso_inv_sections M i hX hR hY V U' W σ' τ'
  have hα : e.toGeometricIso.alpha.hom.app Q = q.hom.app Q ≫ c₂.hom.app Q := by
    rw [RingedToposMorphism.Iso.trans_alpha, etaleRingedToposCompositionIso_toGeometricIso_alpha]
    rfl
  have s₃ : (q.hom.app Q).hom.app (op W)
      ((sectionPairsToEtaleInverseImage hX hY t V).hom.app (op W) p) =
      (sectionPairsToEtaleInverseImage hX hY (i ≫ M) V).hom.app (op W)
        (etaleCompositeSectionPair M i hX hR hY V U' W σ' τ') :=
    (etaleRingedToposTwoCellIso_alpha_sectionPairs hX hY ρ V W _).trans
      (congrArg ((sectionPairsToEtaleInverseImage hX hY (i ≫ M) V).hom.app (op W)) H)
  refine (congrArg (_ ≫ ·) hα).trans ?_
  have r₂ := (congrArg₂ (fun x y => x ≫ L'.map y ≫ c₂.inv.app Q)
    (secMap_comp (Jet Y) (U := W) (F := (sectionPairFunctor i hR hY).obj U') τ'
      (sectionPairsToEtaleInverseImage hR hY i U'))
    (secMap_comp (Jet R) (U := U') (F := (sectionPairFunctor M hX hR).obj V) σ'
      (sectionPairsToEtaleInverseImage hX hR M V))).symm.trans
    (s₂.trans (secMap_comp (Jet Y) _ (sectionPairsToEtaleInverseImage hX hY (i ≫ M) V)))
  have s₂' := congrArg (· ≫ c₂.hom.app Q) r₂
  simp only [Category.assoc] at s₂'
  refine Eq.trans ?_ (s₂'.symm.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c₂.hom.app Q) ?_)
    refine (secMap_comp _ _ _).trans ?_
    exact congrArg (fun x => SecMap (Jet Y) W _ x) s₃
  · refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_app c₂ Q)).trans (Category.comp_id _)

end HodgeAtoms.Stack
