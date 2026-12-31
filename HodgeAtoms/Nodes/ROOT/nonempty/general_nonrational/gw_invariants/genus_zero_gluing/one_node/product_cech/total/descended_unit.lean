module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.total.pullback_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_square_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1

universe w

/-- The descended cotangent map of a square pasted from a square over `η` and a square over a morphism `ι ≅ id`
is the first descended map, the comparison of the identity with `Lι^*`, and the second descended map. -/
@[blueprint "HodgeAtoms.Stack.exists_ringedToposCotangentDescendedMap_unit"]
theorem exists_ringedToposCotangentDescendedMap_unit
    {C₁ C₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    {D₁ D₂ D₃ : Type w} [SmallCategory D₁] [SmallCategory D₂] [SmallCategory D₃]
    {E₁ E₂ : Type w} [SmallCategory E₁] [SmallCategory E₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    {M₁ : GrothendieckTopology E₁} {M₂ : GrothendieckTopology E₂}
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    {B₁ : Sheaf K₁ CommRingCat.{w}} {B₂ : Sheaf K₂ CommRingCat.{w}} {B₃ : Sheaf K₃ CommRingCat.{w}}
    {T₁ : Sheaf M₁ CommRingCat.{w}} {T₂ : Sheaf M₂ CommRingCat.{w}}
    {ε₁ : RingedToposMorphism R₁ B₁} {ε₂ : RingedToposMorphism R₂ B₂} {ε₃ : RingedToposMorphism R₂ B₃}
    {η : RingedToposMorphism R₁ R₂} {ι : RingedToposMorphism R₂ R₂}
    {p₁ : RingedToposMorphism B₁ B₂} {p₂ : RingedToposMorphism B₂ B₃} {p : RingedToposMorphism B₁ B₃}
    {q : RingedToposMorphism T₁ T₂}
    {F₁ : RingedToposMorphism T₁ B₁} {F₂ : RingedToposMorphism T₂ B₂} {F₃ : RingedToposMorphism T₂ B₃}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₃))]
    [(modulePullback R₂ R₂ ι).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₂ ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₂ R₂ (RingedToposMorphism.id R₂)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₂ (RingedToposMorphism.id R₂)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (κ : RingedToposMorphism.Iso ι (RingedToposMorphism.id R₂))
    (e₁ : RingedToposMorphism.Iso (ε₁.comp p₁) (η.comp ε₂))
    (e₂ : RingedToposMorphism.Iso (ε₂.comp p₂) (ι.comp ε₃))
    {d₁ : RingedToposMorphism.Iso (F₁.comp p₁) (q.comp F₂)}
    {d₂ : RingedToposMorphism.Iso (F₂.comp p₂) ((RingedToposMorphism.id T₂).comp F₃)}
    {d : RingedToposMorphism.Iso (F₁.comp p) (q.comp F₃)}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    (hcell : RingedToposChartCellPastes d d₁ d₂ σP
      (ringedToposIsoSymm (RingedToposMorphism.rightUnitor q))) :
    ∃ e : RingedToposMorphism.Iso (ε₁.comp p) (η.comp ε₃),
      ringedToposCotangentDescendedMap.{w} ε₁ ε₃ η p q F₁ F₃ e d =
        ringedToposCotangentDescendedMap.{w} ε₁ ε₂ η p₁ q F₁ F₂ e₁ d₁ ≫
          (totalPullbackTwoMorphismComparison.{w} κ ≪≫
            totalPullbackIdentityComparison.{w} R₂).inv.app
              ((unboundedTotalDirectImage ε₂).obj (ringedToposCotangentComplex.{w} F₂)) ≫
          ringedToposCotangentDescendedMap.{w} ε₂ ε₃ ι p₂ (RingedToposMorphism.id T₂) F₂ F₃ e₂ d₂ := by
  have hA : ∀ {C D : Type w} [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C}
      {K : GrothendieckTopology D} {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      (φ : RingedToposMorphism R S), (modulePullback R S φ).Additive :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have hL : ∀ {C D : Type w} [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C}
      {K : GrothendieckTopology D} {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
      (φ : RingedToposMorphism R S), Functor.HasLeftDerivedFunctor
        ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  let α : RingedToposMorphism.Iso η (η.comp ι) := ringedToposIsoSymm
    ((ringedToposCompWhiskerSecondIso η κ).trans (RingedToposMorphism.rightUnitor η))
  let e : RingedToposMorphism.Iso (ε₁.comp p) (η.comp ε₃) :=
    (ringedToposCompWhiskerSecondIso ε₁ σP).trans
      ((ringedToposIsoSymm (RingedToposMorphism.associator ε₁ p₁ p₂)).trans
        ((ringedToposCompWhiskerFirstIso e₁ p₂).trans
          ((RingedToposMorphism.associator η ε₂ p₂).trans
            ((ringedToposCompWhiskerSecondIso η e₂).trans
              ((ringedToposIsoSymm (RingedToposMorphism.associator η ι ε₃)).trans
                (ringedToposCompWhiskerFirstIso (ringedToposIsoSymm α) ε₃))))))
  have hen : e.toGeometricIso.alpha =
      Functor.isoWhiskerLeft ε₁.geometric.L σP.toGeometricIso.alpha ≪≫
        (Functor.associator ε₁.geometric.L p₁.geometric.L p₂.geometric.L).symm ≪≫
        Functor.isoWhiskerRight e₁.toGeometricIso.alpha p₂.geometric.L ≪≫
        Functor.associator η.geometric.L ε₂.geometric.L p₂.geometric.L ≪≫
        Functor.isoWhiskerLeft η.geometric.L e₂.toGeometricIso.alpha ≪≫
        (Functor.associator η.geometric.L ι.geometric.L ε₃.geometric.L).symm ≪≫
        Functor.isoWhiskerRight α.toGeometricIso.alpha.symm ε₃.geometric.L := by
    simp only [e, RingedToposMorphism.Iso.trans_alpha, ringedToposCompWhiskerFirstIso_alpha,
      ringedToposCompWhiskerSecondIso_alpha, ringedToposIsoSymm_alpha]
    rfl
  have hE := derivedPullbackSquarePaste.{w} ε₁ η ε₂ p₁ p₂ p ε₃ ι η e₁ e₂ σP α e hen
  have hF := ringedToposCotangentBaseChange_of_ring_paste.{w}
    (ringedToposChartCellPastes_baseRingMap hcell)
  refine ⟨e, (ringedToposCotangentDescendedMap_comp.{w} ε₁ ε₂ ε₃ η ι η p₁ p₂ p q
    (RingedToposMorphism.id T₂) q F₁ F₂ F₃ e₁ e₂ e d₁ d₂ d α σP
    (ringedToposIsoSymm (RingedToposMorphism.rightUnitor q)) hE hF).trans ?_⟩
  rw [totalPullbackComparison_unit_app η ι κ, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((totalPullbackTwoMorphismComparison.{w} κ ≪≫
    totalPullbackIdentityComparison.{w} R₂).inv.naturality _).symm

end HodgeAtoms.Stack
