module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Every section of a module pullback along a ringed-topos morphism lies locally in the
span of the evaluations of pulled back sections. -/
@[blueprint "qc_pullback_local_unit_span"]
theorem modulePullback_mem_localSpan_unit (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) (U : Dᵒᵖ)
    (z : ((modulePullback R S φ).obj N).val.obj U) :
    z ∈ (Stacks.SheafOfModules.localSpan ((modulePullback R S φ).obj N) (fun X =>
      {y | ∃ (W : C)
        (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op X.unop))
        (m : N.val.obj (op W)),
        y = evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj ((modulePullback R S φ).obj N))
          φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m)})).obj U := by
  let T : ∀ X : Dᵒᵖ, Set (((modulePullback R S φ).obj N).val.obj X) := fun X =>
    {y | ∃ (W : C)
      (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op X.unop))
      (m : N.val.obj (op W)),
      y = evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj ((modulePullback R S φ).obj N))
        φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m)}
  change z ∈ (Stacks.SheafOfModules.localSpan ((modulePullback R S φ).obj N) T).obj U
  let adj := modulePullbackDirectImageAdjunction R S φ
  have : (moduleDirectImage φ).Additive := by
    have := adj.isRightAdjoint
    exact Functor.additive_of_preserves_binary_products _
  have : Epi (Stacks.SheafOfModules.localSpan ((modulePullback R S φ).obj N) T).ι := by
    refine Stacks.Adjunction.epi_of_unit_comp_map_eq_zero adj _ fun Z q hq => ?_
    have hmate : modulePullbackMateOnTypes φ N Z q = modulePullbackMateOnTypes φ N Z 0 := by
      ext ⟨W⟩ m
      refine evaluateDirectImageSection_ext φ.geometric (V := W) fun V p => ?_
      have hz : evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj ((modulePullback R S φ).obj N))
          φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m) ∈
          (Stacks.SheafOfModules.localSpan ((modulePullback R S φ).obj N) T).obj (op V) :=
        Stacks.SheafOfModules.mem_localSpan ⟨W, p, m, rfl⟩
      have h1 := modulePullbackMateOnTypes_section φ N Z q (op W) m
      have h0 := modulePullbackMateOnTypes_section φ N Z 0 (op W) m
      refine (congrArg (evaluateDirectImageSection φ.geometric p) h1).trans
        (Eq.trans ?_ (congrArg (evaluateDirectImageSection φ.geometric p) h0).symm)
      refine (evaluateDirectImageSection_map φ.geometric _ p _).trans
        (Eq.trans ?_ (evaluateDirectImageSection_map φ.geometric _ p _).symm)
      exact Stacks.SheafOfModules.apply_eq_zero_of_mem_localSpan q hq hz
    have h : adj.homEquiv N Z q = adj.homEquiv N Z 0 := by
      apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map_injective
      rw [modulePullbackMateOnTypes_apply, modulePullbackMateOnTypes_apply] at hmate
      exact (cancel_mono ((eqToIso (moduleDirectImage_comp_underlying φ)).hom.app Z)).1 hmate
    exact (adj.homEquiv_unit N Z q).symm.trans (h.trans ((adj.homEquiv_unit N Z 0).trans
      (by rw [Functor.map_zero, comp_zero])))
  exact Stacks.SheafOfModules.mem_localSpan_of_epi_ι z

end HodgeAtoms.Stack
