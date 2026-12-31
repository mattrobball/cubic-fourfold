module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.universal_curve_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.equiv_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] strongTransCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ} {T : PrestableTheory Y k β}


/-- The comparison from a given curve model to the canonical universal
prestable curve is a fibrewise equivalence over the ground scheme. -/
theorem curveModel_toUniversalEquivalence (μ : T.CurveModel)
    (hG : ∀ V : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid ((prestableCurveStack k (Spec (.of ℂ))).obj ⟨V⟩))
    (hS : (prestableCurveStack k (Spec (.of ℂ))).IsStack (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hCG : ∀ V : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))) :
    ∃ f : StackOver.Hom curves(T) (StackOver.ofSlice
      ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) hCG hCS), f.left.IsFiberwiseEquiv := by
  let B₀ : StackOver (Spec (.of ℂ)) :=
    StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ))) hG hS
  let 𝒞₀ : StackOver (Spec (.of ℂ)) :=
    StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) hCG hCS
  let q0 : StackInGroupoids.Hom 𝒞₀.X B₀.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} k).projectionOver (Spec (.of ℂ)))
  have hex : ∃ f : StackOver.Hom curves(T) 𝒞₀, f.left.IsFiberwiseEquiv := by
    obtain ⟨b_c, c_c, hcomm_c, hb_c, hc_c⟩ :=
      exists_universalCurve_product k (Spec (.of ℂ))
    obtain ⟨a, ⟨ha_b⟩, ⟨ha_s⟩⟩ := exists_hom_of_product_over_scheme b_c
      (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))) hb_c μ.b T.theory.b
    let a' : StackInGroupoids.Hom T.base.X B₀.X := a
    let m₀ : CurveStackModel k q0 B₀.toBase :=
      { b := b_c
        c := c_c
        comm := hcomm_c
        base_equiv := hb_c
        curve_equiv := fun Tt => by
          have heq : q0.vcomp B₀.toBase =
              sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) :=
            sliceExtensionMap_comp_sliceToBase _
          rw [heq]
          exact hc_c Tt }
    obtain ⟨t, η, eps, -⟩ := nodeSectionProduct m₀ a' T.q μ.c
      (μ.comm.symm ≪≫ Bicategory.whiskerLeftIso T.q ha_b.symm)
    refine ⟨Over.homMk t (hom_schemeStack_eq_of_iso ?_), ?_⟩
    · exact Bicategory.whiskerLeftIso t
        (eqToIso (sliceExtensionMap_comp_sliceToBase
          ((universalPrestableCurve.{0} k).projectionOver (Spec (.of ℂ)))).symm) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) t q0 B₀.toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eps B₀.toBase ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) T.q a' B₀.toBase ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) T.q
          (show a'.vcomp B₀.toBase ≅ T.theory.b from ha_s)
    · exact fiberwiseEquiv_of_curveStackModels μ.toCurveStackModel m₀ a' t η eps
        ⟨show a'.vcomp B₀.toBase ≅ T.theory.b from ha_s⟩
  exact hex

end HodgeAtoms.Stack
