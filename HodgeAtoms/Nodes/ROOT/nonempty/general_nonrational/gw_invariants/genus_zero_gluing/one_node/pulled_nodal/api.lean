module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.def.stack_layer.stack_over.slice_of_stack_over_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
/-- Prestable scheme models of the universal curve over scheme tests of the stable maps. -/
theorem PrestableTheory.prestableModels {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) :
    ∀ (W : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack W) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep (fst(T.p, T.q)) t) (C : Scheme.{0}) (f : C ⟶ W),
        TauCeti.AlgebraicGeometry.PrestableFamily f ∧
        HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
        ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase := by
  have h1 := T.universal (fun {D E} (p) (q) =>
    (D = T.B ∧ E = T.C) ∧ HEq p T.p ∧ HEq q T.q)
    ⟨⟨rfl, rfl⟩, HEq.rfl, HEq.rfl⟩
  rw [stableMapUniversalSquareWith_eq] at h1
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p₁, q₁, bCurve, ib, ip, iq,
    hData⟩ := h1
  obtain ⟨hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, -, hP⟩ :=
    hData
  obtain ⟨⟨hB₁, hC₁⟩, hpc, hqc⟩ := hP
  have hslice := sliceModel Y n β iM iB iC p₁ q₁ bCurve ib p₀ mp ip iq hiM hiB hiC
  letI := degreeStableMapProperty_isClosed Y n β
  have eqB := (congrArg StackInGroupoids.toSchPseudofunctor hB₁).symm.trans
    (StackOver.ofSlice_toSchPseudofunctor hBG hBS)
  have eqC := (congrArg StackInGroupoids.toSchPseudofunctor hC₁).symm.trans
    (StackOver.ofSlice_toSchPseudofunctor hCG hCS)
  exact HodgeAtoms.modelsOfCompEq (X' := (stableMapDMRealization Y n β).X)
    (S' := T.B) (F' := T.C) (Xa := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    rfl eqB eqC p₁ q₁ T.p hpc.symm T.q hqc.symm hslice

end HodgeAtoms.Stack
