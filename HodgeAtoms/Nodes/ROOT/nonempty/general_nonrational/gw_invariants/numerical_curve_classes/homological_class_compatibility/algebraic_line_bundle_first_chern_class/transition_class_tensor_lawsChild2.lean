module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child3
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocycleExtension

/-!
# Exactness of the extension attached to a Čech 1-cocycle

If `U : ι → Opens Y` covers `Y` and `g` is a Čech 1-cocycle of `F` on `U`
(`g_ij + g_jk = g_ik` on `U_i ∩ U_j ∩ U_k`), the short complex `F → E_g → ℤ_Y` of
`cechCocycleExtension` is short exact.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- For an arbitrary universe `u`, let `Y` be a topological space in universe `u`, let `ι` be
an index type in universe `u`, and let `F` be a sheaf of abelian groups on `Y` valued in abelian
groups in universe `u`.  Let `U : ι → Opens Y` be an open cover of `Y`, and let
`g_ij ∈ F(U_i ∩ U_j)` be a Čech 1-cocycle (`g_ij + g_jk = g_ik` on every triple overlap).  Then
the sequence `0 → F → E_g → ℤ_Y → 0` is short exact: `F → E_g` is a monomorphism (already on
presheaves, since `U` covers), `E_g → ℤ_Y` is an epimorphism (locally on `U_k` the section
`(1, (g_ki)_i)` has degree one), and the kernel of the degree map is the image of `F`
(degree-zero sections are compatible families, which glue). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2"]
theorem cechCocycleExtension_shortExact {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y) (_hU : ∀ x : Y, ∃ i, x ∈ U i)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (_hg : ∀ i j k,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    (cechCocycleExtension F U g).ShortExact := by
  have mono_h := cechCocycleExtension_mono_f F U _hU g _hg
  have epi_h := cechCocycleExtension_epi_g F U _hU g _hg
  have exact_h := cechCocycleExtension_exact F U _hU g _hg
  exact ShortComplex.ShortExact.mk' exact_h mono_h epi_h

end HodgeAtoms
