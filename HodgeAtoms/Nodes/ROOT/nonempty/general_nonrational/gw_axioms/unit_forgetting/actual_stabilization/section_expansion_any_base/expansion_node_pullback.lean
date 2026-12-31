module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_ideal_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_node
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_two_generator_pullback
import Mathlib.Tactic.FinCases

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti

/-- At the origin of the nodal model with both section coordinates zero
after specialization, the expansion sheaf has fibre of rank two. -/
theorem expansionSheaf_node_pullback (A : Type u) [CommRing A] (a b : A)
    [(nodeAlgebraSectionSpec A a b).ker.sheaf.IsFinitePresentation]
    [(⊤ : (Spec (.of (NodeAlgebra A (a * b)))).IdealSheafData).sheaf.IsFinitePresentation]
    {B : Type u} [CommRing B] (φ : NodeAlgebra A (a * b) →+* B)
    (hx : φ (NodeAlgebra.coord (a * b) 0) = 0)
    (hy : φ (NodeAlgebra.coord (a * b) 1) = 0)
    (ha : φ (algebraMap A _ a) = 0) (hb : φ (algebraMap A _ b) = 0) :
    Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj
      (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤) ≅
      Scheme.Modules.unit (Spec (.of B)) ⊞ Scheme.Modules.unit (Spec (.of B))) := by
  let R := NodeAlgebra A (a * b)
  let X := Spec (.of R)
  let x : R := NodeAlgebra.coord (a * b) 0
  let y : R := NodeAlgebra.coord (a * b) 1
  let u : R := algebraMap A (NodeAlgebra A (a * b)) a
  let v : R := algebraMap A (NodeAlgebra A (a * b)) b
  let P := Submodule.span R {(![y,v] : Fin 2 → R), (![u,x] : Fin 2 → R)}
  apply expansionSheaf_pullback_twoGenerator (CommRingCat.ofHom φ)
    (nodeAlgebraSectionSpec A a b).ker ⊤ P
  · have ht : (⊤ : X.IdealSheafData).sections ⊤ = ⊤ := by
      rw [Ideal.eq_top_iff_one, Scheme.IdealSheafData.one_mem_sections_iff_le_support_compl,
        Scheme.IdealSheafData.support_top]
      intro z _ hz
      exact hz
    rw [ht, Ideal.comap_top, nodeAlgebraSectionSpec_eq, expansionIdeal_specMap,
      CommRingCat.hom_ofHom, nodeAlgebra_ker_section]
    obtain ⟨e, _⟩ := nodeExpansionModule_presentation A a b
    exact ⟨e.symm⟩
  · intro w hw i
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hw
    change φ ((r • (![y,v] : Fin 2 → R) + s • (![u,x] : Fin 2 → R)) i) = 0
    fin_cases i <;> simp [x, y, u, v, hx, hy, ha, hb]

end HodgeAtoms.Stack
