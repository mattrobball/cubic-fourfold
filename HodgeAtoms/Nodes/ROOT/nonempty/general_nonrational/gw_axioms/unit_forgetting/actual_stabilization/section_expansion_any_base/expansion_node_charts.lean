module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_two_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The two affine charts at a node, including the projection on coordinates. -/
theorem expansionSheaf_nodeCharts (A : Type u) [CommRing A] (a b : A)
    (I J : (Spec (CommRingCat.of (NodeAlgebra A (a * b)))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      ⊤) :
    let X := Spec (CommRingCat.of (NodeAlgebra A (a * b)))
    let Y := projectiveBundle X (expansionSheaf X I J)
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    ∃ (i : Spec (CommRingCat.of (NodeAlgebra A a)) ⟶ Y)
      (j : Spec (CommRingCat.of (NodeAlgebra A b)) ⟶ Y)
      (g : (NodeAlgebra A (a * b)) →ₐ[A] NodeAlgebra A a)
      (h : (NodeAlgebra A (a * b)) →ₐ[A] (NodeAlgebra A b)),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧
      i ≫ p = Spec.map (CommRingCat.ofHom g.toRingHom) ∧
      j ≫ p = Spec.map (CommRingCat.ofHom h.toRingHom) ∧
      g (NodeAlgebra.coord (a * b) 0) = NodeAlgebra.coord a 0 ∧
      g (NodeAlgebra.coord (a * b) 1) = algebraMap A (NodeAlgebra A a) b * NodeAlgebra.coord a 1 ∧
      h (NodeAlgebra.coord (a * b) 0) = algebraMap A (NodeAlgebra A b) a * NodeAlgebra.coord b 1 ∧
      h (NodeAlgebra.coord (a * b) 1) = NodeAlgebra.coord b 0 ∧
      ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j := by
  obtain ⟨c, _⟩ := nodeExpansionModule_chartPresentation A a b
  obtain ⟨e, he, he', _⟩ := twoGeneratorNode_chartZero A a b
  obtain ⟨f, hf, hf', _⟩ := twoGeneratorNode_chartOne A a b
  obtain ⟨i, j, hi, hj, hpi, hpj, hc⟩ :=
    expansionSheaf_twoCharts I J (nodeRelationSubmodule A a b)
      (by rw [hI, hJ]; exact c.symm) e.toRingEquiv f.toRingEquiv
  exact ⟨i, j, e.toAlgHom.comp (IsScalarTower.toAlgHom A (NodeAlgebra A (a * b)) _),
    f.toAlgHom.comp (IsScalarTower.toAlgHom A (NodeAlgebra A (a * b)) _),
    hi, hj, hpi, hpj, he, he', hf, hf', hc⟩

end HodgeAtoms.Stack
