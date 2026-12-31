module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.RingTheory.Node.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_two_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_mark

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The two affine charts at a collision with a marking, including the projection on coordinates. -/
theorem expansionSheaf_markCharts (A : Type u) [CommRing A] (a : A)
    (I J : (Spec (CommRingCat.of (Polynomial A))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X - Polynomial.C a})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom =
      Ideal.span {Polynomial.X}) :
    let X := Spec (CommRingCat.of (Polynomial A))
    let Y := projectiveBundle X (expansionSheaf X I J)
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    ∃ (i : Spec (CommRingCat.of (NodeAlgebra A a)) ⟶ Y)
      (j : Spec (CommRingCat.of (Polynomial A)) ⟶ Y)
      (g : (Polynomial A) →ₐ[A] NodeAlgebra A a)
      (h : (Polynomial A) →ₐ[A] (Polynomial A)),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧
      i ≫ p = Spec.map (CommRingCat.ofHom g.toRingHom) ∧
      j ≫ p = Spec.map (CommRingCat.ofHom h.toRingHom) ∧
      g Polynomial.X = NodeAlgebra.coord a 0 ∧
      h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X ∧
      ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j := by
  obtain ⟨c, _⟩ := markExpansionModule_chartPresentation A a
  obtain ⟨e, he, _⟩ := twoGeneratorMark_chartZero A a
  obtain ⟨f, hf, _⟩ := twoGeneratorMark_chartOne A a
  obtain ⟨i, j, hi, hj, hpi, hpj, hc⟩ :=
    expansionSheaf_twoCharts I J (markRelationSubmodule A a)
      (by rw [hI, hJ]; exact c.symm) e.toRingEquiv f.toRingEquiv
  exact ⟨i, j, e.toAlgHom.comp (IsScalarTower.toAlgHom A (Polynomial A) _),
    f.toAlgHom.comp (IsScalarTower.toAlgHom A (Polynomial A) _),
    hi, hj, hpi, hpj, he, hf, hc⟩

end HodgeAtoms.Stack
