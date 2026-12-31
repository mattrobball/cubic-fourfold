module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_nodal_of_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_model_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_support


public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Given collision charts, étale comparison and étale postcomposition,
expanding a pointed prestable curve at a section produces a nodal family,
including when the section meets a marking or passes through a node. -/
theorem expansionSheaf_atWorstNodal {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S)
    [δ.ker.sheaf.IsFinitePresentation] [(∏ i, (P.marking i).ker).sheaf.IsFinitePresentation]
    (collision : ∀ (s : S) (i : Fin n), δ s = P.marking i s →
      let K := expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)
      let p := projectiveBundle.projection P.total K
      ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle P.total K),
        Etale e ∧ (∀ y, p y = δ s → y ∈ Set.range e) ∧
        AtWorstNodalOfRelativeDimensionOne (e ≫ p ≫ P.toBase))
    (compare : ∀ {D U T : Scheme.{u}} (d : D ⟶ T) (base : T ⟶ S)
      (t : U ⟶ P.total) (g : U ⟶ D) [Etale t] [Etale g],
      t ≫ P.toBase = g ≫ d ≫ base →
      ∀ (K L : D.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation],
        δ.ker.comap t = K.comap g → (∏ j, (P.marking j).ker).comap t = L.comap g →
        AtWorstNodalOfRelativeDimensionOne
          (projectiveBundle.projection D (expansionSheaf D K L) ≫ d) →
        let M := expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)
        let p := projectiveBundle.projection P.total M
        ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle P.total M) (v : W ⟶ T),
          Etale e ∧ Set.range e = p ⁻¹' Set.range t ∧ e ≫ p ≫ P.toBase = v ≫ base ∧
          AtWorstNodalOfRelativeDimensionOne v)
    (post : ∀ {W T : Scheme.{u}} {v : W ⟶ T}, AtWorstNodalOfRelativeDimensionOne v →
      ∀ (base : T ⟶ S) [Etale base], AtWorstNodalOfRelativeDimensionOne (v ≫ base)) :
    AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection P.total
        (expansionSheaf P.total δ.ker (∏ i, (P.marking i).ker)) ≫ P.toBase) := by
  have hf := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.toBase)
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  let J := ∏ i, (P.marking i).ker
  have hJ : J.IsEffectiveCartier := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  apply expansionSheaf_atWorstNodal_of_charts hf δ.ker J hJ
  intro x hx
  change x ∈ (δ.ker.support : Set P.total) at hx
  rw [δ.support_ker, (IsClosedImmersion.isClosedEmbedding δ).isClosed_range.closure_eq] at hx
  obtain ⟨s, rfl⟩ := hx
  by_cases hs : δ s ∈ J.support
  · obtain ⟨i, h⟩ := (mem_markingIdeal_support_iff P hδ s).mp hs
    exact collision s i h
  obtain ⟨A, inst, base, hb, a, b, U, t, g, ht, hg, hit, hw, hi, hj⟩ :=
    exists_expansionNodeChart hf hδ J s hs
  let D := Spec (.of (NodeAlgebra A (a * b)))
  have hk := nodeSectionIdeal_isFinitePresentation A a b
  have hl := (Scheme.IdealSheafData.isEffectiveCartier_top D).isInvertible_sheaf
  have hlt := Scheme.Modules.isFinitePresentation_of_isInvertible (⊤ : D.IdealSheafData).sheaf
  obtain ⟨W, e, v, he, hr, heq, hn⟩ := compare
    (Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))) base t g hw
    (nodeAlgebraSectionSpec A a b).ker ⊤ hi
    (hj.trans (Scheme.IdealSheafData.comap_top g).symm) (expansion_nodeModel_atWorstNodal A a b)
  refine ⟨W, e, he, fun y hy => ?_, ?_⟩
  · rw [hr, Set.mem_preimage, hy]
    exact hit
  · rw [heq]
    exact post hn base

end HodgeAtoms.Stack
