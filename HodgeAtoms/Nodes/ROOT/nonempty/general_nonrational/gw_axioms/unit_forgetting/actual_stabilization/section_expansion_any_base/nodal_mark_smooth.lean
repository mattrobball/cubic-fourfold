module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.common_chart_mark_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_model_section_smooth
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- For a nodal curve with a section `δ` and an ideal `J` that is trivial near a geometric point of
`δ`, a lift of `δ` to the expansion on which the tautological quotient vanishes on the second
summand is smooth at this point. -/
theorem expansionSheaf_nodal_mark_smooth {C S : Scheme.{u}} (f : C ⟶ S)
    (hf : AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [hcl : IsClosedImmersion δ]
    (J : C.IdealSheafData) [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    [LocallyOfFinitePresentation (projectiveBundle.projection C (expansionSheaf C δ.ker J) ≫ f)]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S)
    (hj : δ (z default) ∉ J.support)
    (t : S ⟶ projectiveBundle C (expansionSheaf C δ.ker J))
    (ht : t ≫ projectiveBundle.projection C (expansionSheaf C δ.ker J) = δ)
    (h0 : (Scheme.Modules.pullback (t)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection C (expansionSheaf C δ.ker J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap C δ.ker J) ≫
          eqToHom (expansionSheaf_def C δ.ker J).symm) ≫
        projectiveBundle.universalQuotient C (expansionSheaf C δ.ker J)) = 0) :
    t (z default) ∈
      (projectiveBundle.projection C (expansionSheaf C δ.ker J) ≫ f).smoothLocus := by
  obtain ⟨A, inst, base, hb, a, b, U, r, g, hr, hg, hit, hw, hi, hJ⟩ :=
    exists_expansionNodeChart hf hδ J (z default) hj
  obtain ⟨y, hy⟩ := hit
  obtain ⟨w, hw'⟩ := Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed r (z ≫ δ) y
    (by rw [hy, Scheme.Hom.comp_apply])
  have hk := nodeSectionIdeal_isFinitePresentation A a b
  have hl := (Scheme.IdealSheafData.isEffectiveCartier_top
    (Spec (.of (TauCeti.NodeAlgebra A (a * b))))).isInvertible_sheaf
  have hlt := Scheme.Modules.isFinitePresentation_of_isInvertible
    (⊤ : (Spec (.of (TauCeti.NodeAlgebra A (a * b)))).IdealSheafData).sheaf
  exact expansionSheaf_mark_smooth_of_common_chart f
    (Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A (a * b))))) base r g hw
    δ.ker J (nodeAlgebraSectionSpec A a b).ker ⊤ hi
    (hJ.trans (Scheme.IdealSheafData.comap_top g).symm)
    (fun z' hz' x => expansionSheaf_nodeModel_section_smooth A a b z' hz' x) w (z ≫ t)
    (by rw [Category.assoc, ht, hw'])
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp z t _ h0) default

end HodgeAtoms.Stack
