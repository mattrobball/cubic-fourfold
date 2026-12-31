module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_lift_killing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_residue_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_residue_invertible

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The new section on the expansion is the lift on which the second
summand of the expansion presentation vanishes. -/
theorem expansionSheaf_liftSection {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (J : C.IdealSheafData) [IsClosedImmersion δ]
    [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    let K := expansionSheaf C δ.ker J
    let p := projectiveBundle.projection C K
    let k := biprod.inr ≫ cokernel.π (C := C.Modules) (expansionSheafMap C δ.ker J) ≫
      eqToHom (expansionSheaf_def C δ.ker J).symm
    ∃ l : S ⟶ projectiveBundle C K, l ≫ p = δ ∧
      (Scheme.Modules.pullback l).map ((Scheme.Modules.pullback p).map k ≫
        projectiveBundle.universalQuotient C K) = 0 := by
  intro K p k
  obtain ⟨q, hq, hk⟩ := expansionSheaf_residueQuotient δ.ker J
  let F : QuasicoherentSheaf C := ⟨K, inferInstance⟩
  have : F.obj.IsQuasicoherent := F.property
  let L : InvertibleSheaf S := ⟨_, sectionResidue_isInvertible hf hδ⟩
  have : Epi ((Scheme.Modules.pullback δ).map q) := inferInstance
  obtain ⟨l, hl, h⟩ := projectiveBundle_lift_killing δ F L ((Scheme.Modules.pullback δ).map q)
  exact ⟨l, hl, (h k).1 (by rw [← Functor.map_comp, hk, Functor.map_zero])⟩

end HodgeAtoms.Stack
