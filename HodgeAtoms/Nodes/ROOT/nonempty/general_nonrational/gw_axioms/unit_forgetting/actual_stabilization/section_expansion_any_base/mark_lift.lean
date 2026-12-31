module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_lift_killing
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_quotient

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The quotient onto the dual marking ideal lifts maps from the marking divisor
through the expansion projection. -/
theorem expansionSheaf_liftMark {X T : Scheme.{u}} (s : T ⟶ X)
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hJ : J.IsEffectiveCartier) (hs : J ≤ s.ker) :
    let k := biprod.inl ≫ cokernel.π (expansionSheafMap X I J) ≫
      eqToHom (expansionSheaf_def X I J).symm
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    ∃ l : T ⟶ projectiveBundle X (expansionSheaf X I J),
      l ≫ p = s ∧ (Scheme.Modules.pullback l).map ((Scheme.Modules.pullback p).map k ≫
        projectiveBundle.universalQuotient X (expansionSheaf X I J)) = 0 := by
  let F : QuasicoherentSheaf X := ⟨expansionSheaf X I J, inferInstance⟩
  let k := biprod.inl ≫ cokernel.π (expansionSheafMap X I J) ≫
    eqToHom (expansionSheaf_def X I J).symm
  let L := (InvertibleSheaf.pullback s).obj hJ.toInvertibleSheaf.dual
  have hq : ∃ q : (Scheme.Modules.pullback s).obj F.obj ⟶ L.obj, Epi q ∧
      (Scheme.Modules.pullback s).map k ≫ q = 0 := by
    dsimp only [L]
    rw [InvertibleSheaf.pullback_obj_obj]
    exact expansionSheaf_markQuotient s I J hJ hs
  obtain ⟨q, hq, hz⟩ := hq
  have : F.obj.IsQuasicoherent := F.property
  obtain ⟨l, hl, h⟩ := projectiveBundle_lift_killing s F L q
  exact ⟨l, hl, (h k).1 hz⟩

end HodgeAtoms.Stack
