module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.stacks_ample_conversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- TauCeti relative ampleness of a line-bundle class implies Stacks relative ampleness of the
underlying invertible module, for a quasi-compact morphism. -/
theorem stacksIsRelativelyAmple_of_isRelativelyAmple {X S : Scheme.{0}} (f : X ⟶ S) [QuasiCompact f]
    (L : InvertibleSheaf X) [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : (LineBundleClass.mk L).IsRelativelyAmple f) :
    Stacks.RelativeAmple.IsRelativelyAmple f L.obj := by
  refine ⟨inferInstance, fun V hV => ?_⟩
  have h := hL.isAmple_pullback V hV
  rw [LineBundleClass.pullback_mk] at h
  haveI : Stacks.Ample.IsInvertibleModule _ ((InvertibleSheaf.pullback (f ⁻¹ᵁ V).ι).obj L).obj :=
    BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  exact stacksIsAmple_of_tauCetiIsAmple ((InvertibleSheaf.pullback (f ⁻¹ᵁ V).ι).obj L) h

end HodgeAtoms
