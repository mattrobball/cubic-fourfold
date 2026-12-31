module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatGroupoid

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem StableMapMarkedCotangentPresentation.curve_groupoid
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    let U := tautologicalCurve Y n β
    ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension U.1).obj ⟨T⟩) := by
  intro U T
  have e : (p.eU.app ⟨T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence T.unop
  let down : ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨T⟩) ⥤
      p.U.toSchPseudofunctor.obj ⟨T⟩ := ULiftHom.down
  have h : ((p.eU.app ⟨T⟩).toFunctor ⋙ down).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ e ULiftHom.equiv.isEquivalence_inverse
  exact @Stacks.CategoryTheory.isGroupoid_of_fullyFaithful _ _ _ _
    ((p.eU.app ⟨T⟩).toFunctor ⋙ down) h.full h.faithful (p.U.isGroupoid T.unop)

end HodgeAtoms.Stack
