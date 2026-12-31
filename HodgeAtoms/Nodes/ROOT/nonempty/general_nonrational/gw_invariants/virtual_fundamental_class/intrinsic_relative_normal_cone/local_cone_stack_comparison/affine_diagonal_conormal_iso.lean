module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_conormal_difference_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_conormal_difference_section
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For an affine scheme over `Spec R`, the relative differentials are isomorphic to the conormal
sheaf of the relative diagonal, by an isomorphism sending `d a` to the class of
`pr₂^* a - pr₁^* a`. -/
@[blueprint "affine_diagonal_conormal_iso"]
theorem affineDiagonalConormalIso_exists
    (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W] (s : W ⟶ Spec R) :
    letI : W.Over (Spec R) := ⟨s⟩
    let D := W.relativeDifferentials R
    let diagonal := pullback.diagonal s
    ∃ eDiagonal : D ≅ diagonal.conormal.obj,
      ∀ a : Γ(W, ⊤), ∃ z : Γ(diagonal.ker.sheaf, ⊤),
        diagonal.ker.sheafι.app ⊤ z =
          (pullback.snd s s).appTop a - (pullback.fst s s).appTop a ∧
        eDiagonal.hom.app ⊤ ((W.universalDerivation R).d a) =
          Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.inv ⊤
            (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z) := by
  obtain ⟨eDiagonal, eProp⟩ := affineDiagonalConormalDifferenceIso R s
  refine ⟨eDiagonal, fun a ↦ ?_⟩
  obtain ⟨z, hz⟩ := affineDiagonalConormalDifferenceSection R s a
  exact ⟨z, hz, eProp a z hz⟩

end HodgeAtoms.Stack
