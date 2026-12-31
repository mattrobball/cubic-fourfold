module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.veronese_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_proj_veronese_projective
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

public section

open AlgebraicGeometry CategoryTheory DirectSum

namespace HodgeAtoms

/-- The relative `Proj` of a graded quasi-coherent algebra on a quasi-compact scheme, with
finitely generated rings of sections and finite homogeneous sections over affine opens, is
Grothendieck-projective over the base. -/
@[blueprint "relative_proj_projective_of_finite_type"]
theorem isGrothendieckProjective_relativeProjToBase_of_finiteType {Y : Scheme.{0}}
    (B : CommMon (GradedObject ℕ Y.Modules)) [∀ n, (B.X n).IsQuasicoherent] [CompactSpace Y]
    (hft : ∀ W : Y.affineOpens, Algebra.FiniteType Γ(Y, W.1) (⨁ n, Γ(B.X n, W.1)))
    (hfin : ∀ (W : Y.affineOpens) (n : ℕ), Module.Finite Γ(Y, W.1) Γ(B.X n, W.1)) :
    IsGrothendieckProjective B.relativeProjToBase := by
  obtain ⟨d, hd, hgen⟩ := exists_veronese_isGeneratedInDegreeOne_of_finiteType B hft
  haveI : SheafOfModules.IsFiniteType ((B.veronese d).X 1) := by
    rw [B.veronese_X d 1]
    exact Scheme.Modules.isFiniteType_of_finite_sections _ fun U hU => hfin ⟨U, hU⟩ (d * 1)
  exact isGrothendieckProjective_relativeProjToBase_of_veronese_isGeneratedInDegreeOne hd hgen

end HodgeAtoms
