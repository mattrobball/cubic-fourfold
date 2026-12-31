module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The `d`-th Veronese graded quasi-coherent `𝒪_X`-algebra `A^{(d)}` of a graded
quasi-coherent algebra `A`: its degree-`k` component is `A_{d·k}`, with unit and
homogeneous multiplication inherited from `A`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra"]
noncomputable def veroneseGradedAlgebra {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) : GradedQuasicoherentAlgebra X :=
  ⟨A.obj.veronese d, (isGradedQuasicoherentAlgebra_iff _).2 fun k ↦
    CommMon.isQuasicoherent_veronese_X A.obj d k⟩

end HodgeAtoms

end
