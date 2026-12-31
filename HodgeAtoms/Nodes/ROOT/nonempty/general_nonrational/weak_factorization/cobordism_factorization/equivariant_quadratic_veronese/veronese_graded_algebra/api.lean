module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Restriction of sections in degree `k` of the `d`-th Veronese graded algebra
commutes with transporting a section of `A` in degree `d * k` back to degree `k`. -/
theorem veroneseGradedAlgebra_X_presheaf_map_eqToHom_app {X : Scheme.{u}}
    (A : GradedQuasicoherentAlgebra X) (d k : ℕ) {W₁ W₂ : X.Opens} (g : W₁ ⟶ W₂)
    (w : Γ(A.obj.X (d * k), W₂)) :
    ((veroneseGradedAlgebra A d).obj.X k).presheaf.map g.op
        ((eqToHom (CommMon.veronese_X A.obj d k).symm).app W₂ w) =
      (eqToHom (CommMon.veronese_X A.obj d k).symm).app W₁
        ((A.obj.X (d * k)).presheaf.map g.op w) :=
  (PresheafOfModules.naturality_apply
    (eqToHom (CommMon.veronese_X A.obj d k).symm).val g.op w).symm

end HodgeAtoms
