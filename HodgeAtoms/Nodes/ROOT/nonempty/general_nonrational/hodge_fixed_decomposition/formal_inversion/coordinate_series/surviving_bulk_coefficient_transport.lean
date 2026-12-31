module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms

/-- Transport of the surviving bulk coefficient identity along an identification
`X = AlgCat.of ℂ T` of complex algebras with topologies and coordinates: if the identity
holds for every bulk-free substitution on `X` with its operators and coordinates (for the
given coefficient and restriction maps out of `X`), then it holds on `T` for the given
operators and substitution, with values transported by `eqToIso`. -/
@[blueprint "surviving_bulk_coefficient_transport"]
theorem surviving_bulk_coefficient_transport
    {S : Type} [CommRing S] [Algebra ℂ S]
    {X : AlgCat ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    [τX : TopologicalSpace X] [τT : TopologicalSpace T]
    (h : X = AlgCat.of ℂ T) (hτ : HEq τT τX)
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z0 a0 : X} {Q0 : C → X} {b0 : {k : ℕ // 0 < k} → X}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (hz : HEq z z0) (ha : HEq a a0) (hQ : HEq Q Q0) (hb : HEq b b0)
    (k : {k : ℕ // 0 < k})
    (opsT : @LaurentConeBulkOperators T _ _ τT C _ d z a Q b)
    (σT : T →ₐ[ℂ] T) {b'T : {l : ℕ // 0 < l} → T}
    (hσT : @IsBulkFreeSubstitution T _ _ τT C _ d z a Q b opsT σT b'T)
    (hbT : ∀ l, b'T l = 0 ∨ b'T l = b l)
    (hcommT : ∀ x, opsT.bulkDerivative k (σT x) = σT (opsT.bulkDerivative k x))
    (coeffX : X →ₗ[ℂ] S) (restrX : X →ₗ[ℂ] S)
    (hcore : ∀ (opsX : @LaurentConeBulkOperators X _ _ τX C _ d z0 a0 Q0 b0)
        (σX : X →ₐ[ℂ] X) {b'X : {l : ℕ // 0 < l} → X}
        (hσX : @IsBulkFreeSubstitution X _ _ τX C _ d z0 a0 Q0 b0 opsX σX b'X)
        (hbX : ∀ l, b'X l = 0 ∨ b'X l = b0 l)
        (hcommX : ∀ x, opsX.bulkDerivative k (σX x) = σX (opsX.bulkDerivative k x))
        (y0 : X), coeffX (σX y0) = restrX (opsX.bulkDerivative k y0))
    (y : T) :
    coeffX ((eqToIso h.symm).toAlgEquiv (σT y)) =
      restrX ((eqToIso h.symm).toAlgEquiv (opsT.bulkDerivative k y)) := by
  subst h
  cases eq_of_heq hτ
  cases eq_of_heq hz
  cases eq_of_heq ha
  cases eq_of_heq hQ
  cases eq_of_heq hb
  exact hcore opsT σT hσT hbT hcommT y

end HodgeAtoms
