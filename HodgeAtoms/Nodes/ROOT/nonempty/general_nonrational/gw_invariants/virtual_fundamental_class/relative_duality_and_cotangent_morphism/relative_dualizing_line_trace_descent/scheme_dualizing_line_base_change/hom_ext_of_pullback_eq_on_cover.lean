module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Zariski

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

/-- Two morphisms of sheaves of modules on a scheme agree if, at every point,
their pullbacks agree along some open immersion whose image contains that point.

This is the pointwise form of `Stacks.Descent.hom_ext_of_pullback_map_eq`: the
witnesses are gathered into one open-immersion cover, and that lemma is applied. -/
@[blueprint "hom_ext_of_pullback_eq_on_cover"]
theorem hom_ext_of_pullback_eq_on_cover
    {X : Scheme.{u}} {M N : X.Modules} (φ φ' : M ⟶ N)
    (hcov : ∀ x : X, ∃ (U : Scheme.{u}) (v : U ⟶ X) (_ : IsOpenImmersion v),
      x ∈ v.opensRange ∧ (Scheme.Modules.pullback v).map φ = (Scheme.Modules.pullback v).map φ') :
    φ = φ' := by
  classical
  choose U v hv hx hpull using hcov
  have hO : (iSup fun y => (v y).opensRange) = ⊤ := by
    ext y
    rw [TopologicalSpace.Opens.coe_iSup]
    simp only [Set.mem_iUnion]
    exact ⟨fun _ => trivial, fun _ => ⟨y, hx y⟩⟩
  exact @Stacks.Descent.hom_ext_of_pullback_map_eq X M N _ U v hv hO φ φ' hpull

end HodgeAtoms
