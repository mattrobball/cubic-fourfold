module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_model

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- The two charts of the affine line and its zero section, as chosen by the orbit limit
construction, do not depend on the variety it is built from. -/
theorem orbitLimits_affineLine_maps_eq {V V' : Scheme} (v : V ⟶ 𝐒) (v' : V' ⟶ 𝐒)
    [IsIntegral V] [AlgebraicGeometry.IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    [IsIntegral V'] [AlgebraicGeometry.IsSeparated v'] [LocallyOfFiniteType v'] [QuasiCompact v']
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    (normal' : ∀ x : V', IsIntegrallyClosed (V'.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] [ModObj 𝐆 (Over.mk v')] :
    (OrbitLimits.construction v normal).val.1 = (OrbitLimits.construction v' normal').val.1 ∧
      (OrbitLimits.construction v normal).val.2.1 =
        (OrbitLimits.construction v' normal').val.2.1 := by
  have key : ∀ (j j' : Bool → (𝐆 ⟶ 𝐀)) (o o' : 𝟙_ (Over 𝐒) ⟶ 𝐀) (τ : Γ(𝐀.left, ⊤))
      (χ : Γ(𝐆.left, ⊤)),
      τ = (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X →
      o.left.appTop τ = 0 → o'.left.appTop τ = 0 →
      (j false).left.appTop τ = χ → (j' false).left.appTop τ = χ →
      (j true).left.appTop τ * χ = 1 → (j' true).left.appTop τ * χ = 1 →
      j = j' ∧ o = o' := by
    intro j j' o o' τ χ hτ ho ho' h0 h0' h1 h1'
    subst hτ
    refine ⟨funext fun e => affineLine_hom_ext _ _ ?_, affineLine_hom_ext _ _ (ho.trans ho'.symm)⟩
    cases e
    · exact h0.trans h0'.symm
    · exact (IsUnit.of_mul_eq_one_right _ h1).mul_right_cancel (h1.trans h1'.symm)
  obtain ⟨hz, hj0, hj1, -⟩ := affineLine_model v normal
  obtain ⟨hz', hj0', hj1', -⟩ := affineLine_model v' normal'
  exact key _ _ _ _ _ _ rfl hz hz' hj0 hj0' hj1 hj1'

end HodgeAtoms

end
