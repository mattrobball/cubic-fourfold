module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso

/-!
# The composition isomorphism of derived direct images and the counits
-/

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] pushforwardCompositionPullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

namespace AlgebraicGeometry.Scheme.Modules

/-- The comparison of the right adjoint of a composite with the composite of the right adjoints is
compatible with the counits. -/
private theorem rightAdjointUniq_comp_inv_counit {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {L₁ : B ⥤ A} {R₁ : A ⥤ B} {L₂ : A ⥤ C} {R₂ : C ⥤ A} {L : B ⥤ C} {R : C ⥤ B}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj : L ⊣ R) (η : L₁ ⋙ L₂ ≅ L) (e : L = L) (N : C) :
    L.map ((adj.rightAdjointUniq
        ((adj₁.comp adj₂).ofNatIsoLeft (η ≪≫ eqToIso e))).inv.app N) ≫ adj.counit.app N =
      η.inv.app (R₁.obj (R₂.obj N)) ≫ L₂.map (adj₁.counit.app (R₂.obj N)) ≫ adj₂.counit.app N := by
  rw [Adjunction.rightAdjointUniq_inv_app, Adjunction.rightAdjointUniq_hom_app_counit]
  simp

/-- The inverse of the composition isomorphism `R(i ≫ p)_* ≅ Rp_* Ri_*`, followed by the counit
of the derived adjunction of `i ≫ p`, is the inverse of the composition isomorphism of the derived
pullbacks followed by the two counits. -/
@[blueprint "derived_pushforward_composition_counit"]
theorem derivedPushforwardCompIso_inv_counit {C P S : Scheme.{u}} (i : C ⟶ P) (p : P ⟶ S)
    (N : DerivedCategory C.Modules) :
    L[i ≫ p].map ((derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) ≫
        (derivedAdjunction (i ≫ p)).counit.app N =
      (derivedPullbackComp i p).inv.app (R[p].obj (R[i].obj N)) ≫
        L[i].map ((derivedAdjunction p).counit.app (R[i].obj N)) ≫
          (derivedAdjunction i).counit.app N :=
  rightAdjointUniq_comp_inv_counit (derivedAdjunction p) (derivedAdjunction i)
    (derivedAdjunction (i ≫ p)) (derivedPullbackComp i p) rfl N

end AlgebraicGeometry.Scheme.Modules
