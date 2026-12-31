module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import all HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- When both actions are projections, their canonical descent isomorphisms agree under any map respecting the two projections. -/
theorem restrictedActionGroupoidIso_of_projection
    {F X TF TX U V : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (coord : StackInGroupoids.Hom U V)
    (g : StackInGroupoids.Hom TX V) (g' : StackInGroupoids.Hom TF U)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (K : DerivedCategory (DifferentialStackModules X))
    (e : p = a) (e' : p' = a')
    (m : StackInGroupoids.Hom TF TX) (hm : m.vcomp g = g'.vcomp coord)
    (hp : m.vcomp p = p'.vcomp i) :
    IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K
      ((dmEtaleDerivedTwoMorphism hX hTX (eqToIso e)).app K)
      ((dmEtaleDerivedTwoMorphism hF hTF (eqToIso e')).app
        ((dmStackDerivedPullback i hX hF).obj K)) := by
  subst a a'
  refine ⟨m, hm, eqToIso hp.symm, eqToIso hp.symm, ?_⟩
  have hr : (dmEtaleDerivedTwoMorphism hX hTX (eqToIso (rfl : p = p))).app K =
      Iso.refl _ := Iso.ext (dmEtaleDerivedTwoMorphism_refl_app hX hTX p K)
  rw [fixedObstructionDescentIso_def, hr, Functor.mapIso_refl]
  have aux : ∀ {x y : DerivedCategory (DifferentialStackModules TF)} (b : x ≅ y), b ≪≫ Iso.refl y ≪≫ b.symm = Iso.refl x := by
    intro x y b
    rw [Iso.refl_trans, Iso.self_symm_id]
  refine Eq.trans ?_ (aux ((dmDerivedPullbackSquareOfTwoCell i p' p m (eqToIso hp.symm) hX hF hTX hTF).app K)).symm
  exact Iso.ext (dmEtaleDerivedTwoMorphism_refl_app hF hTF p' _)

end HodgeAtoms
