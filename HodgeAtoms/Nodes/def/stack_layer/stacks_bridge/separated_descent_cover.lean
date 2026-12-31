module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.space_property_list.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_proper_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Properness of `Isom_T(a, b) ⟶ h_T` is detected after an étale surjective base change
`e : T' ⟶ T` along which `a` and `b` become (up to isomorphism in the fibre over `T'`) the
pullbacks along some `φ : T' ⟶ T₀` of objects `a₀`, `b₀` over `T₀` whose isomorphism space is
proper over `T₀`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover"]
theorem isProperHom_isomToBase_of_etale_cover {G : SchPseudofunctor.{u}} {T T' T₀ : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b)
    (e : T' ⟶ T) (he : Etale e) (hes : Surjective e) (φ : T' ⟶ T₀)
    {a₀ b₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans G} (R₀ : SpaceRep a₀ b₀)
    (h₀ : IsProperHom R₀.isomToBase)
    (ha : Nonempty ((a.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
      (a₀.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T₀)) from ⟨⟨φ⟩⟩)))
    (hb : Nonempty ((b.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T)) from ⟨⟨e⟩⟩) ≅
      (b₀.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T₀)) from ⟨⟨φ⟩⟩))) :
    IsProperHom R.isomToBase := by
  obtain ⟨iso, hiso⟩ := pullback_isomToBase_iso_of_etale_cover R e φ R₀ ha hb
  have hdiag := (relativeDiagonalTest_isomSpace_algebraic R).representableDiagonal
  apply isProperHom_of_pullback_snd_etale_surjective hdiag e he hes
  rw [isProperHom_iff_of_iso iso hiso]
  exact space_base_change (by
    rw [isSpaceProperty_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) h₀ φ

end HodgeAtoms.Stack.StacksBridge
