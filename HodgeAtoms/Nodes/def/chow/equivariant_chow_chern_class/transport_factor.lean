module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a bicategory, a comparison `g ≫ w ≅ h` gives `(m ≫ g) ≫ w ≅ m ≫ h`. -/
theorem nonempty_whisker_assoc_iso {B : Type*} [Bicategory B] {a b c d : B}
    (m : a ⟶ b) (g : b ⟶ c) (w : c ⟶ d) (h : b ⟶ d) (β : Nonempty (g ≫ w ≅ h)) :
    Nonempty ((m ≫ g) ≫ w ≅ m ≫ h) := by
  obtain ⟨β⟩ := β
  exact ⟨Bicategory.associator m g w ≪≫ Bicategory.whiskerLeftIso m β⟩

/-- If `u` is isomorphic to `u'` followed by `w`, then the pullback of a finite locally free module
along `t` followed by `u` is the pullback, along `t` followed by `u'`, of its pullback along `w`. -/
theorem pullback_factor_carrier_iso {M A B D : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom M A) (u : StackInGroupoids.Hom A D)
    (u' : StackInGroupoids.Hom A B) (w : StackInGroupoids.Hom B D)
    (β : Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor) _
      ((u' : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≫
        (w : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)) u))
    (E : StackFiniteLocallyFreeModule D) :
    Nonempty ((stackFiniteLocallyFree_pullback (t.vcomp u) E).carrier ≅
      (stackFiniteLocallyFree_pullback (t.vcomp u')
        (stackFiniteLocallyFree_pullback w E)).carrier) := by
  obtain ⟨σ⟩ := nonempty_whisker_assoc_iso (B := SchPseudofunctor.{u})
    (a := M.toSchPseudofunctor) (b := A.toSchPseudofunctor) (c := B.toSchPseudofunctor)
    (d := D.toSchPseudofunctor) t u' w u β
  obtain ⟨i⟩ := pullback_carrier_iso_of_modification (f := (t.vcomp u').vcomp w)
    (g := t.vcomp u) σ E
  exact ⟨i ≪≫ (stackFiniteLocallyFree_pullbackCompIso (t.vcomp u') w E).symm⟩

end HodgeAtoms.Stack
