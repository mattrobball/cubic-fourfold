module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Naturality of the components of a counit, with the object identifications coming
from an equality of functors. -/
theorem counitComponentNatural {A B C : Type*} [Category A] [Category B] [Category C]
    {G : A ⥤ C} {P : A ⥤ B} {Q : B ⥤ C} {L : C ⥤ B} (h : G = P ⋙ Q)
    (ε : Q ⋙ L ⟶ 𝟭 B) {X X' : A} (g : X ⟶ X') :
    L.map (G.map g) ≫
        (L.map (eqToHom (Functor.congr_obj h X')) ≫ ε.app (P.obj X')) =
      (L.map (eqToHom (Functor.congr_obj h X)) ≫ ε.app (P.obj X)) ≫ P.map g := by
  rw [← Category.assoc, ← Functor.map_comp, ← eqToHom_comp_map_of_eq_comp h g
    (Functor.congr_obj h X) (Functor.congr_obj h X'), Functor.map_comp, Category.assoc]
  change L.map (eqToHom (Functor.congr_obj h X)) ≫
      (Q ⋙ L).map (P.map g) ≫ ε.app (P.obj X') =
    (L.map (eqToHom (Functor.congr_obj h X)) ≫ ε.app (P.obj X)) ≫ P.map g
  rw [NatTrans.naturality, Category.assoc, Functor.id_map]

end HodgeAtoms
