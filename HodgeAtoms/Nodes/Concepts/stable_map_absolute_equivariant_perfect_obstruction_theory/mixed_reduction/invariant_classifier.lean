module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Transport a classifier through a strictly invariant representative.
The component formula keeps the chosen comparison, and on a neutral
transition it reduces to the identity after identifying the endpoints. -/
theorem invariantClassifierTransport {R M B : SchPseudofunctor.{0}}
    (u v w : R ⟶ M) (p r : M ⟶ B) (ψ : p ≅ r) (l : v ≅ w)
    (hi : w ≫ r = u ≫ r) :
    ∃ t : v ≫ p ≅ u ≫ p, ∀ V (x : R.obj V),
      let a := (u.app V).toFunctor.obj x
      let b := (v.app V).toFunctor.obj x
      let c := (w.app V).toFunctor.obj x
      let F := (p.app V).toFunctor
      let G := (r.app V).toFunctor
      (∀ e : G.obj c = G.obj a,
        cellAt t.hom V x = F.map (cellAt l.hom V x) ≫ cellAt ψ.hom V c ≫
          eqToHom e ≫ cellAt ψ.inv V a) ∧
      (∀ (h : b = a) (j : b = c), cellAt l.hom V x = eqToHom j →
        cellAt t.hom V x = eqToHom (congrArg F.obj h)) := by
  let t := Bicategory.whiskerRightIso l p ≪≫ Bicategory.whiskerLeftIso w ψ ≪≫
    eqToIso hi ≪≫ Bicategory.whiskerLeftIso u ψ.symm
  refine ⟨t, fun V x => ?_⟩
  intro a b c F G
  have e : G.obj c = G.obj a := congrArg (fun f => (f.app V).toFunctor.obj x) hi
  have ht : cellAt t.hom V x = F.map (cellAt l.hom V x) ≫ cellAt ψ.hom V c ≫
      eqToHom e ≫ cellAt ψ.inv V a := by
    exact congrArg (fun f => F.map (cellAt l.hom V x) ≫ cellAt ψ.hom V c ≫
      f ≫ cellAt ψ.inv V a) (eqToHom_strongTrans_app hi V x)
  refine ⟨fun _ => ht, fun h j hl => ?_⟩
  have aux (a b c : M.obj V) (h : b = a) (j : b = c) (e : G.obj c = G.obj a) :
      F.map (eqToHom j) ≫ cellAt ψ.hom V c ≫ eqToHom e ≫ cellAt ψ.inv V a =
        eqToHom (congrArg F.obj h) := by
    subst a c
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg (fun m => cellAt m V b) ψ.hom_inv_id
  exact ht.trans ((congrArg (fun f => F.map f ≫ cellAt ψ.hom V c ≫ eqToHom e ≫
    cellAt ψ.inv V a) hl).trans (aux a b c h j e))

end HodgeAtoms.Stack
