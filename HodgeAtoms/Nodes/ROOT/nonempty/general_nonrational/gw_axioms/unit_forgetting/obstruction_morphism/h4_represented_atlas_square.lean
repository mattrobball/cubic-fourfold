module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_square_of_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory Opposite AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise identification of the induced map on represented charts
presents the map of stacks by the corresponding map of schemes. -/
theorem forgettingRepresentedAtlasSquare
    {X Y M : StackInGroupoids.{0}} {T A B : Scheme.{0}}
    (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (t : Y.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (b : (schemeStack T).toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (p : A ⟶ T) (q : B ⟶ T) (r : A ⟶ B) (hr : r ≫ q = p)
    (R : SpaceRep t b) (R' : SpaceRep (f ≫ t) b)
    (e : R.space ≅ yoneda.obj B) (e' : R'.space ≅ yoneda.obj A)
    (he : e.hom ≫ yoneda.map q = R.toBase)
    (he' : e'.hom ≫ yoneda.map p = R'.toBase)
    (h : ∀ (W : Scheme.{0}) (z : (TauCeti.Stack.twoFiberProduct (f ≫ t) b).obj ⟨op W⟩),
      e.hom.app (op W) (R.pointOf ⟨(f.app ⟨op W⟩).toFunctor.obj z.fst, z.snd, z.iso⟩) =
        e'.hom.app (op W) (R'.pointOf z) ≫ r) :
    ∃ (s : StackInGroupoids.Hom (schemeStack B) Y)
      (k : StackInGroupoids.Hom (schemeStack A) X),
      IsTwoCartesian (A := schemeStack B) (B := Y) (C := schemeStack T) (D := M)
        s (schemeStackMap q) t b ∧
      ∃ Q : TwoCartesianSquare f s,
        Q.apex = (schemeStack A).toSchPseudofunctor ∧ HEq Q.fst k ∧ HEq Q.snd (schemeStackMap r) := by
  obtain ⟨s, cB, hB, valB⟩ := forgettingAtlasPresentation (X := Y) (Y := M) t b R e.symm q
    (by rw [← he, Iso.symm_hom, Iso.inv_hom_id_assoc])
  obtain ⟨k, cA, hA, valA⟩ := forgettingAtlasPresentation (X := X) (Y := M) (f ≫ t) b R' e'.symm p
    (by rw [← he', Iso.symm_hom, Iso.inv_hom_id_assoc])
  refine ⟨s, k, ⟨⟨Y.isGroupoid, M.isGroupoid, (schemeStack T).isGroupoid,
    (schemeStack B).toSchPseudofunctor, s, schemeStackMap q, cB, hB⟩, rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  refine forgettingAtlasSquareOfPoints (A := schemeStack A) (B := schemeStack B) (X := X)
    (Y := Y) (S := M) k (schemeStackMap r) f s (schemeStackMap q) t b R (schemeStackMap p)
    (by rw [← hr]; exact schemeStackMap_comp_eq r q) cB cA (fun u => hB u.as) (fun u => hA u.as) ?_
  intro u x
  let W := u.as.unop
  let v : W ⟶ A := x.down.as
  let z : (TauCeti.Stack.twoFiberProduct (f ≫ t) b).obj ⟨op W⟩ :=
    ⟨(k.app u).toFunctor.obj x, ⟨⟨v ≫ p⟩⟩, (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA u)).app x⟩
  have ha : R'.pointOf z = e'.inv.app (op W) v := valA W v
  have hz := h W z
  erw [ha, show e'.hom.app (op W) (e'.inv.app (op W) v) = v from
    ConcreteCategory.congr_hom (e'.inv_hom_id_app (op W)) v] at hz
  have hv := valB W (v ≫ r)
  refine Eq.trans ?_ hv.symm
  let y := R.pointOf (b := op W) ⟨(f.app ⟨op W⟩).toFunctor.obj z.fst, z.snd, z.iso⟩
  have hcancel : e.inv.app (op W) (e.hom.app (op W) y) = y :=
    ConcreteCategory.congr_hom (e.hom_inv_id_app (op W)) y
  exact hcancel.symm.trans (congrArg (e.inv.app (op W)) hz)

end HodgeAtoms.Stack
