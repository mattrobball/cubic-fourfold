module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- If a functor from the total category of a stack over `U` into the total category of a
presheaf pseudofunctor over `U` sends each object to the base point determined by its
structure map and lifts base morphisms, then forgetting the total category of the target
agrees up to natural isomorphism with mapping the structure morphism and projecting to
`U`. -/
theorem nonempty_iso_forget_of_base_eq {U : Scheme.{0}} (Q : StackOver U)
    (H : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (e : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck)
    (hobj : ∀ x, (e.obj x).base =
      Over.mk (((Q.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as))
    (hmap : ∀ {x y : Q.X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
      Functor.IsHomLift (Over.forget U) m.base (e.map m).base) :
    Nonempty (e ⋙ Pseudofunctor.CoGrothendieck.forget H ≅
      Pseudofunctor.CoGrothendieck.map Q.toBase ⋙
        { obj := fun x => Over.mk (pt (yoneda.obj U) x.fiber)
          map := fun f => Over.homMk f.base (hom_eq (yoneda.obj U) f.fiber).symm
          map_id := fun _ => Over.OverMorphism.ext rfl
          map_comp := fun _ _ => Over.OverMorphism.ext rfl }) := by
  let proj : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over U :=
    { obj := fun x => Over.mk (pt (yoneda.obj U) x.fiber)
      map := fun f => Over.homMk f.base (hom_eq (yoneda.obj U) f.fiber).symm
      map_id := fun _ => Over.OverMorphism.ext rfl
      map_comp := fun _ _ => Over.OverMorphism.ext rfl }
  change Nonempty (e ⋙ Pseudofunctor.CoGrothendieck.forget H ≅
    Pseudofunctor.CoGrothendieck.map Q.toBase ⋙ proj)
  refine ⟨NatIso.ofComponents (fun x => eqToIso (hobj x)) ?_⟩
  intro x y m
  apply Over.OverMorphism.ext
  have hx : (e.obj x).base.left = x.base := by
    rw [hobj x]
    exact Over.mk_left _
  have hy : (e.obj y).base.left = y.base := by
    rw [hobj y]
    exact Over.mk_left _
  have hxleft : (eqToIso (hobj x)).hom.left = eqToHom hx := by
    rw [eqToIso.hom, Over.eqToHom_left]
  have hyleft : (eqToIso (hobj y)).hom.left = eqToHom hy := by
    rw [eqToIso.hom, Over.eqToHom_left]
  change ((e.map m).base).left ≫ (eqToIso (hobj y)).hom.left =
    (eqToIso (hobj x)).hom.left ≫ m.base
  rw [hxleft, hyleft, ← Over.forget_map]
  letI := hmap m
  have hm := CategoryTheory.IsHomLift.fac (Over.forget U) m.base (e.map m).base
  have hdom :
      (CategoryTheory.IsHomLift.domain_eq (Over.forget U) m.base (e.map m).base) = hx :=
    Subsingleton.elim _ _
  have hcod :
      (CategoryTheory.IsHomLift.codomain_eq (Over.forget U) m.base (e.map m).base) = hy :=
    Subsingleton.elim _ _
  rw [hdom, hcod] at hm
  rw [hm]
  simp

end HodgeAtoms.Stack
