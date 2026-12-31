module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_transport
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

/-- If a morphism of stacks in groupoids to a scheme stack has separated unramified
relative diagonal, then for two maps from a scheme stack agreeing over the base, the
relative isomorphism space over the test scheme is separated. -/
@[blueprint "def.stack_layer.separated_isom_of_diagonal"]
theorem isSeparatedHom_isomToBase_of_hasSeparatedUnramifiedDiagonal {S : Scheme.{u}}
    {X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X (schemeStack S))
    (hp : HasSeparatedUnramifiedDiagonal p) {U : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack U) X)
    (h : Pseudofunctor.StrongTrans.vcomp a p = Pseudofunctor.StrongTrans.vcomp b p)
    (P : SpaceRep a b) : IsSeparatedHom P.isomToBase := by
  obtain ⟨t, α, β, -⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p p (schemeStack U).toSchPseudofunctor).1 a b (eqToIso h)
  obtain ⟨eA, eB, hcompat⟩ :
      ∃ (eA : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor)
        (eB : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor),
        eA.hom ▷ p =
          (α_ (relativeStackDiagonal.{u, u + 1} p)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
            (relativeStackDiagonal.{u, u + 1} p) ◁
              (twoFibreProductComm.{u, u + 1} p p).hom ≫
            (α_ (relativeStackDiagonal.{u, u + 1} p)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫
            eB.hom ▷ p := by
    obtain ⟨eA, eB, he⟩ := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} p p X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    simp only [Iso.refl_hom, Category.comp_id] at he
    exact ⟨eA, eB, he⟩
  obtain ⟨S', eS, heS⟩ := spaceRep_transport_isom α β P
  obtain ⟨R0, hR0⟩ := ((hasSeparatedUnramifiedDiagonal_iff p).mp hp).2.2 U t
  have hmain := relativeDiagonalTest_of_isomSubspace p (relativeStackDiagonal p) eA eB hcompat
    U t S' S'.isomSpace (𝟙 _) S'.isomToBase
    (relativeDiagonalTest_isomSpace_algebraic S') (Category.id_comp _)
    (fun W => Function.injective_id)
  obtain ⟨R, hRspace, hRbase⟩ := hmain (by
    intro W z
    change (let source := (S'.equiv W).obj ⟨⟨(equalizer.ι S'.toSource S'.toBase).app W z⟩⟩;
    let g : W.unop ⟶ U := S'.isomToBase.app W z;
    (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
      CategoricalPullback (((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) ≫ p).app ⟨W⟩).toFunctor
        (((t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) ≫ p).app ⟨W⟩).toFunctor) =
      ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩)
    dsimp only
    set c := (S'.equiv W).obj ⟨⟨(equalizer.ι S'.toSource S'.toBase).app W z⟩⟩ with hc
    have hzfst : c.fst = ⟨⟨S'.isomToBase.app W z⟩⟩ := by
      apply ULift.ext; apply Discrete.ext
      have heq := ConcreteCategory.congr_hom
        (NatTrans.congr_app (equalizer.condition S'.toSource S'.toBase) W) z
      exact heq
    have hzsnd : c.snd = ⟨⟨S'.isomToBase.app W z⟩⟩ := by
      apply ULift.ext; apply Discrete.ext
      rfl
    obtain ⟨cf, cs, ciso⟩ := c
    obtain rfl : cf = ⟨⟨S'.isomToBase.app W z⟩⟩ := hzfst
    obtain rfl : cs = ⟨⟨S'.isomToBase.app W z⟩⟩ := hzsnd
    congr 1
    apply Iso.ext
    exact @Subsingleton.elim _
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj S) (T := W.unop) _ _) _ _) (by
    intro W g τ x _ _
    exact ⟨x, rfl⟩)
  obtain ⟨e, he⟩ := space_representation_iso_over_base R R0
  have hS'sep : IsSeparatedHom S'.isomToBase := by
    have h1 : S'.isomToBase = (eqToHom hRspace.symm ≫ e.hom) ≫ R0.toBase := by
      calc S'.isomToBase = eqToHom hRspace.symm ≫ R.toBase := by
            rw [← hRbase]
            simp [Category.assoc]
        _ = eqToHom hRspace.symm ≫ (e.hom ≫ R0.toBase) :=
            congrArg (fun q => eqToHom hRspace.symm ≫ q) he.symm
        _ = (eqToHom hRspace.symm ≫ e.hom) ≫ R0.toBase := (Category.assoc _ _ _).symm
    rw [h1]
    exact isSeparatedHom_comp_of_mono (eqToHom hRspace.symm ≫ e.hom) R0.toBase hR0.1
  have h2 : P.isomToBase = eS.inv ≫ S'.isomToBase := by
    rw [← heS, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [h2]
  exact isSeparatedHom_comp_of_mono eS.inv S'.isomToBase hS'sep

end HodgeAtoms.Stack
