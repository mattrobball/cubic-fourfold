module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

local notation "EtaleRing" X:arg =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

def twoFibreProductObjectwiseCartesian
    {X Y Z : SchPseudofunctor.{0}}
    (p : X ⟶ Y) (q : Z ⟶ Y) : Prop :=
  ∀ T : Scheme.{0},
    ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (p.app ⟨op T⟩).toFunctor (q.app ⟨op T⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct p q).obj ⟨op T⟩)).obj
      ({ fst := (TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op T⟩ |>.toFunctor
         snd := (TauCeti.Stack.twoFiberProduct.snd p q).app ⟨op T⟩ |>.toFunctor
         iso := Cat.Hom.toNatIso
           { hom := (twoFibreProductComm p q).hom.as.app ⟨op T⟩
             inv := (twoFibreProductComm p q).inv.as.app ⟨op T⟩
             hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩)
               (twoFibreProductComm p q).hom_inv_id
             inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩)
               (twoFibreProductComm p q).inv_hom_id } } :
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
          (p.app ⟨op T⟩).toFunctor (q.app ⟨op T⟩).toFunctor
          ((TauCeti.Stack.twoFiberProduct p q).obj ⟨op T⟩))).IsEquivalence

def RelativeCotangentBaseChangeConclusion
    {M B C U : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (f : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (f' : U.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (h' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (h : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h) : Prop :=
  ∃ (hU : IsDeligneMumford U)
    (hπ : IsRepresentableWith (fun _ _ _ => True) h'),
    ∀ (A : RelativeDmCotangentPresentation f)
      (A' : @RelativeDmCotangentPresentation U C f')
      (locM : HasDerivedCategory.{0 + 1}
        (SheafOfModules.{0 + 1} (EtaleRing M)))
      (locU : HasDerivedCategory.{0 + 1} (SheafOfModules.{0 + 1} (EtaleRing U))),
      IsIso (@RelativeDmCotangentDescent M B U C hM hU hB hC f f' h' h comm
        A A' locM locU).val

set_option backward.isDefEq.respectTransparency false in
/-- Flat representable cotangent base change for a transported source map with
explicit hypotheses and transported square. Assume `hM : IsDeligneMumford M`,
`hB : IsAlgebraicStack B`, `hC : IsAlgebraicStack C`, `hM_eq : Mabs = M.toSchPseudofunctor`
with `p : Mabs ⟶ B.toSchPseudofunctor` and `pM` its transport to `M ⟶ B`, `q : C ⟶ B`
representable (`hrep`) and flat (`hflat`), `hUeq : U.toSchPseudofunctor =
twoFiberProduct pM q`, and objectwise 2-cartesianness `hcart` of `p, q`. Then with
`π : U ⟶ M` the transported first projection (the morphism receiving the
representability conclusion), `p' : U ⟶ C` the transported second projection, and
`comm : π ≫ pM ≅ p' ≫ q` the transported commutation cell, the conclusion is
`RelativeCotangentBaseChangeConclusion hM hB hC pM p' π q comm`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stackCotangentFlatBaseChange_sliceSource"]
theorem stackCotangentFlatBaseChange_sliceSource
    {M B C U : StackInGroupoids.{0}} {Mabs : SchPseudofunctor.{0}}
    (hM_eq : Mabs = M.toSchPseudofunctor)
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : Mabs ⟶ B.toSchPseudofunctor}
    {q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (hrep : IsRepresentableWith (fun _ _ _ => True) q)
    (hflat : IsFlatMorphismDMStacks q ∨
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q)
    (hUeq : U.toSchPseudofunctor =
      TauCeti.Stack.twoFiberProduct (Eq.rec (motive := fun X _ => X ⟶ B.toSchPseudofunctor) p hM_eq) q)
    (hcart : twoFibreProductObjectwiseCartesian p q) :
    let pM : StackInGroupoids.Hom M B :=
      Eq.rec (motive := fun X _ => X ⟶ B.toSchPseudofunctor) p hM_eq
    let π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor :=
      Eq.rec (motive := fun X _ => X ⟶ M.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst pM q) hUeq.symm
    let p' : U.toSchPseudofunctor ⟶ C.toSchPseudofunctor :=
      Eq.rec (motive := fun X _ => X ⟶ C.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.snd pM q) hUeq.symm
    let comm : π ≫ pM ≅ p' ≫ q :=
      Eq.rec
        (motive := fun X hX =>
          (Eq.rec (motive := fun V _ => V ⟶ M.toSchPseudofunctor)
            (TauCeti.Stack.twoFiberProduct.fst pM q) hX) ≫ pM ≅
          (Eq.rec (motive := fun V _ => V ⟶ C.toSchPseudofunctor)
            (TauCeti.Stack.twoFiberProduct.snd pM q) hX) ≫ q)
        (twoFibreProductComm pM q) hUeq.symm
    RelativeCotangentBaseChangeConclusion hM hB hC pM p' π q comm := by
  cases U with
  | mk V hVgroupoid hVstack =>
    cases hUeq.symm
    cases hM_eq
    rcases @stackCotangentFlatBaseChange M B
        ⟨TauCeti.Stack.twoFiberProduct p q, hVgroupoid, hVstack⟩ C
        hM hB hC p (TauCeti.Stack.twoFiberProduct.snd p q) q hrep
        (TauCeti.Stack.twoFiberProduct.fst p q) (twoFibreProductComm p q) hflat hcart with
      ⟨hU, _, hπ, _, hIso⟩
    exact ⟨hU, hπ, hIso⟩

end HodgeAtoms.Stack
