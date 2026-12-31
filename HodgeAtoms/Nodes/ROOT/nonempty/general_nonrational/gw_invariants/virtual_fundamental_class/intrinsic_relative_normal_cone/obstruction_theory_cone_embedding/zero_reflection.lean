module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data.api

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v a b w

/-- A fibrewise additive equivalence detects the zero section, including its
restriction isomorphisms. -/
theorem matchesPicardZero_of_equivalence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {O : Sheaf J CommRingCat.{w}}
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{b, a}}
    (L : StructureSheafLinearPicardStack J O P)
    (M : StructureSheafLinearPicardStack J O Q)
    (A : PicardZeroData P)
    (F : PicardStackMorphism P Q
      (fun z => L.monoidal z.as.unop) (fun z => M.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => M.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => M.restrictionMonoidal f))
    (he : ∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence)
    (hi : ∃ i : ∀ X, (M.monoidal X.as.unop).tensorUnit ≅
        (F.toStrongTrans.app X).toFunctor.obj (A.obj X),
      ∀ {X Y} (f : X ⟶ Y),
        ((i Y).hom ≫ (F.toStrongTrans.app Y).toFunctor.map (A.res f).hom) ≫
          (F.toStrongTrans.naturality f).hom.toNatTrans.app (A.obj X) =
        (@Functor.Monoidal.εIso _ _ (M.monoidal X.as.unop) _ _ (M.monoidal Y.as.unop)
          (Q.map f).toFunctor (M.restrictionMonoidal f)).hom ≫
            (Q.map f).toFunctor.map (i X).hom) :
    MatchesPicardZero L A := by
  classical
  obtain ⟨i, hi⟩ := hi
  let G := fun X => (F.toStrongTrans.app X).toFunctor
  let : ∀ X, (G X).IsEquivalence := fun X => he X.as.unop
  let e (X : LocallyDiscrete Cᵒᵖ) :
      (M.monoidal X.as.unop).tensorUnit ≅ (G X).obj (L.monoidal X.as.unop).tensorUnit := by
    letI := L.monoidal X.as.unop
    letI := M.monoidal X.as.unop
    letI := L.symmetric X.as.unop
    letI := M.symmetric X.as.unop
    letI := F.braided X
    exact Functor.Monoidal.εIso (F.toStrongTrans.app X).toFunctor
  let j := fun X => (G X).preimageIso ((e X).symm ≪≫ i X)
  have hj (X) : (e X).hom ≫ (G X).map (j X).hom = (i X).hom := by
    simp [j]
  refine (matchesPicardZero_iff L A).mpr ⟨j, ?_⟩
  intro X Y f
  let r := @Functor.Monoidal.εIso _ _ (L.monoidal X.as.unop) _ _ (L.monoidal Y.as.unop)
    (P.map f).toFunctor (L.restrictionMonoidal f)
  let t := @Functor.Monoidal.εIso _ _ (M.monoidal X.as.unop) _ _ (M.monoidal Y.as.unop)
    (Q.map f).toFunctor (M.restrictionMonoidal f)
  let θ := (F.toStrongTrans.naturality f).hom.toNatTrans
  have hunit : ((e Y).hom ≫ (G Y).map r.hom) ≫ θ.app (L.monoidal X.as.unop).tensorUnit =
      t.hom ≫ (Q.map f).toFunctor.map (e X).hom := (F.naturalityMonoidal f).unit
  have hn : (G Y).map ((P.map f).toFunctor.map (j X).hom) ≫ θ.app (A.obj X) =
      θ.app (L.monoidal X.as.unop).tensorUnit ≫
        (Q.map f).toFunctor.map ((G X).map (j X).hom) := θ.naturality _
  apply (G Y).map_injective
  apply (cancel_epi (e Y).hom).mp
  apply (cancel_mono (θ.app (A.obj X))).mp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc (e Y).hom, ← Category.assoc (e Y).hom,
    hj, Category.assoc, hn, ← Category.assoc, hunit, Category.assoc,
    ← Functor.map_comp, hj]
  exact (hi f).symm

end HodgeAtoms.Stack
