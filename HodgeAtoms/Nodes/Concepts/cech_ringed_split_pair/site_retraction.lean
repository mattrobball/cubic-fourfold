module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

/-!
# Iterated base change along a retraction of semisimplicial algebraic spaces
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

open SimplicialSpaceEtaleSite (pullbackFunctor topology pullbackObj)

/-- For `d : U ⟶ W` and `p : W ⟶ U` with `d ≫ p = 𝟙`, base change of étale objects along `p` and then
along `d` is isomorphic to the identity, by the two projections to the original object. -/
@[blueprint "pullback_functor_retraction_iso"]
theorem exists_pullbackFunctor_retraction_iso {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) (d : U ⟶ W)
    (hd : d ≫ p = 𝟙 U) :
    ∃ c : pullbackFunctor p ⋙ pullbackFunctor d ≅ 𝟭 _,
      ∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
        (c.hom.app E).hom.left.hom =
          pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p).obj E).obj.hom.hom ≫
            pullback.snd (p.app E.obj.right).hom E.obj.hom.hom := by
  have hba : ∀ n, (d.app n).hom ≫ (p.app n).hom = 𝟙 ((U.obj n).obj) := by
    intro n
    have h := congrArg (fun f => (f.app n).hom) hd
    simpa using h
  let appIso : ∀ E : SimplicialSpaceEtaleSite U,
      pullbackObj d (pullbackObj p E) ≅ E := by
    intro E
    set n := E.obj.right
    set e := E.obj.hom.hom
    set a := (p.app n).hom
    set b := (d.app n).hom
    have h1 : e ≫ b ≫ a = 𝟙 _ ≫ e := by
      rw [hba n, Category.comp_id, Category.id_comp]
    have h2 : e ≫ b = pullback.lift (e ≫ b) (𝟙 _) h1 ≫ pullback.fst a e := by
      rw [pullback.lift_fst]
    apply ObjectProperty.isoMk
    refine Comma.isoMk (ObjectProperty.isoMk _ {
      hom := pullback.snd b (pullback.fst a e) ≫ pullback.snd a e
      inv := pullback.lift e (pullback.lift (e ≫ b) (𝟙 _) h1) (by exact h2)
      hom_inv_id := by
        show (pullback.snd b (pullback.fst a e) ≫ pullback.snd a e) ≫
            pullback.lift e (pullback.lift (e ≫ b) (𝟙 _) h1) h2 =
          𝟙 (pullback b (pullback.fst a e))
        apply pullback.hom_ext
        · simp only [Category.assoc]
          rw [pullback.lift_fst]
          calc (pullback.snd b (pullback.fst a e) ≫ pullback.snd a e) ≫ e
              = pullback.snd b (pullback.fst a e) ≫ (pullback.fst a e ≫ a) := by
                rw [Category.assoc, ← pullback.condition]
            _ = pullback.fst b (pullback.fst a e) := by
                rw [← Category.assoc, ← pullback.condition, Category.assoc, hba n,
                  Category.comp_id]
            _ = 𝟙 _ ≫ pullback.fst b (pullback.fst a e) := (Category.id_comp _).symm
        · simp only [Category.assoc]
          rw [pullback.lift_snd]
          apply pullback.hom_ext
          · simp only [Category.assoc]
            rw [pullback.lift_fst, ← Category.assoc (pullback.snd a e) e b,
              ← pullback.condition,
              ← Category.assoc (pullback.snd b (pullback.fst a e)) (pullback.fst a e ≫ a) b,
              ← Category.assoc (pullback.snd b (pullback.fst a e)) (pullback.fst a e) a,
              ← pullback.condition,
              Category.assoc (pullback.fst b (pullback.fst a e)) b a, hba n,
              Category.comp_id, Category.id_comp]
          · simp
      inv_hom_id := by
        show (pullback.lift e (pullback.lift (e ≫ b) (𝟙 _) h1) h2) ≫
            (pullback.snd b (pullback.fst a e) ≫ pullback.snd a e) = 𝟙 _
        rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
    }) (Iso.refl _) ?_
    apply ObjectProperty.hom_ext
    show (pullback.snd b (pullback.fst a e) ≫ pullback.snd a e) ≫ e =
      pullback.fst b (pullback.fst a e) ≫ (U.map (Iso.refl n).hom).hom
    calc (pullback.snd b (pullback.fst a e) ≫ pullback.snd a e) ≫ e
        = pullback.fst b (pullback.fst a e) := by
          exact (Category.assoc _ _ _).trans
            ((congrArg (pullback.snd b (pullback.fst a e) ≫ ·)
              (pullback.condition (f := a) (g := e)).symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ a) (pullback.condition (f := b) (g := pullback.fst a e)).symm).trans
              ((Category.assoc _ _ _).trans ((congrArg _ (hba n)).trans (Category.comp_id _))))))
      _ = pullback.fst b (pullback.fst a e) ≫ (U.map (Iso.refl n).hom).hom := by
          simp
  have happIso : ∀ E, (appIso E).hom.hom.left.hom =
      pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p).obj E).obj.hom.hom ≫
        pullback.snd (p.app E.obj.right).hom E.obj.hom.hom := by
    intro E
    show pullback.snd (d.app E.obj.right).hom
        (pullback.fst (p.app E.obj.right).hom E.obj.hom.hom) ≫
        pullback.snd (p.app E.obj.right).hom E.obj.hom.hom = _
    rfl
  have happIsoRight : ∀ E, (appIso E).hom.hom.right = 𝟙 E.obj.right := fun E => rfl
  refine ⟨NatIso.ofComponents appIso ?_, ?_⟩
  · intro E F s
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      simp [pullbackFunctor, pullbackObj, SimplicialSpaceEtaleSite.pullbackSpace, happIso,
        Stacks.CategoryTheory.Limits.pullback.map_snd,
        Stacks.CategoryTheory.Limits.pullback.map_fst, Category.assoc]
      exact (congrArg (· ≫ pullback.snd (p.app F.obj.right).hom F.obj.hom.hom)
        (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg _
          (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _)))
    · simp only [happIsoRight, pullbackFunctor]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro E
    exact ⟨rfl, happIso E⟩

end HodgeAtoms.Stack
