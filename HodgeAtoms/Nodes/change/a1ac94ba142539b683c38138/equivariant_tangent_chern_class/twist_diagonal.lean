module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open Stack
universe u

/-- Two actions in a cartesian monoidal category give the diagonal action. -/
theorem exists_diagonal_action {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (G U Y : C) [MonObj G] [ModObj G U] [ModObj G Y] :
    ∃ A : ModObj G (U ⊗ Y), A.smul = lift (G ◁ fst U Y ≫ γ[G, U]) (G ◁ snd U Y ≫ γ[G, Y]) := by
  let t := lift (G ◁ fst U Y ≫ γ[G, U]) (G ◁ snd U Y ≫ γ[G, Y])
  have h {Z : C} [ModObj G Z] (p : U ⊗ Y ⟶ Z) (hp : t ≫ p = G ◁ p ≫ γ[G, Z]) :
      (η[G] ▷ (U ⊗ Y) ≫ t) ≫ p = (λ_ (U ⊗ Y)).hom ≫ p ∧
      (μ[G] ▷ (U ⊗ Y) ≫ t) ≫ p =
        ((α_ G G (U ⊗ Y)).hom ≫ G ◁ t ≫ t) ≫ p := by
    constructor
    · rw [Category.assoc, hp, ← whisker_exchange_assoc, ModObj.one_smul_self,
        leftUnitor_naturality]
    · rw [Category.assoc, hp, ← whisker_exchange_assoc, ModObj.mul_smul_self,
        associator_naturality_right_assoc, Category.assoc, Category.assoc, hp,
        ← whiskerLeft_comp_assoc G t p, hp, whiskerLeft_comp, Category.assoc]
  have h₁ := h (fst U Y) (lift_fst _ _)
  have h₂ := h (snd U Y) (lift_snd _ _)
  exact ⟨⟨t, CartesianMonoidalCategory.hom_ext _ _ h₁.1 h₂.1,
    CartesianMonoidalCategory.hom_ext _ _ h₁.2 h₂.2⟩, rfl⟩

/-- The pair of composable arrows of an action is parametrized by two
successive group elements and the initial point. -/
theorem action_composable_pairs {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (G X : C) (a : G ⊗ X ⟶ X) :
    IsPullback ((α_ G G X).hom ≫ G ◁ a) ((α_ G G X).hom ≫ snd G (G ⊗ X)) (snd G X) a := by
  have h : IsPullback (G ◁ a) (snd G (G ⊗ X)) (snd G X) a := by
    refine IsPullback.mk' (whiskerLeft_snd _ _) ?_ ?_
    · intro Z u v h₁ h₂
      apply CartesianMonoidalCategory.hom_ext _ _ _ h₂
      simpa using congrArg (· ≫ fst G X) h₁
    · intro Z u v w
      refine ⟨lift (u ≫ fst G X) v, ?_, lift_snd _ _⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [w]
  exact h.of_iso' (α_ G G X) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- The diagonal action and projection present the kernel pair of the
associated bundle's orbit map. -/
theorem associatedBundle_kernelPair {S : Scheme.{u}} {G U B Y : Over S}
    [GrpObj G] [ModObj G U] [ModObj G Y] {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {V : Over B.left} {q : U ⊗ Y ⟶ (Over.map B.hom).obj V}
    (h : IsAlgebraicAssociatedBundle γ[G, U] γ[G, Y] π V q) :
    IsPullback (lift (G ◁ fst U Y ≫ γ[G, U]) (G ◁ snd U Y ≫ γ[G, Y]))
      (snd G (U ⊗ Y)) q q := by
  obtain ⟨hp, hi⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h
  let t := lift (G ◁ fst U Y ≫ γ[G, U]) (G ◁ snd U Y ≫ γ[G, Y])
  have horbit {Z : Over S} (u v : Z ⟶ U ⊗ Y) (w : u ≫ q = v ≫ q) :
      ∃! g : Z ⟶ G, g • (v ≫ fst U Y) = u ≫ fst U Y := by
    apply IsFppfGTorsor.existsUnique_smul_eq π
    rw [Category.assoc, Category.assoc, ← hp.w, ← Category.assoc, ← w, Category.assoc]
  have ht {Z : Over S} (r : Z ⟶ G ⊗ (U ⊗ Y)) :
      (r ≫ t) ≫ fst U Y = (r ≫ fst _ _) • ((r ≫ snd _ _) ≫ fst U Y) := by
    rw [Category.assoc, show t ≫ fst U Y = _ from lift_fst _ _, Hom.smul_def, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  refine IsPullback.mk' hi ?_ ?_
  · intro Z r r' h₁ h₂
    change r ≫ t = r' ≫ t at h₁
    have e := horbit (r ≫ t) (r ≫ snd _ _) (by rw [Category.assoc, hi, Category.assoc])
    exact CartesianMonoidalCategory.hom_ext _ _ (e.unique (ht r).symm
      (by rw [h₂, h₁]; exact (ht r').symm)) h₂
  · intro Z u v w
    obtain ⟨g, hg, -⟩ := horbit u v w
    refine ⟨lift g v, hp.hom_ext ?_ ?_, lift_snd _ _⟩
    · rw [Category.assoc, hi, lift_snd_assoc, w]
    · rw [ht, lift_snd, lift_fst, hg]

end HodgeAtoms
