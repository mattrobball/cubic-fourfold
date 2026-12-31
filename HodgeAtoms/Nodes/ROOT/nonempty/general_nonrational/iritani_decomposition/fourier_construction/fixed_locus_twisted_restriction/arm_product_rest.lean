module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_step
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_family_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_product_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

set_option autoImplicit false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

open DerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- In a product theory of a seed and arms, split the complex of the seed and of every arm
into a first part and a rest. Then the complex of the product theory is the sum of all
pulled back first parts plus the sum of all pulled back rests, and on each of these two sums
the map of the product theory is the family of the pulled back restrictions followed by the
cotangent comparison maps of the summands. -/
theorem BigJProductTheory.exists_rest_decomposition {C : StackOver S₀} {n : ℕ}
    {B : Fin n → StackOver S₀}
    {hC : IsSeparatedDMFiniteType C} {hB : ∀ j, IsSeparatedDMFiniteType (B j)}
    {A₀ : StackOver S₀} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1}
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin n → ℕ}
    {M : StackOver S₀} {hM : IsSeparatedDMFiniteType M}
    {π₀ : StackOver.Hom M C} {π : ∀ j, StackOver.Hom M (B j)}
    {U : Σ d : ℤ, rationalChowGroup M.X d}
    (th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π U)
    {V₀ M₀ : D[C.toOver.left]} {V N : ∀ j, D[(B j).toOver.left]}
    (k₀ : V₀ ⊞ M₀ ≅ Q.obj E₀.resolution) (k : ∀ j, V j ⊞ N j ≅ Q.obj (E j).resolution) :
    ∃ iso : ((dmStackDerivedPullback π₀.left hC.1 hM.1).obj V₀ ⊞
          ⨁ fun j => (dmStackDerivedPullback (π j).left (hB j).1 hM.1).obj (V j)) ⊞
        ((dmStackDerivedPullback π₀.left hC.1 hM.1).obj M₀ ⊞
          ⨁ fun j => (dmStackDerivedPullback (π j).left (hB j).1 hM.1).obj (N j)) ≅
        Q.obj th.G.resolution,
      biprod.inl ≫ iso.hom ≫ th.G.morphism = biprod.desc
        ((dmStackDerivedPullback π₀.left hC.1 hM.1).map (biprod.inl ≫ k₀.hom ≫ E₀.morphism) ≫
          (RelativeDmCotangentDescent (X := C.toOver.left) (S := A₀.toOver.left)
            (X' := M.toOver.left) (S' := th.D.toOver.left) hC.1 hM.1 hA₀.1 th.hD.1 i₀.left th.k.left π₀.left
            th.seed.base th.seed.cell E₀.presentation th.G.presentation).val)
        (biproduct.desc fun j =>
          (dmStackDerivedPullback (π j).left (hB j).1 hM.1).map
              (biprod.inl ≫ (k j).hom ≫ (E j).morphism) ≫
            (RelativeDmCotangentDescent (X := (B j).toOver.left) (S := (A j).toOver.left)
              (X' := M.toOver.left) (S' := th.D.toOver.left) (hB j).1 hM.1 (hA j).1 th.hD.1 (i j).left th.k.left
              (π j).left (th.arm j).base (th.arm j).cell (E j).presentation
              th.G.presentation).val) ∧
      biprod.inr ≫ iso.hom ≫ th.G.morphism = biprod.desc
        ((dmStackDerivedPullback π₀.left hC.1 hM.1).map (biprod.inr ≫ k₀.hom ≫ E₀.morphism) ≫
          (RelativeDmCotangentDescent (X := C.toOver.left) (S := A₀.toOver.left)
            (X' := M.toOver.left) (S' := th.D.toOver.left) hC.1 hM.1 hA₀.1 th.hD.1 i₀.left th.k.left π₀.left
            th.seed.base th.seed.cell E₀.presentation th.G.presentation).val)
        (biproduct.desc fun j =>
          (dmStackDerivedPullback (π j).left (hB j).1 hM.1).map
              (biprod.inr ≫ (k j).hom ≫ (E j).morphism) ≫
            (RelativeDmCotangentDescent (X := (B j).toOver.left) (S := (A j).toOver.left)
              (X' := M.toOver.left) (S' := th.D.toOver.left) (hB j).1 hM.1 (hA j).1 th.hD.1 (i j).left th.k.left
              (π j).left (th.arm j).base (th.arm j).cell (E j).presentation
              th.G.presentation).val) := by
  have h₀ := dmStackDerivedPullback_additive π₀.left hC.1 hM.1
  have hj := fun j => dmStackDerivedPullback_additive (π j).left (hB j).1 hM.1
  obtain ⟨m₀, m₀l, m₀r⟩ :=
    bigJFixed_augmented_arm_iso (dmStackDerivedPullback π₀.left hC.1 hM.1) k₀
  have hm := fun j =>
    bigJFixed_augmented_arm_iso (dmStackDerivedPullback (π j).left (hB j).1 hM.1) (k j)
  choose m ml mr using hm
  obtain ⟨e, he₁, he₂⟩ := th.sum.exists_rest_iso m₀ m
  refine ⟨e, ?_, ?_⟩
  · rw [← Category.assoc, he₁]
    apply biprod.hom_ext'
    · refine Eq.trans ?_ (biprod.inl_desc _ _).symm
      rw [biprod.inl_desc_assoc, ← Category.assoc, m₀l, Category.assoc,
        th.seed.arrow_morphism, ← Category.assoc, ← Functor.map_comp, Category.assoc]
    · refine Eq.trans ?_ (biprod.inr_desc _ _).symm
      rw [biprod.inr_desc_assoc]
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc_assoc, biproduct.ι_desc, ← Category.assoc, ml, Category.assoc,
        (th.arm j).arrow_morphism, ← Category.assoc, ← Functor.map_comp, Category.assoc]
  · rw [← Category.assoc, he₂]
    apply biprod.hom_ext'
    · refine Eq.trans ?_ (biprod.inl_desc _ _).symm
      rw [biprod.inl_desc_assoc, ← Category.assoc, m₀r, Category.assoc,
        th.seed.arrow_morphism, ← Category.assoc, ← Functor.map_comp, Category.assoc]
    · refine Eq.trans ?_ (biprod.inr_desc _ _).symm
      rw [biprod.inr_desc_assoc]
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc_assoc, biproduct.ι_desc, ← Category.assoc, mr, Category.assoc,
        (th.arm j).arrow_morphism, ← Category.assoc, ← Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
