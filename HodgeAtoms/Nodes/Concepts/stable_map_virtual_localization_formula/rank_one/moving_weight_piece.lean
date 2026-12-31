module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.naturality
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_retraction

/-!
# Weight pieces of a moving two-term presentation
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A retraction of a summand of a retract: if `m` is split mono and intertwines the idempotents
`e'` and `e`, and `i ≫ p = 𝟙`, `p ≫ i = e` with `i` factoring through `m`, then the factorization
splits `e'`. -/
theorem split_of_factorization {A : Type*} [Category* A] {K M L : A} (m : M ⟶ K) (ρ : K ⟶ M)
    (hm : m ≫ ρ = 𝟙 M) (e : K ⟶ K) (e' : M ⟶ M) (he : m ≫ e = e' ≫ m) (i : L ⟶ K) (p : K ⟶ L)
    (hi : i ≫ p = 𝟙 L) (hp : p ≫ i = e) (l : L ⟶ M) (hl : l ≫ m = i) :
    l ≫ m ≫ p = 𝟙 L ∧ (m ≫ p) ≫ l = e' := by
  refine ⟨by rw [← Category.assoc, hl, hi], ?_⟩
  have h : ((m ≫ p) ≫ l) ≫ m = e' ≫ m := by
    rw [Category.assoc, hl, Category.assoc, hp, he]
  calc (m ≫ p) ≫ l = (((m ≫ p) ≫ l) ≫ m) ≫ ρ := by rw [Category.assoc _ m ρ, hm, Category.comp_id]
    _ = (e' ≫ m) ≫ ρ := by rw [h]
    _ = e' := by rw [Category.assoc, hm, Category.comp_id]

/-- For a nontrivial character, the complex of weight subbundles of the moving presentation is the
weight summand of the complex. -/
theorem MovingTwoTermPresentation.exists_weightPieceIso {k : Type u} [Field k]
    {F : FppfSliceStack (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (V : MovingTwoTermPresentation F hF K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (hχ : χ ≠ 1) :
    Nonempty (DerivedCategory.Q.obj (V.bundles.weightSubbundleComplex χ) ≅
      V.weights.summand χ) := by
  obtain ⟨ρ, hρ, -⟩ := exists_movingRetraction V.weights
  obtain ⟨h₁, h₂⟩ := split_of_factorization V.weights.movingIncl ρ hρ _ _
    (derivedWeightProjector_naturality 1 F hF.1 V.movingDescent V.descent V.weights.movingIncl
      V.movingIncl_equivariant χ)
    (V.weights.split χ).i (V.weights.split χ).r (V.weights.split χ).retract
    (V.weights.split_r_i χ) (V.weights.movingCoproduct.cocone.ι.app ⟨⟨⟨χ, hχ⟩⟩⟩)
    (V.weights.movingι_incl ⟨⟨χ, hχ⟩⟩)
  obtain ⟨e, -⟩ := V.bundles.exists_weightSubbundleIso χ (V.weights.summand χ) _ _ h₁ h₂
  exact ⟨e⟩

end HodgeAtoms
