module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.two_fibre_product_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.refined_gysin_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Refined Gysin commutes with flat pullback on test stacks. -/
@[blueprint "refined_gysin_flat"]
theorem refinedGysin_flat {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (p : StackOver.Hom Z₁ Z) (hp : IsFlatMorphismDMStacks p.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n) (a : ℤ) :
    let g₁ : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from p ≫ g)
    let W := StackOver.twoFibreProduct g i
    let W₁ := StackOver.twoFibreProduct g₁ i
    let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
    let hW₁ := twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁
    ∃ (q : StackOver.Hom W₁ W) (hq : IsFlatMorphismDMStacks q.left)
      (hqn : IsPureRelativeDimensionDMStacks q.left n),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      (refinedGysin hY' hY hZ₁ i g₁ d hi (a + (n : ℤ))).comp
          (rationalChowFlatPullback hZ₁ hZ p hp n hn a) =
        rationalChowReindex (X := W₁.X)
            (show a - (d : ℤ) + n = a + n - d by omega) ∘ₗ
          rationalChowFlatPullback hW₁ hW q hq n hqn (a - (d : ℤ)) ∘ₗ
          refinedGysin hY' hY hZ i g d hi a := by
  classical
  dsimp only
  let g₁ : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from p ≫ g)
  obtain ⟨q, hq, hqn, hcart⟩ :=
    exists_twoFibreProductBaseChange_flat_pure i g p hp n hn
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin (K := K) hY' hY hZ i g d hi
  obtain ⟨F₁, hF₁⟩ := refinedGysin_eq_gysin (K := K) hY' hY hZ₁ i g₁ d hi
  obtain ⟨m, c, v, hcflat, hcn, hmparam, hmsq, hmflat, hmn, hc, hv, hvP,
    hvflat, hvn, hspec⟩ :=
    exists_refinedGysin_deformation_baseChange (K := K) hY' hY hZ hZ₁ i g d p hp
      n hn F g₁ rfl F₁ q hq hqn hcart
  have hu : ∃ u : StackOver.Hom
      (bundleTotalSpace (twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁).1 F₁.bundle)
      (bundleTotalSpace (twoFibreProduct_dmFiniteType hY' hY hZ i g).1 F.bundle),
      IsTwoCartesian u.left
        (bundleProj (twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁).1 F₁.bundle).left
        (bundleProj (twoFibreProduct_dmFiniteType hY' hY hZ i g).1 F.bundle).left q.left ∧
      IsTwoCartesian c.left F₁.embed.left F.embed.left u.left := by
    have hi₁ : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory i.left i.left) := ⟨Iso.refl _⟩
    have hg₁ : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory g₁.left (p.left.vcomp g.left)) :=
      ⟨Iso.refl _⟩
    exact exists_bundle_comparison (K := K) hY' hY hZ₁ i i hi₁ g d p g₁ hg₁ F F₁ q hcart m
      hmparam hmsq c hc
  obtain ⟨u, hu1, hue⟩ := hu
  have hmain := normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
    (K := K)
    (W := StackOver.twoFibreProduct g i)
    (Z := Z)
    (W₁ := StackOver.twoFibreProduct g₁ i)
    (Z₁ := Z₁)
    (w := StackOver.twoFibreProductFst g i)
    (w₁ := StackOver.twoFibreProductFst g₁ i)
    (hW := twoFibreProduct_dmFiniteType hY' hY hZ i g)
    (hW₁ := twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁)
    (hZ := hZ) (hZ₁ := hZ₁)
    (r := d) (E := F.normalModule) (E₁ := F₁.normalModule)
    (G := F.toNormalConeEmbeddingInBundle)
    (G₁ := F₁.toNormalConeEmbeddingInBundle)
    (p := p) (hp := hp) (n := n) (hn := hn)
    (q := q) (hq := hq) (hqn := hqn) (_hsq := hcart)
    (c := c) (hcflat := hcflat) (hcn := hcn)
    (hspec := hspec) (u := u) (hu := hu1) (hue := hue)
  refine ⟨q, hq, hqn, hcart, ?_⟩
  rw [hF₁, hF]
  exact hmain a

end HodgeAtoms.Stack
