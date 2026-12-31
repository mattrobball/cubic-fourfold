module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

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

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _

set_option cleanup.letToHave false in
/-- The product of all arms with the centre, with the sum. If a class on `T`
is presented by a theory, then on a product `M` of `T` with one more stack `K`
the virtual class of one theory over a smooth base is the exterior product
with the virtual class of `K`, and this theory is the sum of the theory of `T`
and the theory of `K` along the two projections. -/
theorem bigJFixed_centre_product_sum {C : StackOver S₀} {n : ℕ} {B : Fin n → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin n → ℕ)
    {K : StackOver S₀} (hK : IsSeparatedDMFiniteType K)
    {A' : StackOver S₀} {l' : ℤ} (hA' : SmoothAlgebraicStackOfDimension A' l')
    (i' : StackOver.Hom K A')
    (E' : RelativePerfectObstructionTheory i'.left hK.1 hA'.1)
    {c₁ c₀ : ℕ} (H' : BehrendFantechiConeWitness hK hA' i' E' c₁ c₀)
    {T M : StackOver S₀} (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (τ₀ : StackOver.Hom T C) (τ : ∀ j : Fin n, StackOver.Hom T (B j))
    (U : Σ d : ℤ, rationalChowGroup T.X d)
    (th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U)
    (v : StackOver.Hom M T) (w : StackOver.Hom M K)
    (cart : IsTwoCartesian v.left w.left T.toBase K.toBase) :
    ∃ (D : StackOver S₀) (t : ℤ) (hD : SmoothAlgebraicStackOfDimension D t)
      (k : StackOver.Hom M D)
      (G : RelativePerfectObstructionTheory k.left hM.1 hD.1) (r₁ r₀ : ℕ)
      (J : BehrendFantechiConeWitness hM hD k G r₁ r₀)
      (deg : U.1 + (l' + (c₀ : ℤ) - c₁) = t + (r₀ : ℤ) - r₁),
      rationalChowReindex (X := M.X) deg.symm (behrendFantechiVirtualClass hM hD k G J) =
        (bigJFixed_chow_product hT hK hM v w cart U.1 (l' + (c₀ : ℤ) - c₁)).exists.choose U.2
          (behrendFantechiVirtualClass hK hA' i' E' H') ∧
      (∃ (L : TheorySummand th.G G v.left) (R : TheorySummand E' G w.left),
        L.IsSum R ∧ L.IsProduct R) ∧
      t = th.t + l' ∧ r₁ = th.r₁ + c₁ ∧ r₀ = th.r₀ + c₀ := by
  obtain ⟨d, U⟩ := U
  obtain ⟨D₁, t, hD₁, κ, G₁, r₁, r₀, J₁, deg, cls, seed, arm, dimeq, r1eq, r0eq, -⟩ := th
  dsimp only at deg cls ⊢
  subst deg
  rw [rationalChowReindex_rfl] at cls
  subst cls
  obtain ⟨D, u, u', hD, uv, univ⟩ := exists_stackProduct hD₁ hA'
  obtain ⟨kk, ⟨e₁⟩, ⟨e₂⟩⟩ := univ M (cmp v κ) (cmp w i')
  obtain ⟨G, -, J, sum, hsum, hprod, -⟩ := bigJFixed_augmented_sum_evaluation hT hK hM v w cart
    hD₁ hA' hD κ i' kk G₁ E' J₁ H' u u' uv e₁ e₂
    (isoBiprodZero (isZero_zero _)).symm (isoBiprodZero (isZero_zero _)).symm
  let left : TheorySummand G₁ G v.left :=
    ⟨u.left, e₁, biprod.inl ≫ sum.hom, (Category.assoc _ _ _).trans
      ((congrArg (fun z => biprod.inl ≫ z) hsum).trans (biprod.inl_desc _ _))⟩
  let right : TheorySummand E' G w.left :=
    ⟨u'.left, e₂, biprod.inr ≫ sum.hom, (Category.assoc _ _ _).trans
      ((congrArg (fun z => biprod.inr ≫ z) hsum).trans (biprod.inr_desc _ _))⟩
  have hd : t + (r₀ : ℤ) - r₁ + (l' + (c₀ : ℤ) - c₁) =
      t + l' + ((r₀ + c₀ : ℕ) : ℤ) - ((r₁ + c₁ : ℕ) : ℤ) := by
    push_cast
    ring
  have h := hprod (t + (r₀ : ℤ) - r₁) (l' + (c₀ : ℤ) - c₁) rfl rfl hd.symm
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl] at h
  exact ⟨D, t + l', hD, kk, G, r₁ + c₁, r₀ + c₀, J, hd, h.symm,
    ⟨left, right, ⟨bigJFixed_sum_split sum⟩, ⟨u, u', uv, rfl, rfl⟩⟩, rfl, rfl, rfl⟩

set_option cleanup.letToHave false in
/-- The product of all arms with the centre. If a class on `T` is presented
by a theory containing a seed and arms, then on a product `M` of `T` with one
more stack `K` the virtual class of one theory over a smooth base is the
exterior product with the virtual class of `K`. The theories of the seed, of
every arm and of `K` are summands of it, and its base dimension and ranks are
the sums. -/
theorem bigJFixed_centre_product {C : StackOver S₀} {n : ℕ} {B : Fin n → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin n → ℕ)
    {K : StackOver S₀} (hK : IsSeparatedDMFiniteType K)
    {A' : StackOver S₀} {l' : ℤ} (hA' : SmoothAlgebraicStackOfDimension A' l')
    (i' : StackOver.Hom K A')
    (E' : RelativePerfectObstructionTheory i'.left hK.1 hA'.1)
    {c₁ c₀ : ℕ} (H' : BehrendFantechiConeWitness hK hA' i' E' c₁ c₀)
    {T M : StackOver S₀} (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (τ₀ : StackOver.Hom T C) (τ : ∀ j : Fin n, StackOver.Hom T (B j))
    (U : Σ d : ℤ, rationalChowGroup T.X d)
    (th : Nonempty (BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U))
    (v : StackOver.Hom M T) (w : StackOver.Hom M K)
    (cart : IsTwoCartesian v.left w.left T.toBase K.toBase) :
    ∃ (D : StackOver S₀) (t : ℤ) (hD : SmoothAlgebraicStackOfDimension D t)
      (k : StackOver.Hom M D)
      (G : RelativePerfectObstructionTheory k.left hM.1 hD.1) (r₁ r₀ : ℕ)
      (J : BehrendFantechiConeWitness hM hD k G r₁ r₀)
      (deg : U.1 + (l' + (c₀ : ℤ) - c₁) = t + (r₀ : ℤ) - r₁),
      rationalChowReindex (X := M.X) deg.symm (behrendFantechiVirtualClass hM hD k G J) =
        (bigJFixed_chow_product hT hK hM v w cart U.1 (l' + (c₀ : ℤ) - c₁)).exists.choose U.2
          (behrendFantechiVirtualClass hK hA' i' E' H') ∧
      Nonempty (TheorySummand E₀ G (cmp v τ₀).left) ∧
      (∀ j, Nonempty (TheorySummand (E j) G (cmp v (τ j)).left)) ∧
      Nonempty (TheorySummand E' G w.left) ∧
      t = l₀ + ∑ j, l j + l' ∧ r₁ = ρ₁ + ∑ j, s₁ j + c₁ ∧ r₀ = ρ₀ + ∑ j, s₀ j + c₀ := by
  obtain ⟨th⟩ := th
  obtain ⟨D, t, hD, k, G, r₁, r₀, J, deg, product, ⟨L, R, -⟩, ht, h1, h0⟩ :=
    bigJFixed_centre_product_sum hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hK hA' i' E' H' hT hM τ₀ τ U th v w cart
  exact ⟨D, t, hD, k, G, r₁, r₀, J, deg, product, ⟨th.seed.comp L⟩, fun j => ⟨(th.arm j).comp L⟩,
    ⟨R⟩, by rw [ht, th.dim_eq], by rw [h1, th.r₁_eq], by rw [h0, th.r₀_eq]⟩

end HodgeAtoms.Stack
