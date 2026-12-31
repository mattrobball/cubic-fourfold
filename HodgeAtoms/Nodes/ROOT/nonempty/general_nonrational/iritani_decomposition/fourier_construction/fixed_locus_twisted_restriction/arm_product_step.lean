module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_sum_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand.api
public import Mathlib.Algebra.BigOperators.Fin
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

/-- A class on a stack `M` with projections to a seed `C` and to arms `B j`,
presented as the virtual class of one relative obstruction theory over a
smooth base. The theory of the seed and the theory of every arm are summands
of it along the projections; its base dimension and its two ranks are the
sums of those of the seed and of the arms. -/
structure BigJProductTheory {C : StackOver S₀} {n : ℕ} {B : Fin n → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin n → ℕ)
    {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    (π₀ : StackOver.Hom M C) (π : ∀ j, StackOver.Hom M (B j))
    (U : Σ d : ℤ, rationalChowGroup M.X d) where
  /-- The smooth base. -/
  D : StackOver S₀
  /-- Its dimension. -/
  t : ℤ
  hD : SmoothAlgebraicStackOfDimension D t
  /-- The map to the base. -/
  k : StackOver.Hom M D
  /-- The theory. -/
  G : RelativePerfectObstructionTheory k.left hM.1 hD.1
  /-- The rank in degree minus one. -/
  r₁ : ℕ
  /-- The rank in degree zero. -/
  r₀ : ℕ
  /-- The cone presentation. -/
  J : BehrendFantechiConeWitness hM hD k G r₁ r₀
  deg : U.1 = t + (r₀ : ℤ) - r₁
  cls : rationalChowReindex (X := M.X) deg U.2 = behrendFantechiVirtualClass hM hD k G J
  /-- The theory of the seed is a summand. -/
  seed : TheorySummand E₀ G π₀.left
  /-- The theory of each arm is a summand. -/
  arm : ∀ j, TheorySummand (E j) G (π j).left
  dim_eq : t = l₀ + ∑ j, l j
  r₁_eq : r₁ = ρ₁ + ∑ j, s₁ j
  r₀_eq : r₀ = ρ₀ + ∑ j, s₀ j
  /-- The seed and the arms together make up the theory. -/
  sum : BigJSplitFamily seed.arrow fun j => (arm j).arrow

/-- With no arm, the virtual class of the seed is presented by the theory of
the seed itself, and the arrow of the seed is an isomorphism. -/
theorem bigJFixed_product_theory_base_sum {C : StackOver S₀} {B : Fin 0 → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : StackOver.Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin 0 → StackOver S₀} {l : Fin 0 → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {ρ₁ ρ₀ : ℕ} (H₀ : BehrendFantechiConeWitness hC hA₀ i₀ E₀ ρ₁ ρ₀) (s₁ s₀ : Fin 0 → ℕ)
    (X : Σ M : StackOver S₀, StackOver.Hom M C × (∀ j, StackOver.Hom M (B j)))
    (hX : X = ⟨C, @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver,
      fun j => Fin.elim0 j⟩)
    (hM : IsSeparatedDMFiniteType X.1) :
    ∃ U : Σ d : ℤ, rationalChowGroup X.1.X d,
      HEq U (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d) ∧
      ∃ th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM X.2.1 X.2.2 U,
        IsIso th.seed.arrow := by
  subst hX
  have := TheorySummand.isIso_refl_arrow E₀
  refine ⟨⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩, HEq.rfl, ⟨A₀, l₀, hA₀, i₀, E₀, ρ₁, ρ₀,
    H₀, rfl, rationalChowReindex_rfl _, TheorySummand.refl E₀, fun j => j.elim0, ?_, ?_, ?_,
    bigJSplitFamily_of_isIso _ _⟩, TheorySummand.isIso_refl_arrow E₀⟩
  all_goals simp

/-- With no arm, the virtual class of the seed is presented by the theory of
the seed itself. -/
theorem bigJFixed_product_theory_base {C : StackOver S₀} {B : Fin 0 → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : StackOver.Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin 0 → StackOver S₀} {l : Fin 0 → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {ρ₁ ρ₀ : ℕ} (H₀ : BehrendFantechiConeWitness hC hA₀ i₀ E₀ ρ₁ ρ₀) (s₁ s₀ : Fin 0 → ℕ)
    (X : Σ M : StackOver S₀, StackOver.Hom M C × (∀ j, StackOver.Hom M (B j)))
    (hX : X = ⟨C, @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver,
      fun j => Fin.elim0 j⟩)
    (hM : IsSeparatedDMFiniteType X.1) :
    ∃ U : Σ d : ℤ, rationalChowGroup X.1.X d,
      HEq U (⟨_, behrendFantechiVirtualClass hC hA₀ i₀ E₀ H₀⟩ : Σ d : ℤ, rationalChowGroup C.X d) ∧
      Nonempty (BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM X.2.1 X.2.2 U) := by
  obtain ⟨U, hU, th, -⟩ := bigJFixed_product_theory_base_sum hC hB hA₀ i₀ E₀ hA E H₀ s₁ s₀ X hX hM
  exact ⟨U, hU, ⟨th⟩⟩

set_option cleanup.letToHave false in
/-- One more arm, with the sum. If a class on `T` is presented by a theory, then on a
product `M` of `T` with a new arm the exterior product with the virtual class of that arm
is presented by a theory which is the sum of the theory of `T` and the theory of the arm. -/
theorem bigJFixed_product_theory_step_sum {C : StackOver S₀} {n : ℕ} {B : Fin (n+1) → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin (n+1) → StackOver S₀} {l : Fin (n+1) → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin (n+1) → ℕ)
    (H : BehrendFantechiConeWitness (hB 0) (hA 0) (i 0) (E 0) (s₁ 0) (s₀ 0))
    {T M : StackOver S₀} (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (τ₀ : StackOver.Hom T C) (τ : ∀ j : Fin n, StackOver.Hom T (B j.succ))
    (U : Σ d : ℤ, rationalChowGroup T.X d)
    (th : BigJProductTheory hC (fun j => hB j.succ) hA₀ E₀ (fun j => hA j.succ)
      (fun j => E j.succ) ρ₁ ρ₀ (fun j => s₁ j.succ) (fun j => s₀ j.succ) hT τ₀ τ U)
    (v : StackOver.Hom M T) (w : StackOver.Hom M (B 0))
    (cart : IsTwoCartesian v.left w.left T.toBase (B 0).toBase)
    (π₀ : StackOver.Hom M C) (π : ∀ j, StackOver.Hom M (B j))
    (h₀ : π₀ = cmp v τ₀) (hw : π 0 = w) (hs : ∀ j : Fin n, π j.succ = cmp v (τ j)) :
    ∃ (th' : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π
      ⟨U.1 + (l 0 + (s₀ 0 : ℤ) - s₁ 0),
        (bigJFixed_chow_product hT (hB 0) hM v w cart U.1 (l 0 + (s₀ 0 : ℤ) - s₁ 0)).exists.choose
          U.2 (behrendFantechiVirtualClass (hB 0) (hA 0) (i 0) (E 0) H)⟩)
      (L : TheorySummand th.G th'.G v.left) (R : TheorySummand (E 0) th'.G w.left),
      L.IsSum R ∧ L.IsProduct R := by
  obtain ⟨d, U⟩ := U
  obtain ⟨D₁, t, hD₁, κ, G₁, r₁, r₀, J₁, deg, cls, seed, arm, dimeq, r1eq, r0eq, hsplit⟩ := th
  dsimp only at deg cls ⊢
  subst deg
  subst h₀
  rw [rationalChowReindex_rfl] at cls
  subst cls
  obtain ⟨D, u, u', hD, uv, univ⟩ := exists_stackProduct hD₁ (hA 0)
  obtain ⟨kk, ⟨c₁⟩, ⟨c₂⟩⟩ := univ M (cmp v κ) (cmp w (i 0))
  obtain ⟨G, -, J, sum, hsum, hprod, -⟩ := bigJFixed_augmented_sum_evaluation hT (hB 0) hM v w cart
    hD₁ (hA 0) hD κ (i 0) kk G₁ (E 0) J₁ H u u' uv c₁ c₂
    (isoBiprodZero (isZero_zero _)).symm (isoBiprodZero (isZero_zero _)).symm
  let left : TheorySummand G₁ G v.left :=
    ⟨u.left, c₁, biprod.inl ≫ sum.hom, (Category.assoc _ _ _).trans
      ((congrArg (fun z => biprod.inl ≫ z) hsum).trans (biprod.inl_desc _ _))⟩
  let right : TheorySummand (E 0) G w.left :=
    ⟨u'.left, c₂, biprod.inr ≫ sum.hom, (Category.assoc _ _ _).trans
      ((congrArg (fun z => biprod.inr ≫ z) hsum).trans (biprod.inr_desc _ _))⟩
  have hd : t + (r₀ : ℤ) - r₁ + (l 0 + (s₀ 0 : ℤ) - s₁ 0) =
      t + l 0 + ((r₀ + s₀ 0 : ℕ) : ℤ) - ((r₁ + s₁ 0 : ℕ) : ℤ) := by
    push_cast
    ring
  have h := hprod (t + (r₀ : ℤ) - r₁) (l 0 + (s₀ 0 : ℤ) - s₁ 0) rfl rfl hd.symm
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl] at h
  let arms : ∀ j, TheorySummand (E j) G (π j).left := fun j =>
    Fin.cases (motive := fun j => TheorySummand (E j) G (π j).left)
      (cast (congrArg (fun z : StackOver.Hom M (B 0) => TheorySummand (E 0) G z.left) hw.symm) right)
      (fun j => cast (congrArg (fun z : StackOver.Hom M (B j.succ) =>
        TheorySummand (E j.succ) G z.left) (hs j).symm) ((arm j).comp left)) j
  have := dmStackDerivedPullback_additive v.left hT.1 hM.1
  obtain ⟨c0, hc0⟩ := TheorySummand.cast_arrow hw right
  have hcs := fun j : Fin n => TheorySummand.cast_arrow (hs j) ((arm j).comp left)
  choose cs hcs using hcs
  have hfam : BigJSplitFamily (seed.comp left).arrow fun j => (arms j).arrow :=
    BigJSplitFamily.step (dmStackDerivedPullback v.left hT.1 hM.1) hsplit (bigJFixed_sum_split sum)
      ((dmDerivedPullbackCompIso τ₀.left v.left hC.1 hT.1 hM.1).app _)
      (TheorySummand.comp_arrow seed left) c0 hc0
      (fun j => cs j ≪≫ (dmDerivedPullbackCompIso (τ j).left v.left (hB j.succ).1 hT.1 hM.1).app _)
      (fun j => (hcs j).trans ((congrArg (fun z => (cs j).hom ≫ z)
        (TheorySummand.comp_arrow (arm j) left)).trans (Category.assoc _ _ _).symm))
  refine ⟨⟨D, t + l 0, hD, kk, G, r₁ + s₁ 0, r₀ + s₀ 0, J, hd, ?_, seed.comp left, arms,
    ?_, ?_, ?_, hfam⟩, left, right, ⟨bigJFixed_sum_split sum⟩, ⟨u, u', uv, rfl, rfl⟩⟩
  · dsimp only
    rw [h, rationalChowReindex_trans_apply]
    exact rationalChowReindex_rfl _
  · rw [dimeq, Fin.sum_univ_succ]
    ring
  · rw [r1eq, Fin.sum_univ_succ]
    ring
  · rw [r0eq, Fin.sum_univ_succ]
    ring

set_option cleanup.letToHave false in
/-- One more arm. If a class on `T` is presented by a theory containing the
seed and the arms of the tail, then on a product `M` of `T` with a new arm
the exterior product with the virtual class of that arm is presented by a
theory containing the seed and all the arms. -/
theorem bigJFixed_product_theory_step {C : StackOver S₀} {n : ℕ} {B : Fin (n+1) → StackOver S₀}
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    {i₀ : StackOver.Hom C A₀}
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {A : Fin (n+1) → StackOver S₀} {l : Fin (n+1) → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    (ρ₁ ρ₀ : ℕ) (s₁ s₀ : Fin (n+1) → ℕ)
    (H : BehrendFantechiConeWitness (hB 0) (hA 0) (i 0) (E 0) (s₁ 0) (s₀ 0))
    {T M : StackOver S₀} (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (τ₀ : StackOver.Hom T C) (τ : ∀ j : Fin n, StackOver.Hom T (B j.succ))
    (U : Σ d : ℤ, rationalChowGroup T.X d)
    (th : Nonempty (BigJProductTheory hC (fun j => hB j.succ) hA₀ E₀ (fun j => hA j.succ)
      (fun j => E j.succ) ρ₁ ρ₀ (fun j => s₁ j.succ) (fun j => s₀ j.succ) hT τ₀ τ U))
    (v : StackOver.Hom M T) (w : StackOver.Hom M (B 0))
    (cart : IsTwoCartesian v.left w.left T.toBase (B 0).toBase)
    (π₀ : StackOver.Hom M C) (π : ∀ j, StackOver.Hom M (B j))
    (h₀ : π₀ = cmp v τ₀) (hw : π 0 = w) (hs : ∀ j : Fin n, π j.succ = cmp v (τ j)) :
    Nonempty (BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π
      ⟨U.1 + (l 0 + (s₀ 0 : ℤ) - s₁ 0),
        (bigJFixed_chow_product hT (hB 0) hM v w cart U.1 (l 0 + (s₀ 0 : ℤ) - s₁ 0)).exists.choose
          U.2 (behrendFantechiVirtualClass (hB 0) (hA 0) (i 0) (E 0) H)⟩) := by
  obtain ⟨th⟩ := th
  obtain ⟨th', -⟩ := bigJFixed_product_theory_step_sum hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ H hT hM τ₀ τ U th
    v w cart π₀ π h₀ hw hs
  exact ⟨th'⟩

end HodgeAtoms.Stack
