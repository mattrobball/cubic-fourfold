module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_rebuild_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand.base.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section

namespace HodgeAtoms.Stack

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
open DerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _

/-- The summands of a product theory can be chosen so that every map of the bases is a map over
the ground field. -/
structure BigJProductOver {C : StackOver S₀} {n : ℕ} {B : Fin n → StackOver S₀}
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
    (th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π U) : Prop where
  out : ∃ (seed : TheorySummand E₀ th.G π₀.left) (arm : ∀ j, TheorySummand (E j) th.G (π j).left),
    BigJSplitFamily seed.arrow (fun j => (arm j).arrow) ∧
    (∃ v : StackOver.Hom th.D A₀, seed.base = v.left) ∧
    ∀ j, ∃ v : StackOver.Hom th.D (A j), (arm j).base = v.left

/-- A summand equal to the identity summand has the identity as its map of the bases. -/
theorem bigJFixed_refl_seed_base {X A : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {hA : IsAlgebraicStack A} {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {E G : RelativePerfectObstructionTheory i hX hA} (h : G = E)
    (seed : TheorySummand E G (𝟙 X.toSchPseudofunctor))
    (hs : HEq seed (TheorySummand.refl E)) : seed.base = 𝟙 A.toSchPseudofunctor := by
  subst h
  obtain rfl := eq_of_heq hs
  exact TheorySummand.refl_base _

set_option cleanup.letToHave false in
/-- The first stage: the theory of the seed itself. -/
theorem bigJFixed_product_over_zero {C : StackOver S₀} {B : Fin 0 → StackOver S₀}
    {hC : IsSeparatedDMFiniteType C} {hB : ∀ j, IsSeparatedDMFiniteType (B j)}
    {A₀ : StackOver S₀} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1}
    {A : Fin 0 → StackOver S₀} {l : Fin 0 → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin 0 → ℕ}
    (X : Σ M : StackOver S₀, StackOver.Hom M C × (∀ j, StackOver.Hom M (B j)))
    (hX : X = ⟨C, @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver,
      fun j => Fin.elim0 j⟩)
    {hM : IsSeparatedDMFiniteType X.1} {U : Σ d : ℤ, rationalChowGroup X.1.X d}
    (th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM X.2.1 X.2.2 U)
    (h : th.D = A₀ ∧ HEq th.k i₀ ∧ HEq th.G E₀ ∧ HEq th.seed (TheorySummand.refl E₀)) :
    BigJProductOver th := by
  subst hX
  refine ⟨th.seed,th.arm,th.sum,?_,fun j => j.elim0⟩
  obtain ⟨D,t,hD,k,G,r₁,r₀,J,deg,cls,seed,arm,d₁,d₂,d₃,sum⟩ := th
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  subst h₁
  obtain rfl := eq_of_heq h₂
  exact ⟨@CategoryStruct.id (Over (schemeStack S₀)) inferInstance D.toOver,
    bigJFixed_refl_seed_base (eq_of_heq h₃) seed h₄⟩

set_option cleanup.letToHave false in
/-- One more arm: the summands of the tail composed with the first summand of a product. -/
theorem bigJFixed_product_over_step {C : StackOver S₀} {n : ℕ} {B : Fin (n+1) → StackOver S₀}
    {hC : IsSeparatedDMFiniteType C} {hB : ∀ j, IsSeparatedDMFiniteType (B j)}
    {A₀ : StackOver S₀} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1}
    {A : Fin (n+1) → StackOver S₀} {l : Fin (n+1) → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin (n+1) → ℕ}
    {T M : StackOver S₀} {hT : IsSeparatedDMFiniteType T} {hM : IsSeparatedDMFiniteType M}
    {τ₀ : StackOver.Hom T C} {τ : ∀ j : Fin n, StackOver.Hom T (B j.succ)}
    {U : Σ d : ℤ, rationalChowGroup T.X d} {U' : Σ d : ℤ, rationalChowGroup M.X d}
    {th : BigJProductTheory hC (fun j => hB j.succ) hA₀ E₀ (fun j => hA j.succ)
      (fun j => E j.succ) ρ₁ ρ₀ (fun j => s₁ j.succ) (fun j => s₀ j.succ) hT τ₀ τ U}
    (hov : BigJProductOver th)
    {v : StackOver.Hom M T} {w : StackOver.Hom M (B 0)}
    {π₀ : StackOver.Hom M C} {π : ∀ j, StackOver.Hom M (B j)}
    (h₀ : π₀ = cmp v τ₀) (hw : π 0 = w) (hs : ∀ j : Fin n, π j.succ = cmp v (τ j))
    (th' : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π U')
    (L : TheorySummand th.G th'.G v.left) (R : TheorySummand (E 0) th'.G w.left)
    (sum : L.IsSum R) (prod : L.IsProduct R) : BigJProductOver th' := by
  obtain ⟨seed,arm,hsplit,⟨a₀,ha₀⟩,ha⟩ := hov.out
  obtain ⟨u,u',-,hu,hu'⟩ := prod.cart
  subst h₀
  let arms : ∀ j, TheorySummand (E j) th'.G (π j).left := fun j =>
    Fin.cases (motive := fun j => TheorySummand (E j) th'.G (π j).left)
      (cast (congrArg (fun z : StackOver.Hom M (B 0) => TheorySummand (E 0) th'.G z.left) hw.symm) R)
      (fun j => cast (congrArg (fun z : StackOver.Hom M (B j.succ) =>
        TheorySummand (E j.succ) th'.G z.left) (hs j).symm) ((arm j).comp L)) j
  have := dmStackDerivedPullback_additive v.left hT.1 hM.1
  obtain ⟨c0, hc0⟩ := TheorySummand.cast_arrow hw R
  have hcs := fun j : Fin n => TheorySummand.cast_arrow (hs j) ((arm j).comp L)
  choose cs hcs using hcs
  have hfam : BigJSplitFamily (seed.comp L).arrow fun j => (arms j).arrow :=
    BigJSplitFamily.step (dmStackDerivedPullback v.left hT.1 hM.1) hsplit sum.split
      ((dmDerivedPullbackCompIso τ₀.left v.left hC.1 hT.1 hM.1).app _)
      (TheorySummand.comp_arrow seed L) c0 hc0
      (fun j => cs j ≪≫ (dmDerivedPullbackCompIso (τ j).left v.left (hB j.succ).1 hT.1 hM.1).app _)
      (fun j => (hcs j).trans ((congrArg (fun z => (cs j).hom ≫ z)
        (TheorySummand.comp_arrow (arm j) L)).trans (Category.assoc _ _ _).symm))
  have cb : ∀ {j} {z z' : StackOver.Hom M (B j)} (h : z = z')
      (N : TheorySummand (E j) th'.G z'.left),
      (cast (congrArg (fun z : StackOver.Hom M (B j) => TheorySummand (E j) th'.G z.left) h.symm)
        N).base = N.base := by
    intro j z z' h N
    subst h
    rfl
  refine ⟨seed.comp L,arms,hfam,⟨cmp u a₀,?_⟩,fun j => ?_⟩
  · exact (TheorySummand.comp_base seed L).trans (congrArg₂ (fun a b => a ≫ b) hu ha₀)
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨u',(cb hw R).trans hu'⟩
    · obtain ⟨a,h⟩ := ha j
      exact ⟨cmp u a,(cb (hs j) ((arm j).comp L)).trans
        ((TheorySummand.comp_base (arm j) L).trans (congrArg₂ (fun a b => a ≫ b) hu h))⟩

set_option cleanup.letToHave false in
/-- For the ordered product built one arm at a time, the summand of the seed and those of the
arms can be chosen so that all their base maps are maps over the ground field. -/
theorem bigJFixed_product_over {m : ℕ} {C : StackOver S₀} (B : Fin m → StackOver S₀)
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {ρ₁ ρ₀ : ℕ}
    {A : Fin m → StackOver S₀} {l : Fin m → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    (i : ∀ j, Hom (B j) (A j))
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {s₁ s₀ : Fin m → ℕ} :
    let model := fun (k : ℕ) (e : Fin k → Fin m) =>
      bigJFixedOrderedMatching (C := C) (F := baseStackL S₀) (fun j => B (e j))
        (fun _ => toBaseHomL C) (fun j => toBaseHomL (B (e j)))
    ∀ (hM : ∀ k e, IsSeparatedDMFiniteType (model k e).1)
      (UQ : ∀ k e, Σ d : ℤ, rationalChowGroup (model k e).1.X d)
      (p : ∀ k (e : Fin (k+1) → Fin m), Hom (model (k+1) e).1 (model k fun j => e j.succ).1)
      (q : ∀ k (e : Fin (k+1) → Fin m), Hom (model (k+1) e).1 (B (e 0))),
    (∀ k (e : Fin (k+1) → Fin m),
      let T := model k fun j => e j.succ
      let M := model (k+1) e
      M.2.2 0 = q k e ∧ (∀ j : Fin k, M.2.2 j.succ = cmp (p k e) (T.2.2 j)) ∧
      M.2.1 = cmp (p k e) T.2.1) →
    ∀ TH : ∀ k e, BigJProductTheory hC (fun j => hB (e j)) hA₀ E₀ (fun j => hA (e j))
        (fun j => E (e j)) ρ₁ ρ₀ (fun j => s₁ (e j)) (fun j => s₀ (e j)) (hM k e)
        (model k e).2.1 (model k e).2.2 (UQ k e),
      (∀ e, IsIso (TH 0 e).seed.arrow ∧ (TH 0 e).D = A₀ ∧ HEq (TH 0 e).k i₀ ∧
        HEq (TH 0 e).G E₀ ∧ HEq (TH 0 e).seed (TheorySummand.refl E₀)) →
      (∀ k (e : Fin (k+1) → Fin m),
        ∃ (L : TheorySummand (TH k fun j => e j.succ).G (TH (k+1) e).G (p k e).left)
          (R : TheorySummand (E (e 0)) (TH (k+1) e).G (q k e).left),
          L.IsSum R ∧ L.IsProduct R) →
    ∀ k e, BigJProductOver (TH k e) := by
  intro model hM UQ p q hproj TH hz hstep k
  induction k with
  | zero =>
    intro e
    exact bigJFixed_product_over_zero (model 0 e) (bigJFixedOrderedMatching_zero _ _ _) (TH 0 e) (hz e).2
  | succ k ih =>
    intro e
    obtain ⟨L,R,sum,prod⟩ := hstep k e
    obtain ⟨h₂,h₃,h₁⟩ := hproj k e
    exact bigJFixed_product_over_step (ih fun j => e j.succ) h₁ h₂ h₃ (TH (k+1) e) L R sum prod

end HodgeAtoms.Stack
