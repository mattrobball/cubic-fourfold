module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_rebuild_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom


/-- For the actual sequence of product theories, the domain boundary on
each stage is the sum of the specified arm boundaries, with seed last. -/
theorem bigJFixed_based_arm_tower {Q : StackOver S₀}
    (hQ : IsDeligneMumford Q.X) (hS : IsAlgebraicStack (schemeStack S₀))
    (H : RelativeDmCotangentPresentation Q.toBase)
    {m : ℕ} {C : StackOver S₀} (B : Fin m → StackOver S₀)
    (hC : IsSeparatedDMFiniteType C) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    {A₀ : StackOver S₀} {l₀ : ℤ} (hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀)
    (i₀ : Hom C A₀)
    (E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1)
    {ρ₁ ρ₀ : ℕ}
    {A : Fin m → StackOver S₀} {l : Fin m → ℤ}
    (hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j))
    (i : ∀ j, Hom (B j) (A j))
    (E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1)
    {s₁ s₀ : Fin m → ℕ}
    :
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
    let Z := (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧
    ∀ (k : ℕ) (e : Fin k → Fin m) (g : Hom Q (model k e).1)
      (P : Fin (k+1) → D[Q.X]) (r : ∀ j, P j ⟶ Z),
      bigJFixed_based_domain (Q := Q) (B := A₀) hQ hS H hA₀.1
        (g.left ≫ (model k e).2.1.left ≫ i₀.left) (r (Fin.last k)) →
      (∀ j, bigJFixed_based_domain (Q := Q) (B := A (e j)) hQ hS H (hA (e j)).1
        (g.left ≫ ((model k e).2.2 j).left ≫ (i (e j)).left) (r j.castSucc)) →
      bigJFixed_based_domain (Q := Q) (B := (TH k e).D) hQ hS H (TH k e).hD.1
        (g.left ≫ (TH k e).k.left) (biproduct.desc r) := by
  intro model hM UQ p q hproj TH hseed hstep Z k
  induction k with
  | zero =>
    intro e g P r hs _
    have hz : model 0 e = ⟨C, @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver,
        fun j => Fin.elim0 j⟩ := bigJFixedOrderedMatching_zero _ _ _
    exact bigJFixed_based_origin hQ hS H hA₀.1 (TH 0 e).hD.1 (model 0 e).2.1 i₀ (TH 0 e).k
      (congrArg Sigma.fst hz) (by rw [hz]) (hseed e).2.1 (hseed e).2.2.1 g.left P r hs
  | succ k ih =>
    intro e g P r hs hr
    let t := fun j : Fin k => e j.succ
    obtain ⟨h₀,h₁,h₂⟩ := hproj k e
    obtain ⟨L,R,_,hprod⟩ := hstep k e
    obtain ⟨u,v,hcart,hu,hv⟩ := hprod.cart
    have hc := L.cell
    have hd := R.cell
    rw [hu] at hc
    rw [hv] at hd
    have dim : (TH (k+1) e).t = (TH k t).t + l (e 0) := by
      rw [(TH (k+1) e).dim_eq, (TH k t).dim_eq, Fin.sum_univ_succ]
      unfold t
      abel
    have ht := ih t (cmp g (p k e)) (fun j => P j.succ) (fun j => r j.succ)
    have paste {A B C D : SchPseudofunctor.{0}} (x : A ⟶ B) (y : B ⟶ C) (z : C ⟶ D)
        {E : SchPseudofunctor.{0}} (w : D ⟶ E) :
        x ≫ (y ≫ z) ≫ w ≅ (x ≫ y) ≫ z ≫ w :=
      Bicategory.whiskerLeftIso x (α_ y z w) ≪≫ (α_ x y (z ≫ w)).symm
    have hs' := hs
    rw [h₂] at hs'
    specialize ht (bigJFixed_based_reindex hs' (paste g.left (p k e).left
      (model k t).2.1.left i₀.left) (Iso.refl _) (Category.id_comp _).symm) (by
        intro j
        have h := hr j.succ
        rw [h₁ j] at h
        exact bigJFixed_based_reindex h (paste g.left (p k e).left
          ((model k t).2.2 j).left (i (t j)).left) (Iso.refl _) (Category.id_comp _).symm)
    have hhead := hr 0
    rw [h₀] at hhead
    obtain ⟨a,ha⟩ := bigJFixed_based_tail P r
    refine bigJFixed_based_merge hQ hS H (TH k t).hD (hA (e 0)) (TH (k+1) e).hD dim
      u v hcart _ _ _ (Over.w (cmp g (TH (k+1) e).k)) ?_ ?_ a ha ht hhead
    · exact (Bicategory.associator (B := SchPseudofunctor.{0}) g.left (p k e).left (TH k t).k.left) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g.left hc ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g.left (TH (k+1) e).k.left u.left).symm
    · exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g.left hd ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g.left (TH (k+1) e).k.left v.left).symm
end HodgeAtoms.Stack
