module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_rebuild_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_arm_tower
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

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


/-- A boundary given on a finite sum is a boundary on the sum in any other order. -/
theorem bigJFixed_based_sum_reindex {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {I J : Type} [Finite I] [Finite J] (e : I ≃ J) (P : J → C) {Y : C}
    (m : ∀ j, P j ⟶ Y) :
    ∃ i : ⨁ P ≅ ⨁ fun t => P (e t), biproduct.desc m = i.hom ≫ biproduct.desc fun t => m (e t) := by
  let i : (⨁ fun t => P (e t)) ≅ ⨁ P := biproduct.reindex e P
  refine ⟨i.symm,?_⟩
  rw [Iso.symm_hom,Iso.eq_inv_comp]
  apply biproduct.hom_ext'
  intro t
  simp [i]

/-- For the product theory of the arms sitting as a summand in the theory of a test product, the
domain boundary over the base of the arms is the sum of the boundaries of the components after the
first, in any order: the seed and the arms are placed among them by a given bijection. -/
theorem bigJFixed_arms_boundary {Q : StackOver S₀}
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
    ∀ (k : ℕ) (e : Fin k → Fin m) {P₁ D₁ : StackOver S₀} {hP₁ : IsDeligneMumford P₁.X}
      {hD₁ : IsAlgebraicStack D₁.X} {dp : Hom P₁ (model k e).1} {kp : Hom P₁ D₁}
      {Gp : RelativePerfectObstructionTheory kp.left hP₁ hD₁}
      (La : TheorySummand (TH k e).G Gp dp.left) (vc : Hom D₁ (TH k e).D) (_ : La.base = vc.left)
      (g : StackInGroupoids.Hom Q.X P₁.X) (q₁ : Hom Q D₁) (_ : q₁.left = g.vcomp kp.left)
      {P : Fin (k+2) → D[Q.X]} (r : ∀ j, P j ⟶ Z) (o : Fin (k+1) ≃ Fin (k+1))
      (f₀ : St Q.X ⟶ St A₀.X) (_ : f₀ ≅ (g ≫ dp.left) ≫ (model k e).2.1.left ≫ i₀.left)
      (f : ∀ j, St Q.X ⟶ St (A (e j)).X)
      (_ : ∀ j, f j ≅ (g ≫ dp.left) ≫ ((model k e).2.2 j).left ≫ (i (e j)).left),
      bigJFixed_based_domain (Q := Q) (B := A₀) hQ hS H hA₀.1 f₀ (r (o (Fin.last k)).succ) →
      (∀ j, bigJFixed_based_domain (Q := Q) (B := A (e j)) hQ hS H (hA (e j)).1
        (f j) (r (o j.castSucc).succ)) →
      bigJFixed_based_domain (Q := Q) (B := (TH k e).D) hQ hS H (TH k e).hD.1
        (q₁.left ≫ vc.left) (biproduct.desc fun j : Fin (k+1) => r j.succ) := by
  intro model hM UQ p q hproj TH hseed hstep Z k e P₁ D₁ hP₁ hD₁ dp kp Gp La vc hvc g q₁ hq P r o
    f₀ c₀ f c hs ha
  have hg : g.vcomp P₁.toBase = Q.toBase := by
    have h₁ : kp.left.vcomp D₁.toBase = P₁.toBase := Over.w kp
    have h₂ : q₁.left.vcomp D₁.toBase = Q.toBase := Over.w q₁
    rw [← h₁,← h₂,hq]
    exact (strongTrans_vcomp_assoc _ _ _).symm
  let G : Hom Q P₁ := Over.homMk g hg
  have t := bigJFixed_based_arm_tower hQ hS H B hC hB hA₀ i₀ E₀ hA i E hM UQ p q hproj TH hseed hstep
    k e (cmp G dp) (fun j => P (o j).succ) (fun j => r (o j).succ)
    (bigJFixed_based_reindex hs c₀ (Iso.refl _) (Category.id_comp _).symm)
    (fun j => bigJFixed_based_reindex (ha j) (c j) (Iso.refl _) (Category.id_comp _).symm)
  obtain ⟨a,h⟩ := bigJFixed_based_sum_reindex o (fun j => P j.succ) (fun j => r j.succ)
  refine bigJFixed_based_reindex t ?_ a h
  rw [hq,← hvc]
  exact Bicategory.associator (B := SchPseudofunctor.{0}) g dp.left (TH k e).k.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g La.cell ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) g kp.left La.base).symm

end HodgeAtoms.Stack
