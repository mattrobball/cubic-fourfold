module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles_product

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom

variable {q : ℕ}
    {B : Fin (q+1) → StackOver SC} (hJ : ∀ j, IsSeparatedDMFiniteType (B j))
    {A : Fin (q+1) → StackOver SC} {dA : Fin (q+1) → ℤ}
    (smooth : ∀ j, SmoothAlgebraicStackOfDimension (A j) (dA j))
    (maps : ∀ j, Hom (B j) (A j))
    (O : ∀ j, RelativePerfectObstructionTheory (maps j).left (hJ j).1 (smooth j).1)
    {s₁ s₀ : Fin (q+1) → ℕ}
    {X : StackOver SC} {hX : IsSeparatedDMFiniteType X}
    {pr₀ : Hom X (B (Fin.last q))} {prA : ∀ j : Fin q, Hom X (B j.castSucc)}
    {cyc : Σ d : ℤ, rationalChowGroup X.X d}
    (th₀ : BigJProductTheory (hJ (Fin.last q)) (fun j : Fin q => hJ j.castSucc)
      (i₀ := maps (Fin.last q)) (smooth (Fin.last q)) (O (Fin.last q))
      (i := fun j => maps j.castSucc) (fun j => smooth j.castSucc) (fun j => O j.castSucc)
      (s₁ (Fin.last q)) (s₀ (Fin.last q)) (fun j => s₁ j.castSucc) (fun j => s₀ j.castSucc)
      hX pr₀ prA cyc)
    (hth : BigJProductArms th₀)

    {U : StackOver SC} (hU : IsDeligneMumford U.X) (hS : IsAlgebraicStack (schemeStack SC))
    (H : RelativeDmCotangentPresentation U.toBase)
    {P Dp : StackOver SC} {hP : IsDeligneMumford P.X} {hDp : IsAlgebraicStack Dp.X}
    (x : Hom P X) (kp : Hom P Dp) {Gp : RelativePerfectObstructionTheory kp.left hP hDp}
    (La : TheorySummand th₀.G Gp x.left) (vc : Hom Dp th₀.D) (hvc : La.base = vc.left)
    (g : StackInGroupoids.Hom U.X P.X) (kq : Hom U Dp) (hk : kq.left = g.vcomp kp.left)
    (wa : ∀ j, Hom U (B j))
    (cA : ∀ j, Nonempty ((g ≫ x.left ≫ (Fin.lastCases (motive := fun j => Hom X (B j)) pr₀ prA j).left :
      St U.X ⟶ St (B j).X) ≅ (wa j).left))

variable {Pa : Fin (q+1) → D[U.X]}
    (ma : ∀ j : Fin (q+1), Pa j ⟶ (H.cotangentObject hU hS)⟦(1 : ℤ)⟧)

include hth hvc hk cA in
/-- Along the evaluation map to the product, the boundary for the product of the
prestable bases is obtained from the individual boundaries in reverse arm order. -/
theorem bigJFixed_class_boundary
    (dom : ∀ j : Fin (q+1), bigJFixed_based_domain (Q := U) (B := A j) hU hS H (smooth j).1
      ((wa j).left ≫ (maps j).left) (P := Pa j) (ma j)) :
    bigJFixed_based_domain (Q := U) (B := th₀.D) hU hS H th₀.hD.1
      (kq.left ≫ vc.left) (biproduct.desc fun j : Fin (q+1) => ma (Fin.revPerm j)) := by
  let : Abelian (DifferentialStackModules U.X) := inferInstance
  let Z := (H.cotangentObject hU hS)⟦(1 : ℤ)⟧
  let T : Fin (q+2) → D[U.X] := Fin.cons (α := fun _ => D[U.X]) (Pa 0) fun j => Pa (Fin.revPerm j)
  let r : ∀ j : Fin (q+2), T j ⟶ Z :=
    Fin.cons (α := fun i => T i ⟶ Z) (ma 0) fun j => ma (Fin.revPerm j)
  have rev (j : Fin (q+1)) : bigJFixed_based_domain (Q := U) (B := A j) hU hS H (smooth j).1
      ((wa j).left ≫ (maps j).left) (ma (Fin.revPerm (Fin.revPerm j))) := by
    have e : Fin.revPerm (Fin.revPerm j) = j := Equiv.symm_apply_apply Fin.revPerm j
    rw [e]
    exact dom j
  have cell (j : Fin (q+1)) (p : Hom X (B j))
      (hp : Fin.lastCases (motive := fun j => Hom X (B j)) pr₀ prA j = p) :
      Nonempty (((wa j).left ≫ (maps j).left : St U.X ⟶ St (A j).X) ≅
        (g ≫ x.left) ≫ p.left ≫ (maps j).left) := by
    have h := cA j
    rw [hp] at h
    refine h.elim fun c => ⟨?_⟩
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (c.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) g x.left p.left).symm)
      (maps j).left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) (g ≫ x.left) p.left (maps j).left
  classical
  exact hth.boundary (Q := U) hU hS H (dp := x) (kp := kp) La vc hvc g kq hk
    (P := T) r Fin.revPerm ((wa (Fin.last q)).left ≫ (maps (Fin.last q)).left)
    (cell (Fin.last q) pr₀ Fin.lastCases_last).some
    (fun j => (wa j.castSucc).left ≫ (maps j.castSucc).left)
    (fun j => (cell j.castSucc (prA j) (Fin.lastCases_castSucc j)).some)
    (rev (Fin.last q)) (fun j => rev j.castSucc)

end HodgeAtoms.Stack
