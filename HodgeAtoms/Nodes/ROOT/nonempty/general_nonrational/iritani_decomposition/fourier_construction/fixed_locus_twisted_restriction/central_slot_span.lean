module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_slot_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_chern_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
/-- Chern adjunction on a family of generators gives Euler adjunction on its span. -/
theorem bigJFixed_central_slot_span (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (hf : coeff z = LaurentPolynomial.T 1)
    {W : Finset ℤ} (hw : 0 ∉ W)
    {R A : Type} [Ring R] [Ring A] [Algebra ℂ R]
    (f : R →+* A) (g : A →+* OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ)
    (r : W → ℕ) (c : W → ℕ → R) (l : List W) :
    let X := trivialEquivariantDMStack G hG 1
    let test := fun x => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff x)
    let E := fun j : W => ∑ i ∈ Finset.range (r j + 1),
      Polynomial.C ((j.val : ℂ) ^ (r j-i) • c j i) * Polynomial.X ^ (r j-i)
    ∀ (B : W → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
      (s : Set (LocalizedEquivariantChow X)),
      let D := Submodule.span Λ s
      let op := localizedEquivariantChowCap X
        (l.map fun j => characterWeightEulerFactor X (B j) (r j) (j.val • χ)).prod
      (∀ j i, i ≤ r j → ∀ x ∈ s, localizedEquivariantChernCap X (B j) i x ∈ s ∧
        ∀ w : Polynomial A, test (localizedEquivariantChernCap X (B j) i x) (w.map g) =
          test x ((w * Polynomial.C (f (c j i))).map g)) →
      ∀ x ∈ D, op x ∈ D ∧ ∀ w : Polynomial A, test (op x) (w.map g) =
        test x ((w * (l.map E).prod.map f).map g) := by
  intro X test E B s D op h
  have add (x y : LocalizedEquivariantChow X) (w : Polynomial A) :
      test (x+y) (w.map g) = test x (w.map g) + test y (w.map g) := by
    obtain ⟨P,hP⟩ := bigJFixed_component_linear _ (w.map g)
    unfold test
    rw [← hP, ← hP, ← hP, map_add, map_add]
  let ev : LocalizedEquivariantChow X →+ Polynomial A →+ Laur :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun w : Polynomial A => test x (w.map g))
      (fun a b => by
        rw [Polynomial.map_add]
        exact (bigJFixed_component_polynomial _ _).1 _ _))
      (fun x y => AddMonoidHom.ext (add x y))
  have hs (a : Λ) (x : LocalizedEquivariantChow X) (w : Polynomial A) :
      ev (a • x) w = coeff a * ev x w := by
    obtain ⟨P,hP⟩ := bigJFixed_component_linear _ (w.map g)
    change test _ _ = _ * test _ _
    unfold test
    rw [← hP, ← hP, localizedTrivialActionBettiCycleClass_smul, map_smul, smul_eq_mul]
  have hx (x : LocalizedEquivariantChow X) (w : Polynomial A) :
      ev x (w * Polynomial.X) = LaurentPolynomial.T 1 * ev x w := by
    change test x ((w * Polynomial.X).map g) = _ * test x (w.map g)
    rw [Polynomial.map_mul, Polynomial.map_X, ← Polynomial.X_mul]
    have hh := (bigJFixed_component_polynomial _ (localizedTrivialActionBettiCycleClass 1 G hG
      hproper π hc coeff x)).2 Polynomial.X (w.map g)
    simpa only [Polynomial.map_X, Polynomial.toLaurent_X] using hh
  refine bigJFixed_central_slot_cap f X χ z hz coeff hf hw B r c D ev hs hx ?_ l
  intro j i hi x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hm,ht⟩ := h j i hi y hy
    exact ⟨Submodule.subset_span hm,ht⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    refine ⟨D.add_mem hx.1 hy.1,fun w => ?_⟩
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx.2, hy.2]
  | smul a x _ hx =>
    rw [map_smul]
    refine ⟨D.smul_mem _ hx.1,fun w => ?_⟩
    rw [hs, hs, hx.2]

end HodgeAtoms
