module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_last
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "SumB" => stackFiniteLocallyFree_biprod
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ZeroObject
local notation "Idx" => (Fin 1 →₀ ℤ)

/-- Put the central summand last in the ordered sum on each nonzero
weight. The dual terms are the actual two bundles pulled from the tower. -/
theorem bigJFixed_tower_two {D Z X Y : StackInGroupoids.{0}} {m : ℕ}
    (inc : StackInGroupoids.Hom D Z) (p : StackInGroupoids.Hom Z X) (q : StackInGroupoids.Hom Z Y)
    (A B : Idx → StackFiniteLocallyFreeModule X) (U V : Idx → StackFiniteLocallyFreeModule Y)
    (R : Idx → Fin m → DerivedCategory (DifferentialStackModules D))
    (T : Idx → DerivedCategory (DifferentialStackModules D))
    (h : ∀ i : Idx, i ≠ 0 → ∃ K : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K,PB (inc.vcomp p) (A i),PB (inc.vcomp p) (B i)] ∧ Nonempty (DerivedCategory.Q.obj K ≅ ⨁ R i))
    (g : ∀ i : Idx, ∃ L : CochainComplex (DifferentialStackModules D) ℤ,
      Two[L,PB (inc.vcomp q) (U i),PB (inc.vcomp q) (V i)] ∧ Nonempty (DerivedCategory.Q.obj L ≅ T i)) :
    let M := DifferentialStackModules D
    let P := fun i => Fin.lastCases (motive := fun _ => DerivedCategory M) (T i) (R i)
    let W₁ := fun i => SumB (PB p (A i)) (PB q (U i))
    let W₀ := fun i => SumB (PB p (B i)) (PB q (V i))
    ∃ K : Idx → CochainComplex M ℤ,
      (∀ i ≠ 0, Two[K i,PB inc (W₁ i),PB inc (W₀ i)]) ∧
      (∀ i ≠ 0, Nonempty (DerivedCategory.Q.obj (K i) ≅ ⨁ P i)) := by
  classical
  intro M P W₁ W₀
  have step (i : Idx) : ∃ C : CochainComplex M ℤ,
      (i ≠ 0 → Two[C,PB inc (W₁ i),PB inc (W₀ i)]) ∧
      (i ≠ 0 → Nonempty (DerivedCategory.Q.obj C ≅ ⨁ P i)) := by
    by_cases hi : i = 0
    · exact ⟨0, fun h => (h hi).elim, fun h => (h hi).elim⟩
    obtain ⟨K,hK,⟨a⟩⟩ := h i hi
    obtain ⟨L,hL,⟨b⟩⟩ := g i
    obtain ⟨C,hC,⟨e⟩⟩ := bigJFixed_binary_two inc p q (A i) (B i) (U i) (V i) hK hL
    obtain ⟨w,_⟩ := bigJFixed_biproduct_last (P i)
    have left : (fun j : Fin m => P i j.castSucc) = R i := by
      funext j
      simp [P]
    have right : P i (Fin.last m) = T i := by simp [P]
    rw [left,right] at w
    exact ⟨C,fun _ => hC,fun _ => ⟨e ≪≫ biprod.mapIso a b ≪≫ w⟩⟩
  choose K hK e using step
  exact ⟨K,hK,e⟩

end HodgeAtoms.Stack
