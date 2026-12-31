module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_domain.api
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Transport a domain along isomorphisms of the test map and the domain. -/
theorem bigJFixed_based_reindex {Q B : StackOver S₀}
    {hQ : IsDeligneMumford Q.X} {hS : IsAlgebraicStack (schemeStack S₀)}
    {H : RelativeDmCotangentPresentation Q.toBase} {hB : IsAlgebraicStack B.X}
    {p q : St Q.X ⟶ St B.X} {P R : D[Q.X]}
    {m : P ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    {n : R ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    (h : bigJFixed_based_domain (Q := Q) (B := B) hQ hS H hB p m)
    (e : p ≅ q) (i : R ≅ P) (hi : n = i.hom ≫ m) :
    bigJFixed_based_domain (Q := Q) (B := B) hQ hS H hB q n := by
  obtain ⟨p',a,L,F,T,j,d,hF,hm⟩ := (bigJFixed_based_domain_iff ..).mp h
  refine (bigJFixed_based_domain_iff ..).mpr ⟨p',a ≪≫ e,L,F,T,i ≪≫ j,d,hF,?_⟩
  rw [hi,hm,Iso.trans_hom,Category.assoc]

/-- The boundary on a singleton sum is the single boundary. -/
theorem bigJFixed_based_single {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (P : Fin 1 → C) {Y : C} (m : ∀ i, P i ⟶ Y) :
    ∃ e : ⨁ P ≅ P 0, biproduct.desc m = e.hom ≫ m 0 := by
  have h : biproduct.π P 0 ≫ biproduct.ι P 0 = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro j
    rw [Subsingleton.elim j 0]
    simp
  refine ⟨⟨biproduct.π P 0,biproduct.ι P 0,h,by simp⟩,?_⟩
  apply biproduct.hom_ext'
  intro j
  rw [Subsingleton.elim j 0]
  simp

/-- Split off the first arm on the right, preserving the boundary. -/
theorem bigJFixed_based_tail {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {n : ℕ} (P : Fin (n+1) → C)
    {Y : C} (m : ∀ i, P i ⟶ Y) :
    ∃ e : ⨁ P ≅ (⨁ fun j : Fin n => P j.succ) ⊞ P 0,
      biproduct.desc m = e.hom ≫ biprod.desc (biproduct.desc fun j => m j.succ) (m 0) := by
  refine ⟨Stacks.CategoryTheory.Limits.biproductFinSuccIso n P ≪≫ biprod.braiding _ _,?_⟩
  apply biproduct.hom_ext'
  intro j
  induction j using Fin.cases with
  | zero => simp [Stacks.CategoryTheory.Limits.biproductFinSuccIso]
  | succ j => simp [Stacks.CategoryTheory.Limits.biproductFinSuccIso]
end HodgeAtoms.Stack
