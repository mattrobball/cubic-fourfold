module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


/-- The selected restrictions commute with projection and form the dual
normalization triangle, with nodes in forward order. -/
theorem bigJFixed_series_weight {Q : StackInGroupoids.{0}} {n : ℕ} {A : D[Q]}
    (B : Fin (n+1) → D[Q]) (Z : Fin n → D[Q])
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (h : bigJFixed_equivariant_normalization B Z x d e r b c)
    (σ : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), σ X ≫ f = f ≫ σ Y)
    (ht : ∀ X : D[Q], σ (X⟦(1 : ℤ)⟧) = (σ X)⟦(1 : ℤ)⟧')
    {F : Fin (n+1) → D[Q]} {N : Fin n → D[Q]}
    (P : ∀ i, Retract (F i) (B i)) (T : ∀ j, Retract (N j) (Z j))
    (hp : ∀ i, bigJFixed_spectral_retract (d i - σ (B i)) (P i))
    (hq : ∀ j, bigJFixed_spectral_retract (e j - σ (Z j)) (T j)) :
    ∃ (W : D[Q]) (M : Retract W A) (s : ∀ i, W ⟶ F i),
      bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] (x - σ A)) M ∧
      (∀ i, r i ≫ (P i).r = M.r ≫ s i) ∧
      Nonempty (complexDual (⨁ N) ≅ ⨁ fun j => complexDual (N (Fin.revPerm j))) ∧
      ∃ (a : complexDual (⨁ N) ⟶ ⨁ (fun i => complexDual (F i)))
        (v : complexDual W ⟶ (complexDual (⨁ N))⟦(1 : ℤ)⟧),
        Triangle.mk a (biproduct.desc (fun i => complexDualMap (s i))) v ∈ distTriang D[Q] := by
  have hw := (bigJFixed_equivariant_normalization_iff ..).1 h σ @hs ht
  obtain ⟨hc,hn⟩ := (bigJFixed_weight_normalization_iff ..).1 hw
  obtain ⟨W,M,s,δ,hM,hi,htri⟩ := hn F N P T hp hq
  refine ⟨W,M,s,hM,?_,bigJFixed_series_dual s htri⟩
  intro i
  have kill (k : ℕ) :
      (fun v : A ⟶ A => v ≫ v)^[k] (x - σ A) ≫ r i ≫ (P i).r = 0 := by
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply,← Category.assoc,hc,Category.assoc,
        ((bigJFixed_spectral_retract_iff ..).1 (hp i)).2.1,comp_zero]
    | succ k ih => rw [Function.iterate_succ_apply',Category.assoc,ih,comp_zero]
  exact (bigJFixed_spectral_factor hM (kill n)).trans (by
    rw [← Category.assoc M.i,hi,Category.assoc,Retract.retract,Category.comp_id])

end HodgeAtoms.Stack
