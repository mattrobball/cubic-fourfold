module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_end
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.unit_action_shift

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- At the specified scalar the component restrictions and node differences induce a distinguished triangle on the given spectral retracts. -/
theorem bigJFixed_equivariant_end {Q : StackInGroupoids.{0}} {n : ℕ} {A : D[Q]} {B : Fin (n+1) → D[Q]} {Z : Fin n → D[Q]}
    {x : A ⟶ A} {d : ∀ i, B i ⟶ B i} {e : ∀ j, Z j ⟶ Z j}
    {r : ∀ i, A ⟶ B i} {b : ∀ j, B 0 ⟶ Z j} {c : ∀ j, B j.succ ⟶ Z j}
    (h : bigJFixed_equivariant_normalization B Z x d e r b c)
    {U : D[Q]} {F : Fin (n+1) → D[Q]} {N : Fin n → D[Q]}
    (L : Retract U A) (P : ∀ i, Retract (F i) (B i)) (R : ∀ j, Retract (N j) (Z j))
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)))
    (hL : bigJFixed_spectral_retract (x - derivedUnitAction (Z := Q) σ A) L)
    (hP : ∀ i, bigJFixed_spectral_retract (d i - derivedUnitAction (Z := Q) σ (B i)) (P i))
    (hQ : ∀ j, bigJFixed_spectral_retract (e j - derivedUnitAction (Z := Q) σ (Z j)) (R j)) :
    ∃ δ : (⨁ N) ⟶ U⟦(1 : ℤ)⟧,
      Triangle.mk (biproduct.lift fun i => L.i ≫ r i ≫ (P i).r)
        (biproduct.lift fun j =>
          biproduct.π F 0 ≫ (P 0).i ≫ b j ≫ (R j).r -
          biproduct.π F j.succ ≫ (P j.succ).i ≫ c j ≫ (R j).r) δ ∈ distTriang D[Q] := by
  have hσ := (bigJFixed_equivariant_normalization_iff ..).mp h (derivedUnitAction (Z := Q) σ)
    (fun f => derivedUnitAction_naturality f) (fun X => derivedUnitAction_shift σ X 1)
  exact bigJFixed_weight_end hσ L P R hL hP hQ

end HodgeAtoms.Stack
