module

public import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe w v u

open CategoryTheory MorphismProperty HomologicalComplex

set_option linter.style.haveILetI false

/-- In a Grothendieck abelian category, cell complexes built from monomorphic
quasi-isomorphisms are quasi-isomorphisms. -/
@[blueprint "cell_monoQuasiIso_le_quasiIso"]
theorem cell_monoQuasiIso_le_quasiIso
    {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
    (W : MorphismProperty (CochainComplex A ℤ))
    (hW : W ≤ monomorphisms (CochainComplex A ℤ) ⊓ quasiIso A (ComplexShape.up ℤ)) :
    (transfiniteCompositions.{w} (coproducts.{w} W).pushouts).retracts ≤
      quasiIso A (ComplexShape.up ℤ) := by
  let Q : MorphismProperty (CochainComplex A ℤ) := quasiIso A (ComplexShape.up ℤ)
  let M : MorphismProperty (CochainComplex A ℤ) :=
    monomorphisms (CochainComplex A ℤ) ⊓ Q
  haveI : IsStableUnderCoproducts.{w} Q :=
    ⟨fun J ↦ inferInstance⟩
  have hcop : coproducts.{w} W ≤ M := by
    refine le_trans (coproducts_monotone hW) (le_inf ?_ ?_)
    · exact le_trans
        (coproducts_monotone (inf_le_left : M ≤ monomorphisms (CochainComplex A ℤ)))
        (monomorphisms (CochainComplex A ℤ)).coproducts_le
    · exact le_trans (coproducts_monotone (inf_le_right : M ≤ Q)) Q.coproducts_le
  have hpush : (coproducts.{w} W).pushouts ≤ M :=
    le_trans (pushouts_monotone hcop)
      (monomorphisms (CochainComplex A ℤ) ⊓ quasiIso A (ComplexShape.up ℤ)).pushouts_le
  refine le_trans (retracts_monotone ?_) Q.retracts_le
  exact le_trans (transfiniteCompositions_monotone (le_trans hpush inf_le_right))
    (transfiniteCompositions_le Q)
