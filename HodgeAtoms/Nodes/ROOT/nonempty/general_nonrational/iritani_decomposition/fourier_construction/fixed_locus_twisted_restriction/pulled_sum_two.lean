module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_two
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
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

local notation "Tot[" B "]" => (List.ofFn B).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

/-- The derived sum of the pulled complexes has a two-term presentation
whose dual terms are the pullbacks of the ordered sums. -/
theorem bigJFixed_pulled_sum_two {D X : StackInGroupoids.{0}} (inc : StackInGroupoids.Hom D X)
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) {n : ℕ}
    (K : Fin n → CochainComplex (DifferentialStackModules X) ℤ)
    (B₁ B₀ : Fin n → StackFiniteLocallyFreeModule X)
    (h : ∀ j, Two[K j,B₁ j,B₀ j]) :
    ∃ K' : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K',stackFiniteLocallyFree_pullback inc Tot[B₁],stackFiniteLocallyFree_pullback inc Tot[B₀]] ∧
      Nonempty (DerivedCategory.Q.obj K' ≅ ⨁ fun j =>
        (dmStackDerivedPullback inc hX hD).obj (DerivedCategory.Q.obj (K j))) := by
  obtain ⟨C, hc, ⟨e⟩⟩ := bigJFixed_sum_two K B₁ B₀ h
  obtain ⟨M, hm, ⟨f⟩⟩ := bigJFixed_pull_two inc hX hD hc
  let L := dmStackDerivedPullback inc hX hD
  have : L.Additive := dmStackDerivedPullback_additive inc hX hD
  exact ⟨M, hm, ⟨f ≪≫ L.mapIso e ≪≫ L.mapBiproduct (fun j => DerivedCategory.Q.obj (K j))⟩⟩

end HodgeAtoms.Stack
