module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Density of a generated subalgebra transports along an identification of complex algebras
with topologies and generators. -/
private theorem dense_transport {X : AlgCat.{0} ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    {Y C K : Type} (τA : TopologicalSpace X) (τ : TopologicalSpace T)
    (h : X = AlgCat.of ℂ T) (hτ : HEq τ τA)
    (s : Y → T) (s0 : Y → X) (hs : HEq s s0) (z : T) (z0 : X) (hz : HEq z z0)
    (Q : C → T) (Q0 : C → X) (hQ : HEq Q Q0) (b : K → T) (b0 : K → X) (hb : HEq b b0)
    (hd : @Dense X τA (Algebra.adjoin ℂ (Set.range s0 ∪ ({z0} ∪ (Set.range Q0 ∪ Set.range b0))) : Set X)) :
    @Dense T τ (Algebra.adjoin ℂ (Set.range s ∪ ({z} ∪ (Set.range Q ∪ Set.range b))) : Set T) := by
  subst h
  cases eq_of_heq hτ
  cases eq_of_heq hs
  cases eq_of_heq hz
  cases eq_of_heq hQ
  cases eq_of_heq hb
  exact hd

@[blueprint "HodgeAtoms.bulkFreeSubstitutionActualDenseOfCanonical"]
theorem bulkFreeSubstitutionActualDenseOfCanonical
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {τ : TopologicalSpace T}
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data))
    (hdense : @Dense
      (degreewiseBulkCoordinateCompletion data.quotData)
      (degreewiseCompletionTopology data.quotData)
      (Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar degA laur C degC wt d data) ∪
          ({(laurentConeBulkGenerators degA laur C degC wt d data).1} ∪
            (Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 ∪
              Set.range (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2))) :
        Set (degreewiseBulkCoordinateCompletion data.quotData))) :
    letI : TopologicalSpace T := τ
    Dense (Algebra.adjoin ℂ
      (Set.range s ∪ ({z} ∪ (Set.range Q ∪ Set.range b))) : Set T) :=
  by
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := hcoords
    exact dense_transport (X := degreewiseBulkCoordinateCompletion data.quotData)
      (degreewiseCompletionTopology data.quotData) τ h1 h2
      s (laurentConeBulkScalar degA laur C degC wt d data) hscalar
      z (laurentConeBulkGenerators degA laur C degC wt d data).1 h3
      Q (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 h5
      b (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 h6 hdense

end HodgeAtoms
