module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section

open TensorProduct

/-- If `T` is formally smooth over `S` and over `R`, and faithfully flat over `S`, then
`Ω[S⁄R]` is a flat `S`-module. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.kaehler_flat_descent"]
theorem kaehler_flat_descent (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FormallySmooth S T] [Algebra.FormallySmooth R T] [Module.FaithfullyFlat S T] :
    Module.Flat S Ω[S⁄R] := by
  -- `H¹(L_{T/S}) = 0` and `Ω[T⁄S]`, `Ω[T⁄R]` are projective
  obtain ⟨hprojTS, hH1⟩ := (Algebra.formallySmooth_iff S T).mp inferInstance
  obtain ⟨hprojTR, -⟩ := (Algebra.formallySmooth_iff R T).mp inferInstance
  -- `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is injective (Jacobi–Zariski)
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T y).mp hy
    rw [Subsingleton.elim z 0, map_zero]
  -- the sequence `0 → T ⊗[S] Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0` splits
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (KaehlerDifferential.map R S T T)
    LinearMap.id (KaehlerDifferential.map_surjective R S T)
  have he := (hex.splitSurjectiveEquiv hinj ⟨l, hl⟩).property.1
  set e := (hex.splitSurjectiveEquiv hinj ⟨l, hl⟩).val
  have hproj : Module.Projective T (T ⊗[S] Ω[S⁄R]) := by
    refine Module.Projective.of_split (KaehlerDifferential.mapBaseChange R S T)
      (LinearMap.fst T _ _ ∘ₗ e.toLinearMap) ?_
    conv_lhs => rw [he]
    ext x
    simp
  exact Module.Flat.of_flat_tensorProduct S Ω[S⁄R] T
