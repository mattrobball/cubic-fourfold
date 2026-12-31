module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.coherent_cohomology_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
public import Mathlib.Analysis.Complex.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

public section

open AlgebraicGeometry CategoryTheory


@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive.curve_degree_laws"]
theorem curveDegreeLaws (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] :
    let χ (F : C.Modules) : ℤ :=
      ∑' j : ℕ,
        (-1 : ℤ) ^ j *
          (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) : ℤ)
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L =
        χ L.obj - χ (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj) ∧
    (∀ (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      Nonempty (L.obj ≅ L'.obj) →
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L') ∧
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L +
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C) (a : ℕ),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
            (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) a) =
        (a : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
      Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
          (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) 0 =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C) ∧
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C) = 0 := by
  let cOver : C.Over (Spec (.of ℂ)) := inferInstance
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
  · have hcoh : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf C,
        (SheafOfModules.IsCoherent L.obj) := by
      intro L
      have hft : LocallyOfFiniteType (C ↘ AlgebraicGeometry.Spec (.of ℂ)) := inferInstance
      have : IsLocallyNoetherian C :=
        LocallyOfFiniteType.isLocallyNoetherian (C ↘ AlgebraicGeometry.Spec (.of ℂ))
      have : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L.obj :=
        L.property
      let F : SheafOfModules C.ringCatSheaf := L.obj
      have : L.obj.IsLocallyFree := inferInstanceAs F.IsLocallyFree
      have : L.obj.IsFiniteType := inferInstanceAs F.IsFiniteType
      exact HodgeAtoms.qc_finite_type_is_coherent_module L.obj
    have key : ∀ F : C.Modules, (SheafOfModules.IsCoherent F) →
        (∑' j : ℕ, (-1 : ℤ) ^ j *
            (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) : ℤ)) =
          AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℂ C F 2 := by
      intro F hF
      obtain ⟨_hfin, hvan⟩ :=
        HodgeAtoms.integral_projective_curve_coherent_cohomology_finite C F hF
      have hterm : ∀ j : ℕ, j ∉ Finset.range 2 →
          (-1 : ℤ) ^ j *
            (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) : ℤ) = 0 := by
        intro j hj
        have hj2 : 1 < j := by
          simp only [Finset.mem_range, not_lt] at hj
          omega
        have : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) :=
          hvan j hj2
        rw [Module.finrank_zero_of_subsingleton]
        simp
      rw [tsum_eq_sum hterm, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_two,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp
      ring
    intro L
    show TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L =
      (∑' j : ℕ, (-1 : ℤ) ^ j *
          (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L.obj j) : ℤ)) -
        (∑' j : ℕ, (-1 : ℤ) ^ j *
          (Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj j) : ℤ))
    rw [key L.obj (hcoh L), key _ (hcoh _)]
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_def ℂ L
  · intro L L' hIso
    exact @TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ inferInstance
      C cOver L L' hIso.some
  · intro L M
    exact («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive» C).1 L M L |>.2
  · intro L a
    induction a with
    | zero =>
        change TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C) =
          (0 : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L
        rw [@TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_trivial ℂ inferInstance
          C cOver]
        norm_num
    | succ a ih =>
        have hadd :=
          («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive» C).1
            (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
              (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) a)
            L
            (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
              (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) a)
        calc
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
              (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
                (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) (a + 1)) =
              TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                  (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
                    (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
                      (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) a) L) := rfl
          _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
                (Nat.rec (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C)
                  (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L) a) +
              TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := hadd.2
          _ = (a : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L +
              TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := by rw [ih]
          _ = ((a + 1 : ℕ) : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L := by
            rw [Nat.cast_succ]
            ring
  · intro L
    rfl
  · exact @TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_trivial ℂ inferInstance
      C cOver
