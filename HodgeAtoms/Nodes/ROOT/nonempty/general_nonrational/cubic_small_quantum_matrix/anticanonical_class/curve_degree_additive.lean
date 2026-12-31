module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.pullback_tensor_power
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.curve_degree_tensor_additivity
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory

/-- Let C be a curve over ℂ (integral, proper, of dimension one). Euler-characteristic degree is invariant under isomorphism and additive under tensor product for invertible O_C-modules. For every ℂ-scheme Y, morphism j : C → Y, integer n ≥ 1, and invertible O_Y-modules L,L prime with L ≅ (L prime) tensor power n, deg_C(j star L) equals n times deg_C(j star L prime). -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive»
    (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ] :
    ((∀ (M N M' : TauCeti.AlgebraicGeometry.InvertibleSheaf C),
        (Nonempty (M.obj ≅ M'.obj) →
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M =
            TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M') ∧
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct M N) =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M +
            TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ N)) ∧
      (∀ (Y : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
          (j : CategoryTheory.Over.mk (C ↘ AlgebraicGeometry.Spec (.of ℂ)) ⟶ Y)
          (n : ℕ) (hn : 1 ≤ n) (L L' : Y.left.Modules)
          (hL : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L)
          (hL' : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L')
          (hIso : L ≅ Nat.rec (motive := fun _ => Y.left.Modules) L'
            (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.left.sheaf P L') (n - 1)),
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ⟨(AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L,
              @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
                C Y.left j.left L hL⟩ =
          (n : ℤ) * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ⟨(AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L',
              @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
                C Y.left j.left L' hL'⟩) := by
  have hTensor (M N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct M N) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M +
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ N := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit]
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.curve_degree_tensor_additivity.eulerChar_tensorProduct_sub_unit C M N
  constructor
  · intro M N M'
    constructor
    · intro hIso
      rcases hIso with ⟨e⟩
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr
        (k := ℂ) e
    · exact hTensor M N
  · intro Y j n hn L L' hL hL' hIso
    rcases HodgeAtoms.pullback_tensor_power j.left n hn L L' hL hL' hIso with
      ⟨hPullL, hPullL', hPullIso⟩
    let M' : TauCeti.AlgebraicGeometry.InvertibleSheaf C :=
      ⟨(AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L', hPullL'⟩
    let Q : ℕ → TauCeti.AlgebraicGeometry.InvertibleSheaf C :=
      Nat.rec M' (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P M')
    have hQ (k : ℕ) : Nonempty
        ((Q k).obj ≅ Nat.rec (motive := fun _ => C.Modules)
          ((AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L')
          (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P
            ((AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L')) k) := by
      induction k with
      | zero => exact ⟨CategoryTheory.Iso.refl _⟩
      | succ k ih =>
          change Nonempty
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct (Q k) M').obj ≅
              TauCeti.SheafOfModules.tensorProduct C.sheaf
                (Nat.rec ((AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L')
                  (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P
                    ((AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L')) k)
                ((AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L'))
          rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj]
          exact ⟨TauCeti.SheafOfModules.tensorProductCongrLeft C.sheaf
            (N := M'.obj) ih.some⟩
    have hpow (k : ℕ) :
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (Q k) =
          ((k + 1 : ℕ) : ℤ) *
            TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M' := by
      induction k with
      | zero => simp [Q]
      | succ k ih =>
          rw [show Q (k + 1) =
            TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct (Q k) M' by rfl]
          rw [hTensor, ih]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
    have hDegreeIso :
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ⟨(AlgebraicGeometry.Scheme.Modules.pullback j.left).obj L, hPullL⟩ =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (Q (n - 1)) := by
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr
        (k := ℂ) (hPullIso.some ≪≫ (hQ (n - 1)).some.symm)
    have hn' : n - 1 + 1 = n := by omega
    rw [hDegreeIso, hpow, hn']
    congr 1

end
