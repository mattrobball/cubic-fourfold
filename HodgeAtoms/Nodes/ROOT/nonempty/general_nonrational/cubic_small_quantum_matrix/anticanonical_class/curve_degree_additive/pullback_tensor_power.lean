module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor

public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.pullback_tensor_power"]
theorem pullback_tensor_power
    {C Y : AlgebraicGeometry.Scheme} (j : C ⟶ Y) (n : ℕ) (hn : 1 ≤ n)
    (L L' : Y.Modules)
    (hL : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L)
    (hL' : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L')
    (hIso : L ≅ Nat.rec (motive := fun _ => Y.Modules) L'
      (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') (n - 1)) :
    TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
        ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L) ∧
      TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
        ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L') ∧
    Nonempty
        (((AlgebraicGeometry.Scheme.Modules.pullback j).obj L) ≅
          Nat.rec (motive := fun _ => C.Modules)
            ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L')
            (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P
              ((AlgebraicGeometry.Scheme.Modules.pullback j).obj L')) (n - 1)) := by
  let F := AlgebraicGeometry.Scheme.Modules.pullback j
  have hPullL : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) (F.obj L) :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C Y j L hL
  have hPullL' : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) (F.obj L') :=
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C Y j L' hL'
  have hpow (k : ℕ) :
      Nonempty
        (F.obj (Nat.rec (motive := fun _ => Y.Modules) L'
          (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') k) ≅
          Nat.rec (motive := fun _ => C.Modules) (F.obj L')
            (fun _ P => TauCeti.SheafOfModules.tensorProduct C.sheaf P (F.obj L')) k) := by
    induction k with
    | zero => exact ⟨CategoryTheory.Iso.refl _⟩
    | succ k ih =>
        obtain ⟨θ, _⟩ :=
          «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
            j
            (Nat.rec (motive := fun _ => Y.Modules) L'
              (fun _ P => TauCeti.SheafOfModules.tensorProduct Y.sheaf P L') k) L'
        exact ⟨θ ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft C.sheaf ih.some⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)) with ⟨k, rfl⟩
  refine ⟨hPullL, hPullL', ?_⟩
  exact ⟨(F.mapIso hIso) ≪≫ (hpow k).some⟩

end HodgeAtoms
