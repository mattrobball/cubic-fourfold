module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.finrank_cohomologyOverField_eq_finrank_cohomology
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Basic
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- On a proper scheme of dimension at most two over a field, the alternating sum over all degrees
of the dimensions of the cohomology groups of a sheaf of modules is its Euler characteristic
truncated below degree three. -/
theorem finsum_cohomologyOverField_eq_eulerCharBelow_three {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (M : X.Modules) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
      (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M n) : ℤ)) =
      Scheme.Modules.eulerCharBelow k X M 3 := by
  rw [Scheme.Modules.eulerCharBelow_def, finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [finrank_cohomologyOverField_eq_finrank_cohomology M i]
  · intro n hn
    by_contra hmem
    have h2 : 2 < n := by
      by_contra hle
      exact hmem (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
    have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le
      k (X ↘ Spec (.of k)) M hdim h2
    have : Subsingleton
        (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M n) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    apply hn
    dsimp only
    rw [Module.finrank_zero_of_subsingleton]
    simp

/-- Raising one exponent of a twist by one tensors the twist by the corresponding module. -/
theorem nonempty_twistedSheaf_update_iso {X : Scheme.{u}} {r : ℕ} (F : X.Modules)
    (P : Fin r → X.Modules)
    [∀ i, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property (P i)] (e : Fin r → ℤ) (i : Fin r) :
    Nonempty (Stacks.AlgebraicGeometry.twistedSheaf F P (Function.update e i (e i + 1)) ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf
        (Stacks.AlgebraicGeometry.twistedSheaf F P e) (P i)) := by
  have hbridge : ∀ A B : X.Modules, Nonempty
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          X.ringCatSheaf.property⟩).obj A).obj B ≅
        TauCeti.SheafOfModules.tensorProduct X.sheaf A B)) := by
    intro A B
    refine ⟨?_⟩
    exact (eqToIso (by
      change (Stacks.SheafOfModules.Tensor.sheafification _).obj
        (Stacks.PresheafOfModules.tensorObj A.val B.val) = _
      rw [Stacks.SheafOfModules.Tensor.sheafification_def]
      rfl)) ≪≫ (TauCeti.SheafOfModules.tensorProductIso X.sheaf A B).symm
  exact ⟨Stacks.AlgebraicGeometry.twistedSheafUpdateIso F P e i ≪≫ (hbridge _ _).some⟩

/-- On a proper scheme of dimension at most two over a field, the self-intersection number of an
invertible sheaf `L`, defined by Euler characteristics, is the numerical intersection number of the
dual of `L` with itself on the whole scheme. -/
theorem intersectionNumber_self_eq_numerical_dual {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property L.dual.obj] :
    TauCeti.AlgebraicGeometry.Chow.intersectionNumber k X L L =
      Stacks.AlgebraicGeometry.intersectionNumber k (X ↘ Spec (.of k)) (𝟙 X) 2 hdim
        (fun _ : Fin 2 => L.dual.obj) := by
  let P : X.Modules := (Scheme.Modules.pullback (𝟙 X)).obj L.dual.obj
  let p : P ≅ L.dual.obj := (Scheme.Modules.pullbackId X).app L.dual.obj
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hOU : Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ≅ U) :=
    ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj X) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf⟩
  have hInvP : ∀ j : Fin 2, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property ((fun _ : Fin 2 => P) j) := fun _ => inferInstance
  let T (e : Fin 2 → ℤ) : X.Modules :=
    Stacks.AlgebraicGeometry.twistedSheaf U (fun _ : Fin 2 => P) e
  let χ (M : X.Modules) : ℤ := Scheme.Modules.eulerCharBelow k X M 3
  have hχ : ∀ {M N : X.Modules}, Nonempty (M ≅ N) → χ M = χ N := fun h =>
    Scheme.Modules.eulerCharBelow_congr k h.some 3
  have h0 : Nonempty (T 0 ≅ U) := ⟨Stacks.AlgebraicGeometry.twistedSheafZeroIso U _⟩
  have hUP : Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf U P ≅ P) :=
    ⟨TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
        (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm ≪≫
      TauCeti.SheafOfModules.tensorProductFreePUnitIsoLeft X.sheaf P⟩
  have h1 : ∀ i : Fin 2, Nonempty (T (Function.update 0 i 1) ≅ P) := by
    intro i
    obtain ⟨a⟩ := nonempty_twistedSheaf_update_iso U (fun _ : Fin 2 => P) 0 i
    have he : Function.update (0 : Fin 2 → ℤ) i 1 =
        Function.update (0 : Fin 2 → ℤ) i ((0 : Fin 2 → ℤ) i + 1) := by simp
    exact ⟨eqToIso (congrArg T he) ≪≫ a ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf h0.some ≪≫ hUP.some⟩
  have h2 : Nonempty (T 1 ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf P P) := by
    obtain ⟨a⟩ := nonempty_twistedSheaf_update_iso U (fun _ : Fin 2 => P)
      (Function.update 0 0 1) 1
    have he : (1 : Fin 2 → ℤ) = Function.update (Function.update (0 : Fin 2 → ℤ) 0 1) 1
        ((Function.update (0 : Fin 2 → ℤ) 0 1) 1 + 1) := by
      funext i
      fin_cases i <;> simp
    exact ⟨eqToIso (congrArg T he) ≪≫ a ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (h1 0).some⟩
  have hPP : Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf P P ≅
      (L.dual.tensorProduct L.dual).obj) :=
    ⟨TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf p ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf p ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L.dual L.dual).symm⟩
  have hterm : ∀ S : Finset (Fin 2),
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
        (Stacks.AlgebraicGeometry.cohomologyOverField k (𝟙 X ≫ X ↘ Spec (.of k))
          (T fun j => if j ∈ S then 1 else 0) n) : ℤ)) =
        χ (T fun j => if j ∈ S then 1 else 0) := by
    intro S
    rw [Category.id_comp]
    exact finsum_cohomologyOverField_eq_eulerCharBelow_three hdim _
  have hsum : Stacks.AlgebraicGeometry.intersectionNumber k (X ↘ Spec (.of k)) (𝟙 X) 2 hdim
        (fun _ : Fin 2 => L.dual.obj) =
      ∑ S : Finset (Fin 2), (-1 : ℤ) ^ (2 - S.card) * χ (T fun j => if j ∈ S then 1 else 0) := by
    rw [Stacks.AlgebraicGeometry.intersectionNumber_eq_sum_eulerCharacteristic]
    refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
    rw [Stacks.AlgebraicGeometry.eulerCharacteristic_eq_finsum]
    exact hterm S
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have e0 : (fun j : Fin 2 => if j ∈ (∅ : Finset (Fin 2)) then (1 : ℤ) else 0) = 0 := by
    funext i; simp
  have e1 : ∀ i : Fin 2, (fun j : Fin 2 => if j ∈ ({i} : Finset (Fin 2)) then (1 : ℤ) else 0) =
      Function.update (0 : Fin 2 → ℤ) i 1 := by
    intro i; funext j; by_cases h : j = i <;> simp [h]
  have e2 : (fun j : Fin 2 => if j ∈ ({0, 1} : Finset (Fin 2)) then (1 : ℤ) else 0) = 1 := by
    funext j; fin_cases j <;> simp
  rw [hsum, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, e0, e1 0, e1 1, e2,
    hχ h0, hχ (h1 0), hχ (h1 1), hχ h2, hχ hPP, hχ ⟨p⟩, ← hχ hOU,
    TauCeti.AlgebraicGeometry.Chow.intersectionNumber_def]
  have c0 : (∅ : Finset (Fin 2)).card = 0 := rfl
  have c1 : ∀ i : Fin 2, ({i} : Finset (Fin 2)).card = 1 := fun i => Finset.card_singleton i
  have c2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [c0, c1 0, c1 1, c2]
  simp only [χ]
  ring

end HodgeAtoms
