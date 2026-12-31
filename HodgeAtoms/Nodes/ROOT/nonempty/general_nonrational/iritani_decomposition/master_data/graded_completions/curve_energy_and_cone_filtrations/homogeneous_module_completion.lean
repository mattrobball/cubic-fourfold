module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

open CategoryTheory
open scoped DirectSum

/-!
PRE6102 candidate for the homogeneous module-completion component only.

For a graded module `G w` and a descending filtration `F n` on the ambient module,
the tower at degree `w` has stages `G w ⧸ ((F n).comap (G w).subtype)`.  Its
transition arrows are the native quotient maps induced by the identity on `G w`.
The returned object is the finite-support direct sum of the native `ModuleCat`
categorical limits of those towers.  This file asserts no ring, algebra, topology,
Koszul, actual-M_W, or parent-assembly structure.
-/

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

noncomputable section

/-- The native module-valued graded completion for an arbitrary descending module
filtration.  The degreewise components are categorical limits of the quotient
towers, and the outer object is their finite-support direct sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion"]

def completion
    {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
    (G : ℤ → Submodule C K) (F : ℕ → Submodule C K)
    (hF : Antitone F) : ModuleCat C := by
  let J : ∀ w : ℤ, ℕ → Submodule C (G w) := fun w n => (F n).comap (G w).subtype
  let transition (w : ℤ) (m n : ℕ) (hnm : n ≤ m) :
      (G w ⧸ J w m) →ₗ[C] (G w ⧸ J w n) :=
    (J w m).mapQ (J w n) LinearMap.id (by
      change (F m).comap (G w).subtype ≤ (F n).comap (G w).subtype
      exact Submodule.comap_mono (hF hnm))
  let tower (w : ℤ) : Opposite ℕ ⥤ ModuleCat C := {
    obj := fun n => ModuleCat.of C (G w ⧸ J w n.unop)
    map := fun {i j} f => ModuleCat.ofHom
      (transition w i.unop j.unop (CategoryTheory.leOfHom f.unop))
    map_id := by
      intro n
      apply ModuleCat.hom_ext
      dsimp [transition]
      exact Submodule.mapQ_id (J w n.unop)
    map_comp := by
      intro i j k f g
      apply ModuleCat.hom_ext
      dsimp [transition]
      have hi : J w i.unop ≤ (J w j.unop).comap
          (LinearMap.id : G w →ₗ[C] G w) := by
        rw [Submodule.comap_id]
        exact Submodule.comap_mono (hF (CategoryTheory.leOfHom f.unop))
      have hj : J w j.unop ≤ (J w k.unop).comap
          (LinearMap.id : G w →ₗ[C] G w) := by
        rw [Submodule.comap_id]
        exact Submodule.comap_mono (hF (CategoryTheory.leOfHom g.unop))
      simpa only [LinearMap.id_comp] using
        (Submodule.mapQ_comp (p := J w i.unop) (J w j.unop) (J w k.unop)
          (LinearMap.id : G w →ₗ[C] G w) (LinearMap.id : G w →ₗ[C] G w) hi hj)
  }
  exact ModuleCat.of C (⨁ w : ℤ, ↥(CategoryTheory.Limits.limit (tower w)))

end

end HodgeAtoms.NativeFilteredGradedModuleCompletion
