module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.Topology.Sheaves.Cohomology.Instances
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite.stacks_proper_coherence_bridge

/-!
# Finiteness of coherent cohomology on a proper scheme over a field

For a scheme `X` proper over a field `K` and a quasi-coherent `𝒪_X`-module `M` of finite type
(a coherent sheaf: `X` is Noetherian), every cohomology space `Hⁿ(X, M)` is finite-dimensional
over `K`. Any field, any dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Finiteness of coherent cohomology (Serre, Grothendieck).** Let `K` be a field and `X` a
scheme proper over `Spec K`. For every quasi-coherent `𝒪_X`-module `M` of finite type and every
`n`, the cohomology `Hⁿ(X, M)` is a finite-dimensional `K`-vector space. -/
@[blueprint "def.stack_layer.is_stable_map.proper_coherent_finite"]
theorem finiteDimensional_cohomology_of_isProper (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) :
    FiniteDimensional K (Scheme.Modules.Cohomology M n) := by
  let f : X ⟶ Spec (.of K) := X ↘ Spec (.of K)
  let act : K → (M ⟶ M) := fun r =>
    M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections K X r)
  have hact : ∀ (r : K) (U : X.Opens) (x : M.val.obj (Opposite.op U)),
      (act r).val.app (Opposite.op U) x =
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) r)) • x := by
    intro r U x
    exact (ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app M
      (Scheme.Modules.baseRingToGlobalSections K X r) U) x).trans
      (by simp [Scheme.Modules.baseRingToGlobalSections_apply]; rfl)
  obtain ⟨N, _, _, hfin, e, he⟩ :=
    HodgeAtoms.StacksBridge.stacks_proper_cohomology_finite_over_spec K f M n act hact
  let eLin : N ≃ₗ[K] Scheme.Modules.Cohomology M n :=
    { e with
      map_smul' := fun r m => by
        change e (r • m) = r • e m
        rw [Scheme.Modules.base_smul_cohomology, Scheme.Modules.cohomology_smul]
        exact he r m }
  exact Module.Finite.equiv eLin

end HodgeAtoms
