module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.isogenies_filtered
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.scalar_power_refinements
import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite

universe u

namespace HodgeAtoms

/-- Positive locally constant exponents on a topological space, ordered by divisibility. -/
def ScalarPowerExponents (X : Type u) [TopologicalSpace X] :=
  { m : LocallyConstant X ℕ // ∀ x, 0 < m x }

instance (X : Type u) [TopologicalSpace X] : Preorder (ScalarPowerExponents X) where
  le m n := ∀ x, m.val x ∣ n.val x
  le_refl m x := dvd_refl (m.val x)
  le_trans _ _ _ h k x := dvd_trans (h x) (k x)

/-- The divisibility order on positive locally constant exponents is directed: products are
common upper bounds. -/
private theorem scalarPowerExponents_isDirectedOrder (X : Type u) [TopologicalSpace X] :
    IsDirectedOrder (ScalarPowerExponents X) :=
  ⟨fun a b => ⟨⟨a.val * b.val, fun x => by
      simpa [LocallyConstant.mul_apply] using Nat.mul_pos (a.2 x) (b.2 x)⟩,
    fun x => by simp [LocallyConstant.mul_apply],
    fun x => by simp [LocallyConstant.mul_apply]⟩⟩

private theorem scalarPowerExponents_nonempty (X : Type u) [TopologicalSpace X] :
    Nonempty (ScalarPowerExponents X) :=
  ⟨⟨1, fun _ => Nat.one_pos⟩⟩

/-- The divisibility order on positive locally constant exponents is filtered. -/
private theorem scalarPowerExponents_isFiltered (X : Type u) [TopologicalSpace X] :
    IsFiltered (ScalarPowerExponents X) := by
  have := scalarPowerExponents_nonempty X
  have := scalarPowerExponents_isDirectedOrder X
  infer_instance

/-- Scalar powers give filtered cofinal refinements of the split-torus isogenies. -/
@[blueprint "torus_reparametrizations_filtered"]
theorem torusReparametrizations_isFiltered {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) :
    IsFiltered (TorusReparametrizations T) ∧
      ∃ E : ScalarPowerExponents S ⥤ TorusReparametrizations T,
        IsFiltered (ScalarPowerExponents S) ∧
        (∀ i, IsFiltered (StructuredArrow i E)) ∧
        ∀ m, ∃ e : (E.obj m).source ≅ T,
          ∀ (U : Over S) (n : ℕ), (∀ x : U.left, m.val (U.hom x) = n) →
            ∀ g : (yonedaGrp.obj T).obj (op U),
              ((E.obj m).overTarget.app (op U))
                ((yonedaGrp.map e.inv ≫ (E.obj m).presheafIso.inv).app (op U) g) = g ^ n := by
  have := scalarPowerExponents_nonempty S
  have := scalarPowerExponents_isDirectedOrder S
  obtain ⟨E, hcof, hform⟩ := torusReparametrizations_scalarPowerRefinements hT
    (ScalarPowerExponents S) (fun a => a.val) (fun a => a.2) (fun _ _ => Iff.rfl)
    (fun k hk => ⟨⟨k, hk⟩, rfl⟩)
  exact ⟨torusReparametrizations_isogenies_isFiltered hT, E,
    scalarPowerExponents_isFiltered S, hcof, hform⟩

end HodgeAtoms
