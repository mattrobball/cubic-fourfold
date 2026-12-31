module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat


public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- A homogeneous class on a torus test descends uniquely to an operator
on the ordinary Chow groups of the represented quotient. -/
theorem existsUnique_torsorChowOperation {X : AffineEquivariantDMStack k r} {p : ℤ}
    (c : EquivariantOperationalChowClass X p) (w : EquivariantChowTest X)
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (hw : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (Q w.source) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ) :
    ∃! D : rationalChowGroup M.X n →ₗ[ℚ] rationalChowGroup M.X (n - p),
      ∀ x, c.val w (inc[w.source, n + r] (torsorComp w.source M hM hw e he n x)) =
        inc[w.source, n - p + r] (torsorComp w.source M hM hw e he (n - p) (D x)) := by
  let F := torsorComp w.source M hM hw e he n
  let G := torsorComp w.source M hM hw e he (n - p)
  let proj := DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup w.source v) (n - p + r)
  let D := G.symm.toLinearMap ∘ₗ proj ∘ₗ c.val w ∘ₗ inc[w.source, n + r] ∘ₗ F.toLinearMap
  have cancel (y : EquivariantChowGroup w.source (n - p + r)) :
      proj (inc[w.source, n - p + r] y) = y := DirectSum.component.lof_self ℚ _ _
  refine ⟨D, ?_, ?_⟩
  · intro x
    let piece := fun i : ℤ => LinearMap.range (inc[w.source, i])
    have hhom : c.val w ∈ LinearMap.homogeneousSubmodule (S := ℚ) (R := ℚ) piece piece (-p) :=
      Submodule.mem_pi.mp (Submodule.mem_inf.mp c.property).2 w (Set.mem_univ w)
    have hm : c.val w (inc[w.source, n + r] (F x)) ∈ piece (n + r + -p) :=
      (LinearMap.mem_homogeneousSubmodule.mp hhom).map_mem
        (show inc[w.source, n + r] (F x) ∈ piece (n + r) from ⟨F x, rfl⟩)
    rw [show n + (r : ℤ) + -p = n - p + r by omega] at hm
    have hm' : ∃ y : EquivariantChowGroup w.source (n - p + r),
        inc[w.source, n - p + r] y = c.val w (inc[w.source, n + r] (F x)) := hm
    obtain ⟨y, hy⟩ := hm'
    change c.val w (inc[w.source, n + r] (F x)) =
      inc[w.source, n - p + r] (G (G.symm (proj (c.val w (inc[w.source, n + r] (F x))))))
    rw [G.apply_symm_apply, ← hy, cancel]
  · intro D' hD'
    apply LinearMap.ext
    intro x
    change D' x = G.symm (proj (c.val w (inc[w.source, n + r] (F x))))
    have h : c.val w (inc[w.source, n + r] (F x)) =
        inc[w.source, n - p + r] (G (D' x)) := hD' x
    rw [h, cancel]
    exact (G.symm_apply_apply _).symm

end HodgeAtoms.Stack
