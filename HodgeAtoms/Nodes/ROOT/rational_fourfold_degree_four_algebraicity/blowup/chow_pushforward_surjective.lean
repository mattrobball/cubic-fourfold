module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Map
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.Separation.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open scoped Classical in
/-- A proper surjective morphism of schemes locally of finite type over a field induces a
surjective pushforward map on rational Chow groups when the target is quasi-compact. -/
theorem chowGroup_map_rat_surjective (k : Type) [Field k] {X Y : Scheme.{0}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [CompactSpace Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] (hp : Function.Surjective p) (n : ℤ) :
    Function.Surjective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (HodgeAtoms.Chow.ChowGroup.map k p (n := n)).toIntLinearMap) := by
  let f := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    (HodgeAtoms.Chow.ChowGroup.map k p (n := n)).toIntLinearMap
  have hlift_pt : ∀ y : Y, ∃ x : X, p x = y ∧ p.residueDegree x ≠ 0 := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hp y
    have hne : (Set.univ : Set (p.fiber y)).Nonempty :=
      ⟨(p.fiberHomeo y).symm ⟨x₀, hx₀⟩, Set.mem_univ _⟩
    obtain ⟨w, -, hw⟩ := isClosed_univ.exists_closed_singleton hne
    let x : X := p.fiberι y w
    have hpx : p x = y := by
      have hxmem : x ∈ p ⁻¹' {y} := p.range_fiberι y ▸ Set.mem_range_self w
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hxmem
    have has : IsClosed ({p.asFiber x} : Set (p.fiber (p x))) := by
      have haux : ∀ {y' : Y} (hy' : p x = y') (w' : p.fiber y'),
          p.fiberι y' w' = x → IsClosed ({w'} : Set (p.fiber y')) →
          IsClosed ({p.asFiber x} : Set (p.fiber (p x))) := by
        rintro _ rfl w' hw' hcl
        have heq : w' = p.asFiber x :=
          (p.fiberι (p x)).isEmbedding.injective (hw'.trans (p.fiberι_asFiber x).symm)
        exact heq ▸ hcl
      exact haux hpx w rfl hw
    have hfin : (p.residueFieldMap x).hom.Finite :=
      (Stacks.AlgebraicGeometry.isClosed_asFiber_iff_finite_residueField p x).mp has
    exact ⟨x, hpx, (p.residueDegree_ne_zero_iff x).mpr hfin⟩
  have hpoint : ∀ (q : ℚ) (y : Y) (hy : y ∈ pointsOfDimension Y n),
      q ⊗ₜ[ℤ] cycleClass
          ⟨Function.locallyFinsuppWithin.single y (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hy⟩ ∈
        LinearMap.range f := by
    intro q y hy
    obtain ⟨x, hpx, hdeg⟩ := hlift_pt y
    have hx : x ∈ pointsOfDimension X n := by
      obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hy
      have hht : Order.height x = Order.height y :=
        (hpx ▸ height_apply_eq_height_of_residueDegree_ne_zero k p hdeg).symm
      exact mem_pointsOfDimension.mpr ⟨m, hht.trans hm, hmn⟩
    let sx : cyclesOfDimension X n :=
      ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
    let sy : cyclesOfDimension Y n :=
      ⟨Function.locallyFinsuppWithin.single y (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hy⟩
    have hcyc : cyclesMap k p sx = (p.residueDegree x : ℤ) • sy := by
      apply Subtype.ext
      rw [cyclesMap_single k p sx.2, hpx, one_mul]
      apply Function.locallyFinsuppWithin.ext
      intro z
      by_cases hzy : z = y
      · subst hzy
        change Function.locallyFinsuppWithin.single z (p.residueDegree x : ℤ) z =
          (p.residueDegree x : ℤ) • Function.locallyFinsuppWithin.single z (1 : ℤ) z
        simp [Function.locallyFinsuppWithin.single_apply]
      · change Function.locallyFinsuppWithin.single y (p.residueDegree x : ℤ) z =
          (p.residueDegree x : ℤ) • Function.locallyFinsuppWithin.single y (1 : ℤ) z
        simp [Function.locallyFinsuppWithin.single_apply, hzy]
    have hmap : HodgeAtoms.Chow.ChowGroup.map k p (cycleClass sx) =
        (p.residueDegree x : ℤ) • cycleClass sy := by
      rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass, hcyc, map_zsmul]
    refine ⟨(q / (p.residueDegree x : ℚ)) ⊗ₜ[ℤ] cycleClass sx, ?_⟩
    dsimp only [f]
    rw [TensorProduct.map_tmul]
    change (q / (p.residueDegree x : ℚ)) ⊗ₜ[ℤ]
        HodgeAtoms.Chow.ChowGroup.map k p (cycleClass sx) =
      q ⊗ₜ[ℤ] cycleClass sy
    rw [hmap, ← TensorProduct.smul_tmul]
    have hq_eq : (p.residueDegree x : ℤ) • (q / (p.residueDegree x : ℚ)) = q := by
      have hdq : (p.residueDegree x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hdq]
    rw [hq_eq]
  intro z
  rw [← LinearMap.mem_range (f := f)]
  refine TensorProduct.inductionOn z ?_ ?_
  · intro q b
    obtain ⟨γ, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective b
    obtain ⟨s, hs, hγ⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single γ
    have hq : q ⊗ₜ[ℤ] cycleClass γ =
        ∑ y ∈ s.attach, γ.val y.1 •
          (q ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single y.1 (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs y.1 y.2)⟩) := by
      conv_lhs => rw [hγ]
      rw [map_sum, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        rw [map_zsmul, TensorProduct.tmul_smul]
    rw [hq]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hpoint q y.1 (hs y.1 y.2))
  · intro z₁ z₂ hz₁ hz₂
    exact Submodule.add_mem _ hz₁ hz₂

end HodgeAtoms
