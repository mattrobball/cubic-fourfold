module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.Topology.PureDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

/-!
An integral curve on a smooth connected projective surface over `ℂ` has
Euler characteristic at most `1`, and therefore nonnegative arithmetic genus.
-/

/--
Let `S` be a smooth connected projective surface over `ℂ`: a
`SmoothProjectiveComplexVariety` with `SmoothOfRelativeDimension 2`. The bundled
variety is integral, so the surface is connected. Let `C` be an integral curve on
`S` in the sense of `curveIntersectionNumber`: `C` is integral, `i : C ⟶ S` is a
closed immersion, `f : C ⟶ Spec ℂ` is the structure morphism, `i ≫ S.structureMap = f`,
and `topologicalKrullDim C = 1`.

The structure sheaf is `O_C`. Its Euler characteristic is the alternating sum of
cohomology dimensions
`χ(C, O_C) = ∑_i (-1)^i dim_ℂ H^i(C, O_C)`.
Cohomology is finite-dimensional in every degree and vanishes above degree `1`, so
this sum is `Scheme.Modules.eulerCharBelow ℂ C O_C n` for every truncation `n ≥ 2`,
and in particular for `n = 2`. The arithmetic genus is the existing
`HodgeAtoms.arithmeticGenus`, that is `p_a(C) = 1 - χ(C, O_C)`.

Then `χ(C, O_C) ≤ 1`, and equivalently `p_a(C) ≥ 0`.
-/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound"]
theorem integral_curve_euler_bound
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (C : Scheme.{0}) [IsIntegral C]
    (f : C ⟶ Spec (.of ℂ))
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hC : topologicalKrullDim C = 1) :
    letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
    let hstruct : (C ↘ Spec (.of ℂ)) = f := rfl
    letI : IsProper (C ↘ Spec (.of ℂ)) :=
      hstruct ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
    let hdim : topologicalKrullDim C ≤ 1 := le_of_eq hC
    let O_C : C.Modules := SheafOfModules.unit C.ringCatSheaf
    let chi : ℤ := eulerCharBelow ℂ C O_C 2
    let pa : ℤ := HodgeAtoms.arithmeticGenus ℂ C hdim
    (∀ j : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C j)) ∧
      (∀ j : ℕ, 1 < j →
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C j)) ∧
      (∀ n : ℕ, 2 ≤ n →
        chi = ∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ k *
            (finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C k) : ℤ)) ∧
      chi ≤ 1 ∧
      pa = 1 - chi ∧
      0 ≤ pa ∧
      (chi ≤ 1 ↔ 0 ≤ pa) :=
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  let hstruct : (C ↘ Spec (.of ℂ)) = f := rfl
  letI : IsProper (C ↘ Spec (.of ℂ)) :=
    hstruct ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
  let hdim : topologicalKrullDim C ≤ 1 := le_of_eq hC
  let O_C : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let chi : ℤ := eulerCharBelow ℂ C O_C 2
  let pa : ℤ := HodgeAtoms.arithmeticGenus ℂ C hdim
  by
    have hnat := HodgeAtoms.native_structure_cohomology ℂ C hdim
    have hfin :
        ∀ j : ℕ,
          FiniteDimensional ℂ
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C j) := by
      intro j
      simpa [O_C] using hnat.1 j
    have hvan :
        ∀ j : ℕ, 1 < j →
          Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C j) := by
      intro j hj
      simpa [O_C] using hnat.2 j hj
    have hpure : TauCeti.IsPureDimensional 1 C := by
      rw [TauCeti.isPureDimensional_iff]
      intro Z hZ
      have hZu : Z = (Set.univ : Set C) := by
        simpa [irreducibleComponents_eq_singleton] using hZ
      have hhome :
          topologicalKrullDim (Set.univ : Set C) = topologicalKrullDim C :=
        IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ C)
          (Homeomorph.Set.univ C).isHomeomorph
      rw [hZu, hhome]
      exact_mod_cast hC
    have hpaChi : pa = 1 - chi := by
      dsimp only [pa, chi, O_C, HodgeAtoms.arithmeticGenus]
    have hpa0 : 0 ≤ pa := by
      have hformula := HodgeAtoms.arithmetic_genus_formula ℂ C hpure
      dsimp only at hformula
      obtain ⟨hEq, -, -⟩ := hformula
      have hsame :
          pa =
            HodgeAtoms.arithmeticGenus ℂ C
              (HodgeAtoms.pure_dimension_one_bound C hpure) := rfl
      rw [hsame, hEq]
      omega
    have hchi : chi ≤ 1 := by
      omega
    have hiff : chi ≤ 1 ↔ 0 ≤ pa := by
      rw [hpaChi]
      omega
    have hsum :
        ∀ n : ℕ, 2 ≤ n →
          chi =
            ∑ k ∈ Finset.range n,
              (-1 : ℤ) ^ k *
                (finrank ℂ
                  (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C k) : ℤ) := by
      intro n hn
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction t with
      | zero =>
          rw [show chi = eulerCharBelow ℂ C O_C 2 from rfl,
            AlgebraicGeometry.Scheme.Modules.eulerCharBelow_two]
          simp [Finset.sum_range_succ]
          ring
      | succ t ih =>
          have hn' : 2 ≤ 2 + t := by omega
          rw [show 2 + (t + 1) = (2 + t) + 1 by omega, Finset.sum_range_succ, ih hn']
          have hsub :
              Subsingleton
                (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C (2 + t)) :=
            hvan (2 + t) (by omega)
          have hz :
              finrank ℂ
                  (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C (2 + t)) =
                0 :=
            @Module.finrank_zero_of_subsingleton ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology O_C (2 + t))
              _ _ _ _ hsub
          rw [hz]
          simp
    exact ⟨hfin, hvan, hsum, hchi, hpaChi, hpa0, hiff⟩

end
