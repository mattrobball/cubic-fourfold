module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The basis vectors multiply in the big quantum product with bulk-correlator
coefficients along the left-dual basis. -/
@[blueprint "quantum_product_basis_formula"]
theorem quantumProduct_basis_formula
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let J := Fin (L + 1)
    let ring := bulkSeriesRing Y A hA L φ deg hφ hunit
    let S := ring.1
    let V := J → S
    let scalar := ring.2.1.1.comp (algebraMap ℂ (novikovRing ℂ Y.over N A hA))
    let lift (x : J → ℂ) : V := fun t => scalar (x t)
    let b (t : J) : V := Pi.single t 1
    let bases := quantumPoincareBasis Y φ
    let e := bases.1
    let dual (k : J) : V := lift (e.equivFun (bases.2.1 k))
    let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit
    let μ := (quantumProduct Y A hA L φ deg hφ hunit).1
    let act (a : S) (x : V) : V := fun t => a * x t
    ∀ i j, μ (b i) (b j) = ∑ k, act (c i j k) (dual k) := by
  intro N J ring S V scalar lift b bases e dual c μ act i j
  funext l
  have hb : ∀ t : J, b t = lift (Pi.single t 1) := by
    intro t
    funext s
    show (Pi.single t (1 : S) : J → S) s = scalar ((Pi.single t (1 : ℂ) : J → ℂ) s)
    by_cases hs : s = t
    · rw [hs, Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne (M := fun _ => S) hs (1 : S),
        Pi.single_eq_of_ne (M := fun _ => ℂ) hs (1 : ℂ), map_zero]
  have hdual : ∀ k : J, dual k l = scalar (e.repr (bases.2.1 k) l) := by
    intro k
    show scalar ((e.equivFun (bases.2.1 k)) l) = scalar (e.repr (bases.2.1 k) l)
    rw [Module.Basis.equivFun_apply]
  rw [hb i, hb j,
    quantumProduct_constants_sum Y A hA L φ deg hφ hunit (Pi.single i 1) (Pi.single j 1) l]
  have hcollapse : (∑ a, ∑ b', ∑ k,
        scalar (((Pi.single i (1 : ℂ) : J → ℂ) a * (Pi.single j (1 : ℂ) : J → ℂ) b' *
          e.repr (bases.2.1 k) l)) * c a b' k) =
      ∑ k, scalar (e.repr (bases.2.1 k) l) * c i j k := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.single_eq_same, Pi.single_eq_same]
        simp
      · intro b' _ hbne
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Pi.single_eq_of_ne (M := fun _ => ℂ) hbne (1 : ℂ)]
        simp
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    · intro a _ hane
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_eq_of_ne (M := fun _ => ℂ) hane (1 : ℂ)]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hcollapse, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  show scalar (e.repr (bases.2.1 k) l) * c i j k = c i j k * dual k l
  rw [hdual k]
  exact ring.2.1.2 (algebraMap ℂ (novikovRing ℂ Y.over N A hA) (e.repr (bases.2.1 k) l))
    (c i j k)

end HodgeAtoms
