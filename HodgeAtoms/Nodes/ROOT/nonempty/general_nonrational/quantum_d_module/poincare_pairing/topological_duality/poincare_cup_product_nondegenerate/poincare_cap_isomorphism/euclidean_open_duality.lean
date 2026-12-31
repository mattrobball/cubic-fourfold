module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.increasing_open_union
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.finite_convex_open_union_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.increasing_open_union_vanishing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Compact-support cap duality on open subsets of Euclidean space

For an open `W ⊆ ℝⁿ` with an orientation: `Hʲ_c(W; L)` and `H_j(W; L)` vanish for `j > n`, and the
compact-support cap map `D : Hᵖ_c(W; L) ⟶ H_q(W; L)` is bijective (Hatcher, proof of Theorem 3.35,
step for open subsets of `ℝⁿ`: Mayer–Vietoris for compact supports and increasing unions, starting
from the convex case). Mayer–Vietoris for Tau Ceti's compactly supported cohomology is not
available upstream yet.

Conventions as in `HodgeAtoms.existsUnique_compactSupportCap`: Tau Ceti singular (co)homology in `ModuleCat ℤ`,
chains with the coefficients `I = ULift ℤ` of Tau Ceti's local orientations, values in an abelian
group `L`; `D` is the compact-support cap map characterised there.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- Poincaré duality for an open subset `W` of `ℝⁿ` with an orientation `o` and coefficients `L`:
compactly supported cohomology and homology of `W` vanish above degree `n`, and every
compact-support cap map `D : Hᵖ_c(W; L) ⟶ H_q(W; L)` (`p + q = n`) characterised by
`α ↦ α ⌢ μ_A` on each `Hᵖ(W, W ∖ A; L)` is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.euclidean_open_duality"]
theorem euclideanOpenDuality (n : ℕ) (W : Set (Fin n → ℝ)) (hW : IsOpen W)
    [ChartedSpace (Fin n → ℝ) {x // x ∈ W}]
    (o : TauCeti.HomologicalOrientation {x // x ∈ W} (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ) :
    let X := TopCat.of {x // x ∈ W}
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    (∀ j : ℕ, n < j → Subsingleton (X.compactSupportCohomology I ℤ L j)) ∧
    (∀ j : ℕ, n < j →
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L).obj X)) ∧
    ∀ (p q : ℕ) (h : p + q = n)
        (D : X.compactSupportCohomology I ℤ L p ⟶
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X),
        (∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
          D (TopCat.compactSupportCohomologyι p A α) =
            (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
              (o.fundamentalClassOn hn A.isCompact)) →
        Function.Bijective D := by
  classical
  dsimp only
  let E := Fin n → ℝ
  let ballAt (i : {cr : E × ℝ // Metric.ball cr.1 cr.2 ⊆ W}) : Set {x // x ∈ W} :=
    Subtype.val ⁻¹' Metric.ball i.val.1 i.val.2
  have : Nonempty {cr : E × ℝ // Metric.ball cr.1 cr.2 ⊆ W} :=
    ⟨⟨(0, 0), by simp⟩⟩
  have hball (i : {cr : E × ℝ // Metric.ball cr.1 cr.2 ⊆ W}) : IsOpen (ballAt i) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hcovers : (Set.univ : Set {x // x ∈ W}) ⊆ ⋃ i, ballAt i := by
    intro x _
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x.val x.property
    exact Set.mem_iUnion.mpr ⟨⟨(x.val, r), hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨b, hb⟩ := isLindelof_univ.indexed_countable_subcover ballAt hball hcovers
  let U (i : ℕ) : Opens {x // x ∈ W} :=
    ⟨⋃ k ∈ Finset.range i, ballAt (b k), isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hball _⟩
  have hU : Monotone U := by
    intro i j hij x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hki, hxb⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hki).trans_le hij), hxb⟩⟩
  have hcov : ⨆ i, U i = ⊤ := by
    apply Opens.ext
    rw [Opens.coe_iSup, Opens.coe_top]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hb (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩⟩⟩
  let embed (i : ℕ) (x : U i) : E := x.val.val
  have hembed (i : ℕ) : Topology.IsOpenEmbedding (embed i) :=
    hW.isOpenEmbedding_subtypeVal.comp (U i).isOpenEmbedding'
  let B (i : ℕ) (k : Fin i) : Set E := Metric.ball (b k.val).val.1 (b k.val).val.2
  have hB (i : ℕ) (k : Fin i) :
      IsOpen (B i k) ∧ Convex ℝ (B i k) ∧ Bornology.IsBounded (B i k) :=
    ⟨Metric.isOpen_ball, convex_ball _ _, Metric.isBounded_ball⟩
  have hrange (i : ℕ) : Set.range (embed i) = ⋃ k, B i k := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hki, hyb⟩ := Set.mem_iUnion.mp hk
      exact Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hki⟩, hyb⟩
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨⟨x, (b k.val).property hk⟩, Set.mem_iUnion.mpr
        ⟨k.val, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr k.isLt, hk⟩⟩⟩, rfl⟩
  have stage (i : ℕ) := finiteConvexOpenUnionDuality n (U i)
    (o.comap (U i).isOpenEmbedding') L (embed i) (hembed i) i (B i) (hB i) (hrange i)
  have vanish (j : ℕ) (hj : n < j) :=
    increasingOpenUnionVanishing (TopCat.of {x // x ∈ W}) L U hU hcov j
      (fun i ↦ (stage i).1 j hj) (fun i ↦ (stage i).2.1 j hj)
  exact ⟨fun j hj ↦ (vanish j hj).1, fun j hj ↦ (vanish j hj).2,
    increasingOpenUnionDuality n _ o L U hU hcov (fun i ↦ (stage i).2.2)⟩

end HodgeAtoms
