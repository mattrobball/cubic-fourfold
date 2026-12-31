module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.generic_fibre_degree_zero
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.fibre
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Pushforward of a principal divisor when the image drops in dimension

Let `k` be a field, `p : X ⟶ Y` a proper morphism over `k` of schemes locally of finite type over
`k`, `i : W ⟶ X` an integral closed subscheme and `r` a nonzero rational function on `W`. If
`p(W)` does not have the dimension of `W` (over a field, `dim p(W) ≤ dim W`, so this means
`dim p(W) < dim W`), then `p_* i_* div(r) = 0`. This is the dimension-drop step of the proof of
Stacks 02S2 (Lemma 42.20.3).

The proof factors `i ≫ p` through its scheme-theoretic image `T` (an integral scheme with generic
point `η` lying over `p(W)`), `π : W ⟶ T`. Points of `W` carrying `div(r)` have dimension
`dim W - 1`, and those with finite residue extension over `T` map to points of the same dimension.
Since `dim T < dim W`, all such points lie over `η`, and only when `dim T = dim W - 1`; then
`K(W)` has transcendence degree one over `K(T)`, and the coefficient at `η` is the degree of the
principal divisor on the generic fibre, zero by `def.chow.generic_fibre_degree_zero`.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/DimensionDrop.lean
(`Stacks.Chow.properPushforwardPrincipalDivisor_eq_zero_of_schemeDeltaDimension_ne`),
Apache-2.0. Modified: the delta-dimension is replaced by TauCeti's height grading over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace HodgeAtoms.AlgebraicCycle

open TauCeti.AlgebraicGeometry

/-- **Pushforward of a principal divisor along a dimension drop** (a step of Stacks 02S2). Let
`p : X ⟶ Y` be a proper morphism over a field `k` of schemes locally of finite type over `k`, let
`i : W ⟶ X` be a closed immersion of an integral scheme and `r` a nonzero rational function on
`W`. If the image `p(i(W))` does not have the dimension of `W` (the height of `p(i(ξ))` differs
from that of the generic point `ξ` of `W`), then `p_* i_* div(r) = 0`. -/
@[blueprint "def.chow.pushforward_div_dimension_drop"]
theorem map_height_div_eq_zero_of_dim_ne (k : Type u) [Field k] {X Y W : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p]
    (i : W ⟶ X) [IsClosedImmersion i] [IsIntegral W]
    (hdim : height (p (i (genericPoint W))) ≠ height (genericPoint W))
    (r : W.functionFieldˣ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (i ≫ X ↘ Spec (.of k))
    AlgebraicGeometry.AlgebraicCycle.map p height height
        (AlgebraicGeometry.AlgebraicCycle.map i height height
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)) = 0 := by
  classical
  let : W.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (W ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  rw [← AlgebraicGeometry.AlgebraicCycle.map_height_comp k i p]
  -- Factor `q = i ≫ p` through its scheme-theoretic image `T`.
  set q : W ⟶ Y := i ≫ p with hq
  let T : Scheme.{u} := q.image
  let π : W ⟶ T := q.toImage
  let j : T ⟶ Y := q.imageι
  have hπj : π ≫ j = q := q.toImage_imageι
  let : T.Over (Spec (.of k)) := ⟨j ≫ Y ↘ Spec (.of k)⟩
  have : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : π.IsOver (Spec (.of k)) := ⟨by
    change π ≫ j ≫ Y ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k)
    rw [reassoc_of% hπj, hq, Category.assoc, comp_over]⟩
  have : LocallyOfFiniteType (T ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ Y ↘ Spec (.of k)))
  have : IsProper q := by rw [hq]; infer_instance
  have : IsProper (π ≫ j) := by rw [hπj]; infer_instance
  have : IsProper π := IsProper.of_comp π j
  have hsurj : Function.Surjective π :=
    q.toImage_surjective_of_isClosed_range q.isClosedMap.isClosed_range
  have : IrreducibleSpace T := hsurj.irreducibleSpace π.continuous
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
  have : IsDominant π := ⟨hsurj.denseRange⟩
  change AlgebraicGeometry.AlgebraicCycle.map q height height _ = 0
  have key : ∀ (f : W ⟶ Y) [QuasiCompact f], f = π ≫ j →
      AlgebraicGeometry.AlgebraicCycle.map f height height
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      AlgebraicGeometry.AlgebraicCycle.map j height height
        (AlgebraicGeometry.AlgebraicCycle.map π height height
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)) := by
    rintro f _ rfl
    exact AlgebraicGeometry.AlgebraicCycle.map_height_comp k π j _
  rw [key q hπj.symm]
  suffices h : AlgebraicGeometry.AlgebraicCycle.map π height height
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) = 0 by
    rw [h]
    ext y
    rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply k]
    simp
  -- Dimensions of the generic points.
  set ξ := genericPoint W with hξ
  set η := genericPoint T with hη
  have hπξ : π ξ = η := π.genericPoint_eq_of_isDominant
  have hjη : height (j η) = height η :=
    height_apply_eq_height_of_residueDegree_ne_zero k j (by simp)
  have hjη' : j η = p (i ξ) := by
    rw [← hπξ]
    change (π ≫ j) ξ = _
    rw [hπj]
    rfl
  have hle : height η ≤ height ξ := hπξ ▸ NormPushforward.height_apply_le_height k π ξ
  have hlt : height η < height ξ := lt_of_le_of_ne hle (by rwa [← hjη', hjη] at hdim)
  -- The points carrying `div r` have dimension `dim W - 1`.
  have hξfin : height ξ ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]
    exact ENat.natCast_ne_top _
  have hsupp : ∀ x : W, W.ord (r : W.functionField) x ≠ 0 → height x + 1 = height ξ := by
    intro x hx
    have hx1 : coheight x = 1 := by
      by_contra h
      exact hx (W.ord_eq_zero_of_coheight_neq_one h _)
    have hgen := coheight_add_height_eq_topologicalKrullDim k ξ
    have hc0 : coheight ξ = 0 := coheight_eq_zero.mpr fun b _ ↦ genericPoint_specializes b
    have hx' := coheight_add_height_eq_topologicalKrullDim k x
    rw [hc0] at hgen
    rw [hx1, ← hgen] at hx'
    have h : (1 + height x : ℕ∞) = 0 + height ξ := by exact_mod_cast hx'
    rw [zero_add, add_comm] at h
    exact h
  -- Those with finite residue extension over `T` lie over `η`, and then `dim T = dim W - 1`.
  have hfib : ∀ x : W, W.ord (r : W.functionField) x ≠ 0 → π.residueDegree x ≠ 0 →
      π x = η ∧ height η + 1 = height ξ := by
    intro x h1 h2
    have hx := hsupp x h1
    have hπx : height (π x) = height x := height_apply_eq_height_of_residueDegree_ne_zero k π h2
    have hxfin : height x ≠ ⊤ := fun h => hξfin (by rw [← hx, h]; rfl)
    have hle' : π x ≤ η := genericPoint_specializes (π x)
    have hηx : height η ≤ height x := by
      have := hlt
      rw [← hx] at this
      exact (ENat.lt_add_one_iff hxfin).mp this
    have heq : π x = η := by
      by_contra hne
      have hlt' : (π x : ↥(q.image)) < η := lt_of_le_not_ge hle' fun h => hne (Specializes.antisymm h hle').eq
      have := Order.height_strictMono hlt' (by rw [hπx]; exact lt_top_iff_ne_top.mpr hxfin)
      rw [hπx] at this
      exact absurd hηx (not_le.mpr this)
    refine ⟨heq, ?_⟩
    have : height η = height x := le_antisymm hηx (by rw [← hπx, heq])
    rw [this, hx]
  ext t
  rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply k]
  simp only [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
    Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  by_cases ht : t = η ∧ height η + 1 = height ξ
  · obtain ⟨rfl, hdrop⟩ := ht
    have htr : letI : Algebra (T.residueField (π ξ)) (W.residueField ξ) :=
          (π.residueFieldMap ξ).hom.toAlgebra
        Algebra.trdeg (T.residueField (π ξ)) (W.residueField ξ) = 1 := by
      let : Algebra (T.residueField (π ξ)) (W.residueField ξ) := (π.residueFieldMap ξ).hom.toAlgebra
      have : IsScalarTower k (T.residueField (π ξ)) (W.residueField ξ) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (π.residueFieldMap_algebraMap k ξ c).symm
      have : FaithfulSMul k (T.residueField (π ξ)) :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
      have : FaithfulSMul (T.residueField (π ξ)) (W.residueField ξ) :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
      have hadd := trdeg_add_eq k (T.residueField (π ξ)) (A := W.residueField ξ)
      rw [← hπξ, height_eq_toNat_trdeg_residueField k (π ξ),
        height_eq_toNat_trdeg_residueField k ξ] at hdrop
      generalize Algebra.trdeg k (T.residueField (π ξ)) = a at hadd hdrop
      generalize Algebra.trdeg (T.residueField (π ξ)) (W.residueField ξ) = b at hadd ⊢
      generalize Algebra.trdeg k (W.residueField ξ) = c at hadd hdrop
      subst hadd
      have hne : (a + b).toNat ≠ 0 := by
        intro h
        rw [h] at hdrop
        simp at hdrop
      obtain ⟨ha, hb⟩ := Cardinal.add_lt_aleph0_iff.mp (Cardinal.toNat_ne_zero.mp hne).2
      obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp ha
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hb
      rw [← Nat.cast_add, Cardinal.toNat_natCast, Cardinal.toNat_natCast] at hdrop
      have : m + 1 = m + n := by exact_mod_cast hdrop
      rw [show n = 1 by omega, Nat.cast_one]
    exact finsum_ord_mul_residueDegree_genericPoint_eq_zero π htr r
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    by_contra hne
    have h1 : W.ord (r : W.functionField) x ≠ 0 := left_ne_zero_of_mul hne
    have h2 : π.residueDegree x ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hne
    obtain ⟨hxη, hdrop⟩ := hfib x h1 h2
    exact ht ⟨(Set.mem_singleton_iff.mp hx).symm.trans hxη, hdrop⟩

end HodgeAtoms.AlgebraicCycle
