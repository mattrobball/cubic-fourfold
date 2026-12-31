module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# Fibres of a dominant morphism of equal-dimensional integral schemes over a field

Let `p : X ⟶ Y` be a dominant morphism over a field `k` of integral schemes locally of finite type
over `k`, of the same dimension. Over a point `y` of `Y` of codimension one, every point of the
fibre has codimension one and the dimension of `y`, and no point of the fibre specializes to
another; so the fibre is finite when `p` is quasi-compact, and a proper `p` is finite over a
neighbourhood of `y`. A point `x` of codimension one whose residue field is finite over that of
`p x` lies over a point of codimension one.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/GenericallyFinite.lean, Apache-2.0;
the dimension theory is read through TauCeti's heights over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Order

universe u

namespace HodgeAtoms.AlgebraicCycle.NormPushforward

/-- A sober `T1` space has topological Krull dimension at most zero. -/
theorem topologicalKrullDim_nonpos_of_t1Space (T : Type*) [TopologicalSpace T] [QuasiSober T]
    [T1Space T] : topologicalKrullDim T ≤ 0 := by
  rw [topologicalKrullDim, Order.krullDim_nonpos_iff_forall_isMax]
  intro Z W hZW
  obtain ⟨z, hz⟩ := QuasiSober.sober Z.isIrreducible' Z.isClosed'
  obtain ⟨w, hw⟩ := QuasiSober.sober W.isIrreducible' W.isClosed'
  have hZ : Z.carrier = {z} := by rw [← hz.def, closure_singleton]
  have hW : W.carrier = {w} := by rw [← hw.def, closure_singleton]
  have hsub : Z.carrier ⊆ W.carrier := hZW
  have hzw : z = w := by simpa [hW] using hsub (by simp [hZ] : z ∈ Z.carrier)
  change W.carrier ⊆ Z.carrier
  simp [hZ, hW, hzw]

/-- The fibre of a quasi-compact morphism locally of finite type over a point `y` is finite as
soon as no point above `y` specializes to a different point above `y`. -/
theorem finite_preimage_singleton_of_specializes_imp_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (y : Y)
    (h : ∀ x x' : X, f x = y → f x' = y → x ⤳ x' → x = x') :
    (f ⁻¹' {y}).Finite := by
  have : IsLocallyNoetherian (f.fiber y) :=
    inferInstanceAs (IsLocallyNoetherian (pullback f (Y.fromSpecResidueField y)))
  have hmem : ∀ z : f.fiber y, f (f.fiberι y z) = y := by
    intro z
    have hz : f.fiberι y z ∈ Set.range (f.fiberι y) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hz
    simpa using hz
  have : T1Space (f.fiber y) := t1Space_iff_specializes_imp_eq.mpr fun {z z'} hzz' ↦
    (f.fiberι y).isEmbedding.injective
      (h _ _ (hmem z) (hmem z') (hzz'.map (f.fiberι y).continuous))
  have : IsLocallyArtinian (f.fiber y) :=
    .of_topologicalKrullDim_le_zero (topologicalKrullDim_nonpos_of_t1Space (f.fiber y))
  have : Finite (f.fiber y) := finite_of_compact_of_discrete
  exact Set.finite_coe_iff.mp ((f.fiberHomeo y).finite_iff.mp inferInstance)

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- On a scheme locally of finite type over a field `k`, every residue field has finite
transcendence degree over `k`. -/
theorem trdeg_residueField_lt_aleph0 (x : X) :
    Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hR
  have := y.isPrime
  rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
  have h := trdeg_add_eq k (R ⧸ y.asIdeal) (A := y.asIdeal.ResidueField)
  have hzero : Algebra.trdeg (R ⧸ y.asIdeal) y.asIdeal.ResidueField = 0 := trdeg_eq_zero
  rw [hzero, add_zero] at h
  rw [← h]
  exact trdeg_lt_aleph0_of_finiteType

/-- Over a field, a morphism does not raise the dimension of points: `κ(f x)` embeds in `κ(x)`,
so its transcendence degree over `k` is at most that of `κ(x)`. -/
theorem height_apply_le_height (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    Order.height (f x) ≤ Order.height x := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k (f x),
    TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k x]
  have h := trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)
  have hfin := trdeg_residueField_lt_aleph0 k x
  exact_mod_cast Cardinal.toNat_le_toNat (h ▸ le_self_add) hfin

/-- For a dominant morphism over a field of integral schemes locally of finite type of the same
dimension, a point over a point `y` of codimension one has codimension one and the dimension
of `y`. -/
theorem coheight_eq_one_and_height_eq_of_mem_fibre [IsIntegral X] [IsIntegral Y]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsDominant p] {y : Y} (hy : coheight y = 1) {x : X}
    (hx : p x = y) : coheight x = 1 ∧ height x = height y := by
  have hpgen : p (genericPoint X) = genericPoint Y := p.genericPoint_eq_of_isDominant
  have hne : x ≠ genericPoint X := by
    rintro rfl
    rw [hpgen] at hx
    have hmax : IsMax (genericPoint Y) := fun b _ ↦ genericPoint_specializes b
    rw [← hx, Order.coheight_eq_zero.mpr hmax] at hy
    exact zero_ne_one hy
  have hc0 : coheight x ≠ 0 := by
    intro h
    apply hne
    have hmax : IsMax x := Order.coheight_eq_zero.mp h
    exact (Specializes.antisymm (hmax (genericPoint_specializes x))
      (genericPoint_specializes x)).eq
  have hX := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k x
  have hY := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k y
  have hle : height y ≤ height x := hx ▸ height_apply_le_height k p x
  rw [hdim, ← hY, hy] at hX
  rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k x,
    TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k y] at hX hle ⊢
  generalize (Algebra.trdeg k (X.residueField x)).toNat = n at hX hle ⊢
  generalize (Algebra.trdeg k (Y.residueField y)).toNat = m at hX hle ⊢
  have hle' : m ≤ n := by exact_mod_cast hle
  generalize coheight x = c at hX hc0 ⊢
  induction c using ENat.recTopCoe with
  | top =>
    have h : (⊤ : ℕ∞) + n = 1 + m := by exact_mod_cast hX
    simp at h
    exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top (1 + m))
  | coe c =>
    have h : c + n = 1 + m := by exact_mod_cast hX
    have hc : c ≠ 0 := by exact_mod_cast hc0
    refine ⟨by exact_mod_cast (by omega : c = 1), by exact_mod_cast (by omega : n = m)⟩

/-- For a morphism over a field of integral schemes locally of finite type of the same dimension,
a point `x` of codimension one with `κ(x)` finite over `κ(p x)` lies over a point of codimension
one. -/
theorem coheight_apply_eq_one_of_residueDegree_ne_zero [IsIntegral X] [IsIntegral Y]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] {x : X} (hx : coheight x = 1)
    (hd : p.residueDegree x ≠ 0) : coheight (p x) = 1 := by
  have hX := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k x
  have hY := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k (p x)
  rw [TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k p hd, ← hdim,
    ← hX, hx] at hY
  rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k x] at hY
  generalize (Algebra.trdeg k (X.residueField x)).toNat = n at hY
  generalize coheight (p x) = c at hY ⊢
  induction c using ENat.recTopCoe with
  | top =>
    have h : (⊤ : ℕ∞) = 1 + n := by exact_mod_cast hY
    exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top (1 + n))
  | coe c =>
    have h : c + n = 1 + n := by exact_mod_cast hY
    exact_mod_cast (by omega : c = 1)

/-- A proper dominant morphism over a field of integral schemes locally of finite type of the same
dimension is finite over a neighbourhood of every point of codimension one. -/
theorem exists_isFinite_morphismRestrict_of_coheight_eq_one [IsIntegral X] [IsIntegral Y]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] [IsDominant p] (y : Y)
    (hy : coheight y = 1) : ∃ V : Y.Opens, y ∈ V ∧ IsFinite (p ∣_ V) := by
  refine exists_isFinite_morphismRestrict_of_finite_preimage_singleton p y
    (finite_preimage_singleton_of_specializes_imp_eq p y fun x x' hx hx' hspec ↦ ?_)
  by_contra hne
  have h1 := (coheight_eq_one_and_height_eq_of_mem_fibre k hdim p hy hx).2
  have h2 := (coheight_eq_one_and_height_eq_of_mem_fibre k hdim p hy hx').2
  have hlt : x' < x :=
    lt_of_le_not_ge (show x' ≤ x from hspec) fun h => hne (Specializes.antisymm hspec h).eq
  have hfin : height x' < ⊤ := by
    rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField k x']
    exact ENat.natCast_lt_top _
  have := Order.height_strictMono hlt hfin
  rw [h1, h2] at this
  exact lt_irrefl _ this

end HodgeAtoms.AlgebraicCycle.NormPushforward
