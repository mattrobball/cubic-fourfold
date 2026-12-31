module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_cohomology_dolbeault
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Topology.Instances.ENat
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.Modules
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Complex conjugation on de Rham cohomology gives a conjugate-linear bijection between the Hodge
pieces of types `(p,q)` and `(q,p)`. -/
theorem hodgePiece_conj_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] (p q n : ℤ) :
    ∃ e : hodgePiece X p q n ≃ₛₗ[starRingEnd ℂ] hodgePiece X q p n,
      ∀ x : hodgePiece X p q n, (e x).1 = deRhamConj X n x.1 := by
  refine ⟨{
    toFun := fun x => ⟨deRhamConjSemilinear X n x.1, by
      rw [deRhamConjSemilinear_apply]
      exact (deRhamConj_mem_hodgePiece_iff X q p n x.1).2 x.2⟩
    invFun := fun x => ⟨deRhamConjSemilinear X n x.1, by
      rw [deRhamConjSemilinear_apply]
      exact (deRhamConj_mem_hodgePiece_iff X p q n x.1).2 x.2⟩
    map_add' := fun x y => Subtype.ext (map_add _ _ _)
    map_smul' := fun c x => Subtype.ext (map_smulₛₗ _ c x.1)
    left_inv := fun x => Subtype.ext (by
      simp only [deRhamConjSemilinear_apply]
      exact deRhamConj_involutive X n x.1)
    right_inv := fun x => Subtype.ext (by
      simp only [deRhamConjSemilinear_apply]
      exact deRhamConj_involutive X n x.1) }, ?_⟩
  intro x
  exact deRhamConjSemilinear_apply X n x.1

/-- Hodge pieces with equal indices are linearly equivalent. -/
theorem hodgePiece_congr_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] {a a' b b' n n' : ℤ}
    (ha : a = a') (hb : b = b') (hn : n = n') :
    Nonempty (hodgePiece X a b n ≃ₗ[ℂ] hodgePiece X a' b' n') := by
  subst ha hb hn
  exact ⟨LinearEquiv.refl _ _⟩

/-- The smooth-form Hodge component of type `(p,q)` is linearly equivalent to the Hodge piece of
type `(p,q)` in degree `p + q`, for a scheme of relative dimension `d`. -/
theorem deRhamClass_hodgePiece_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)] (p q : ℕ) :
    Nonempty ((deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q ≃ₗ[ℂ]
      hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ)) := by
  obtain ⟨Φ, hΦ⟩ := hodgeComponent_hodgePiece_comparison X d
  exact ⟨((Φ (p + q)).submoduleMap _).trans (LinearEquiv.ofEq _ _ (hΦ p q))⟩

/-- Linear equivalences compose, at the level of their existence. -/
theorem nonempty_linearEquiv_chain {R : Type*} [Semiring R] {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [Module R A] [Module R B] [Module R C]
    (h₁ : Nonempty (A ≃ₗ[R] B)) (h₂ : Nonempty (B ≃ₗ[R] C)) : Nonempty (A ≃ₗ[R] C) :=
  Nonempty.map2 LinearEquiv.trans h₁ h₂

/-- Dolbeault cohomology of type `(p,q)` is linearly equivalent to the Hodge piece of type
`(p,q)` in degree `p + q`, for a scheme of relative dimension `d`. -/
theorem dolbeault_hodgePiece_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)] (p q : ℕ) :
    Nonempty (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ p q ≃ₗ[ℂ]
      hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ)) := by
  obtain ⟨e, -⟩ := (hodgeDecomposition (E := Fin d → ℂ) (ComplexPoint X) (p + q)
    (complexPoint_projective_embedding X d)).2.1 p q rfl
  exact nonempty_linearEquiv_chain ⟨e.symm⟩ (deRhamClass_hodgePiece_nonempty X d p q)

/-- Coherent cohomology of `O_X` and `Ω¹_X` is linearly equivalent to the Hodge pieces of types
`(0,q)` and `(1,q)`. -/
theorem coherent_hodgePiece_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X)] (q : ℕ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (SheafOfModules.unit X.left.ringCatSheaf) q
    letI : Module ℂ (Cohomology (X.left.relativeDifferentials ℂ) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (X.left.relativeDifferentials ℂ) q
    Nonempty (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q ≃ₗ[ℂ]
        hodgePiece X 0 q q) ∧
      Nonempty (Cohomology (X.left.relativeDifferentials ℂ) q ≃ₗ[ℂ]
        hodgePiece X 1 q (1 + q)) := by
  let : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  let : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
      (SheafOfModules.unit X.left.ringCatSheaf) q
  let : Module ℂ (Cohomology (X.left.relativeDifferentials ℂ) q) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
      (X.left.relativeDifferentials ℂ) q
  exact ⟨nonempty_linearEquiv_chain (coherent_cohomology_dolbeault X 4 q).1
      (nonempty_linearEquiv_chain (dolbeault_hodgePiece_nonempty X 4 0 q)
        (hodgePiece_congr_nonempty X (by simp) rfl (by simp))),
    nonempty_linearEquiv_chain (coherent_cohomology_dolbeault X 4 q).2
      (nonempty_linearEquiv_chain (dolbeault_hodgePiece_nonempty X 4 1 q)
        (hodgePiece_congr_nonempty X (by simp) rfl (by simp)))⟩

/-- Abstract index bookkeeping for duality: a family `V` indexed by natural bidegrees, identified
with a family `W` indexed by integer bidegree and degree, transports a duality of `V` to `W`. -/
theorem pieces_dual_nonempty {R : Type*} [Semiring R]
    {V : ℕ → ℕ → Type*} {W : ℤ → ℤ → ℤ → Type*}
    [∀ p q, AddCommMonoid (V p q)] [∀ p q, Module R (V p q)]
    [∀ a b n, AddCommMonoid (W a b n)] [∀ a b n, Module R (W a b n)]
    (d : ℕ)
    (toW : ∀ p q : ℕ, Nonempty (V p q ≃ₗ[R] W (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ)))
    (pd : ∀ p q : ℤ, 0 ≤ p → p ≤ (d : ℤ) → 0 ≤ q → q ≤ (d : ℤ) →
      Nonempty (V p.toNat q.toNat ≃ₗ[R] V ((d : ℤ) - p).toNat ((d : ℤ) - q).toNat))
    (p q : ℤ) (hp0 : 0 ≤ p) (hp4 : p ≤ (d : ℤ)) (hq0 : 0 ≤ q) (hq4 : q ≤ (d : ℤ)) :
    Nonempty (W p q (p + q) ≃ₗ[R] W ((d : ℤ) - p) ((d : ℤ) - q) (2 * (d : ℤ) - p - q)) := by
  have congrW : ∀ {a a' b b' n n' : ℤ}, a = a' → b = b' → n = n' →
      Nonempty (W a b n ≃ₗ[R] W a' b' n') := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    exact ⟨LinearEquiv.refl _ _⟩
  have piece : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → Nonempty (V a.toNat b.toNat ≃ₗ[R] W a b (a + b)) := by
    intro a b ha hb
    obtain ⟨u⟩ := toW a.toNat b.toNat
    obtain ⟨v⟩ := congrW (a := (a.toNat : ℤ)) (a' := a) (b := (b.toNat : ℤ)) (b' := b)
      (n := ((a.toNat + b.toNat : ℕ) : ℤ)) (n' := a + b)
      (Int.toNat_of_nonneg ha) (Int.toNat_of_nonneg hb)
      (by push_cast; rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb])
    exact ⟨u.trans v⟩
  obtain ⟨u⟩ := piece p q hp0 hq0
  obtain ⟨w⟩ := pd p q hp0 hp4 hq0 hq4
  obtain ⟨v⟩ := piece ((d : ℤ) - p) ((d : ℤ) - q) (by omega) (by omega)
  obtain ⟨c⟩ := congrW (a := (d : ℤ) - p) (a' := (d : ℤ) - p) (b := (d : ℤ) - q) (b' := (d : ℤ) - q)
    (n := ((d : ℤ) - p) + ((d : ℤ) - q)) (n' := 2 * (d : ℤ) - p - q) rfl rfl (by ring)
  exact ⟨u.symm.trans (w.trans (v.trans c))⟩

/-- Poincare duality between smooth-form Hodge components gives the duality of Hodge pieces. -/
theorem hodgePiece_dual_nonempty
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)]
    (pd : ∀ p q : ℤ, 0 ≤ p → p ≤ (d : ℤ) → 0 ≤ q → q ≤ (d : ℤ) →
      Nonempty ((deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p.toNat q.toNat ≃ₗ[ℂ]
        (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 ((d : ℤ) - p).toNat ((d : ℤ) - q).toNat))
    (p q : ℤ) (hp0 : 0 ≤ p) (hp4 : p ≤ (d : ℤ)) (hq0 : 0 ≤ q) (hq4 : q ≤ (d : ℤ)) :
    Nonempty (hodgePiece X p q (p + q) ≃ₗ[ℂ]
      hodgePiece X ((d : ℤ) - p) ((d : ℤ) - q) (2 * (d : ℤ) - p - q)) :=
  pieces_dual_nonempty
    (V := fun p q => (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q)
    (W := fun a b n => hodgePiece X a b n)
    d (deRhamClass_hodgePiece_nonempty X d) pd p q hp0 hp4 hq0 hq4

/-- If the diagonal Hodge piece in degree `2a` is one-dimensional and everything, then so is
singular cohomology in degree `2a`, and its smooth-form Hodge component is everything. -/
theorem singular_of_hodgePiece
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X)] (a : ℕ)
    (hrank : Module.finrank ℂ (hodgePiece X (a : ℤ) (a : ℤ) ((a + a : ℕ) : ℤ)) = 1)
    (htop : hodgePiece X (a : ℤ) (a : ℤ) ((a + a : ℕ) : ℤ) = ⊤) :
    Module.finrank ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (a + a)).obj (Opposite.op (TopCat.of (ComplexPoint X)))) = 1 ∧
    (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 a a = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := hodgeComponent_hodgePiece_comparison X 4
  have hmap := hΦ a a
  rw [htop] at hmap hrank
  refine ⟨(LinearEquiv.finrank_eq (Φ (a + a))).trans (by simpa using hrank), ?_⟩
  refine eq_top_iff.2 fun x _ => ?_
  have hx : Φ (a + a) x ∈ Submodule.map (Φ (a + a)).toLinearMap
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 a a) := by
    rw [hmap]
    trivial
  obtain ⟨y, hy, hyx⟩ := hx
  exact (Φ (a + a)).injective hyx ▸ hy

/-- Assembly of the low-degree Hodge table: coherent dimensions, the Dolbeault comparison, the
comparison of Hodge components with Hodge pieces, conjugation and Poincare duality give the
one-dimensional diagonal cohomology in degrees 0, 2, 6 and 8. -/
theorem hodge_dimensions_of_inputs
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom] [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X)]
    (h0 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) q
      if q = 0 then
        Module.finrank ℂ
          (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) = 1
      else
        Subsingleton (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q))
    (h1 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology
        (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
          (X.left).relativeDifferentials ℂ) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q
      if q = 1 ∨ q = 3 then
        Module.finrank ℂ (Cohomology
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q) = 1
      else
        Subsingleton (Cohomology
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
            (X.left).relativeDifferentials ℂ) q))
    (pd : ∀ p q : ℤ, 0 ≤ p → p ≤ 4 → 0 ≤ q → q ≤ 4 →
      Nonempty ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 p.toNat q.toNat ≃ₗ[ℂ]
        (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 (4 - p).toNat (4 - q).toNat)) :
    ∀ a : ℕ, a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 →
      Module.finrank ℂ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (a + a)).obj (Opposite.op (TopCat.of (ComplexPoint X)))) = 1 ∧
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 a a = ⊤ := by
  have table := hodge_realization_low_degrees X h0
    (fun q _ => (coherent_hodgePiece_nonempty X q).1.some) h1
    (fun q _ => (coherent_hodgePiece_nonempty X q).2.some)
    (fun p q _ _ _ _ => Classical.choose (hodgePiece_conj_nonempty X p q (p + q)))
    (fun p q h1 h2 h3 h4 => (hodgePiece_dual_nonempty X 4 pd p q h1 h2 h3 h4).some)
  obtain ⟨⟨r0, t0⟩, ⟨r1, t1⟩, ⟨r3, t3⟩, ⟨r4, t4⟩⟩ := table
  rintro a (rfl | rfl | rfl | rfl)
  · exact singular_of_hodgePiece X 0 (by simpa using r0) (by simpa using t0)
  · exact singular_of_hodgePiece X 1 (by simpa using r1) (by simpa using t1)
  · exact singular_of_hodgePiece X 3 (by simpa using r3) (by simpa using t3)
  · exact singular_of_hodgePiece X 4 (by simpa using r4) (by simpa using t4)

end HodgeAtoms
