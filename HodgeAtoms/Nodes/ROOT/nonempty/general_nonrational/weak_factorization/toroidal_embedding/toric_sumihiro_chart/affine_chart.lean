module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.monomial_localization
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.chart_at_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.cone_of_functionals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.semigroup_of_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_translation
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# The affine toric chart at a point of a scheme with a torus action
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

local notation "𝐃[" G "]" => Scheme.asOver (Spec (CommRingCat.of (MonoidAlgebra ℂ G))) 𝐒

namespace HodgeAtoms

/-- A finitely generated semigroup of characters has a ring of finite type. -/
private theorem finiteType_of_fg {M : Type} [AddCommGroup M] (S : AddSubmonoid M)
    (hS : AddMonoid.FG S) : Algebra.FiniteType ℂ (MonoidAlgebra ℂ (Multiplicative S)) := by
  have h1 : Monoid.FG (Multiplicative S) := AddMonoid.fg_iff_mul_fg.1 hS
  infer_instance

/-- The generic point of a scheme with an open subscheme `Spec R` is given by a homomorphism from `R`
to the function field. -/
private theorem exists_functionField_hom {X : Scheme.{0}} [IsIntegral X] {R : Type} [CommRing R]
    [Nontrivial R] (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] :
    ∃ ρ : R →+* X.functionField,
      Spec.map (CommRingCat.ofHom ρ) ≫ j = X.fromSpecStalk (genericPoint X) := by
  have hne : Nonempty (Spec (CommRingCat.of R)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum R))
  have hη : genericPoint X ∈ Set.range j :=
    ((genericPoint_spec X).mem_open_set_iff j.isOpenEmbedding.isOpen_range).2
      (by simpa using Set.range_nonempty j)
  have h1 : Set.range (X.fromSpecStalk (genericPoint X)) ⊆ Set.range j := by
    rw [Scheme.range_fromSpecStalk]
    intro x hx
    have h2 : x = genericPoint X :=
      (hx.antisymm ((genericPoint_spec X).specializes trivial)).eq
    exact h2 ▸ hη
  refine ⟨(Spec.preimage (IsOpenImmersion.lift j (X.fromSpecStalk (genericPoint X)) h1)).hom, ?_⟩
  exact (congrArg (· ≫ j) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)

/-- An additive map from the dual of a lattice to the integers is the evaluation at a point of the
lattice. -/
private theorem exists_eval_eq {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (φ : (N →+ ℤ) →+ ℤ) : ∃ n : N, ∀ m : N →+ ℤ, φ m = m n := by
  obtain ⟨n, hn⟩ := (Module.evalEquiv ℤ N).surjective
    ((φ.comp (AddMonoidHom.ofClass
      (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm)).toIntLinearMap)
  refine ⟨n, fun m => ?_⟩
  have h1 := congrArg (fun k => k ((addMonoidHomLequivInt (A := N) (B := ℤ) ℤ) m)) hn
  exact h1.symm

/-- Let a torus with character lattice `N →+ ℤ` act on a normal integral separated scheme `X` of
finite type over `ℂ` which contains the torus equivariantly as an open subscheme. Then every point
`q` of `X` has an open neighbourhood which is the affine toric scheme of a strongly convex rational
polyhedral cone, compatibly with the torus, and the characters of the cone which vanish at `q` are
exactly those which are not invertible. -/
theorem exists_affineToricScheme_chart {N V : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : TauCeti.Toric.IsIntegralLattice i) (X : Over 𝐒) [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X.left] [ModObj 𝐃[Multiplicative (N →+ ℤ)] X]
    (j : 𝐃[Multiplicative (N →+ ℤ)] ⟶ X) [IsOpenImmersion j.left]
    (hj : (𝐃[Multiplicative (N →+ ℤ)] ◁ j) ≫ (γ[𝐃[Multiplicative (N →+ ℤ)], X] : 𝐃[Multiplicative (N →+ ℤ)] ⊗ X ⟶ X) =
      μ[𝐃[Multiplicative (N →+ ℤ)]] ≫ j)
    (q : X.left) :
    ∃ (σ : PointedCone ℝ V) (h : TauCeti.Toric.affineToricScheme hi σ ⟶ X.left)
      (p : TauCeti.Toric.affineToricScheme hi σ), TauCeti.Toric.IsToricCone i σ ∧
      IsOpenImmersion h ∧ Spec.map (CommRingCat.ofHom
        (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).toRingHom) ≫ h = j.left ∧
      h p = q ∧ ∀ m : TauCeti.Toric.dualSemigroup hi σ,
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p.asIdeal ↔
          -m.1 ∉ TauCeti.Toric.dualSemigroup hi σ := by
  have hfree : Module.Free ℤ (N →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have hfin : Module.Finite ℤ (N →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm
  have hloc : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hcomp : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hnoeth : IsNoetherian X.left := {}
  have hsep : X.left.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  obtain ⟨τ, hτ⟩ := exists_torus_translations X j hj
  let j' : Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)))) ⟶ X.left := j.left
  have hj' : IsOpenImmersion j' := ‹IsOpenImmersion j.left›
  obtain ⟨ρ, hι⟩ := exists_functionField_hom j'
  have hjs : j' ≫ X.hom = Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (N →+ ℤ))))) := Over.w j
  obtain ⟨Φ, hΦ⟩ := exists_finset_mem_range_stalk_iff j' ρ hι q
  classical
  choose ev hev using fun φ : (N →+ ℤ) →+ ℤ => exists_eval_eq φ
  let S : AddSubmonoid (N →+ ℤ) :=
    { carrier := {m | ∀ n ∈ Φ.image ev, 0 ≤ m n}
      add_mem' := fun ha hb n hn => add_nonneg (ha n hn) (hb n hn)
      zero_mem' := fun _ _ => le_rfl }
  have hSι : ∀ m : N →+ ℤ, m ∈ S ↔ ρ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∈
      (algebraMap (X.left.presheaf.stalk q) X.left.functionField).range := by
    intro m
    rw [hΦ]
    constructor
    · intro hm φ hφ
      rw [hev]
      exact hm _ (Finset.mem_image_of_mem _ hφ)
    · intro hm n hn
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hn
      rw [← hev]
      exact hm φ hφ
  obtain ⟨σ, hσ, hσS⟩ := exists_isToricCone_dualSemigroup_eq hi S (Φ.image ev) (fun m => Iff.rfl)
    (fun m => by
      obtain ⟨a, ha, hma⟩ := exists_monomial_mem_range_stalk X.hom j' hjs τ hτ ρ hι q
        (Multiplicative.ofAdd m)
      refine ⟨a.toAdd, (hSι _).2 ha, (hSι _).2 ?_⟩
      rw [add_comm]
      exact hma)
  have hft := finiteType_of_fg _ (hσ.fg_dualSemigroup hi)
  obtain ⟨h, p, hh, hκ, hp, hpm⟩ := exists_isOpenImmersion_spec_of_point X.hom j' hjs τ hτ ρ hι
    q (TauCeti.Toric.dualSemigroup hi σ) (fun m => by rw [hσS]; exact hSι m)
  exact ⟨σ, h, p, hσ, hh, hκ, hp, hpm⟩

end HodgeAtoms
