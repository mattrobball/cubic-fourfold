module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Grade
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Cohomology of the structure sheaf and the twists by -1 and -3 on a smooth cubic
fourfold. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology"]
theorem cubicHypersurface_lineBundle_cohomology :
    ∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hSmooth : Smooth
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom),
      let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
      letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
      let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
      let OX0 : X.left.Modules :=
        (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        𝒜 (0 : ℤ))
      let OXneg1 : X.left.Modules :=
        (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        𝒜 (-1 : ℤ))
      let OXneg3 : X.left.Modules :=
        (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        𝒜 (-3 : ℤ))
      Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OX0 0 ≃ₗ[ℂ] ℂ) ∧
        (∀ q : ℕ, 0 < q →
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OX0 q)) ∧
        (∀ q : ℕ,
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OXneg1 q)) ∧
        Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OXneg3 4 ≃ₗ[ℂ] ℂ) ∧
        (∀ q : ℕ, q ≠ 4 →
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OXneg3 q)) := by
  intro F hF hhom _hSmooth
  let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P : Scheme := Proj A
  let X : Scheme := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let i : X ⟶ P := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  let p : P ⟶ Spec (.of ℂ) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
  letI : P.Over (Spec (.of ℂ)) := ⟨p⟩
  letI : X.Over (Spec (.of ℂ)) :=
    ⟨(«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom⟩
  have hClosed : IsClosedImmersion i :=
    HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hOver : i.IsOver (Spec (.of ℂ)) := by
    obtain ⟨e, he⟩ := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
    have hfact := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom e he
    rw [he] at hfact
    exact ⟨hfact⟩
  letI : IsClosedImmersion i := hClosed
  letI : i.IsOver (Spec (.of ℂ)) := hOver
  obtain ⟨hcomp0, hSeq0⟩ :=
    cubicHypersurfaceTwistExactSequence F hF hhom 0
  obtain ⟨hcompNeg1, hSeqNeg1⟩ :=
    cubicHypersurfaceTwistExactSequence F hF hhom (-1)
  obtain ⟨hcompNeg3, hSeqNeg3⟩ :=
    cubicHypersurfaceTwistExactSequence F hF hhom (-3)
  have hAmb0 := projective_space_monomial_cohomology (0 : ℤ)
  have hAmbNeg3 := projective_space_monomial_cohomology (-3 : ℤ)
  have hAmbNeg1 := projective_space_monomial_cohomology (-1 : ℤ)
  have hAmbNeg4 := projective_space_monomial_cohomology (-4 : ℤ)
  have hAmbNeg6 := projective_space_monomial_cohomology (-6 : ℤ)
  have hR0 : Nonempty (ℂ ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) := by
    refine ⟨{
      toFun := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 6) c⟩
      invFun := fun f ↦ f.1.coeff 0
      left_inv := fun c ↦ MvPolynomial.coeff_zero_C c
      right_inv := fun f ↦ Subtype.ext
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 6)).mpr f.2)).symm
      map_add' := fun a b ↦ Subtype.ext (map_add (MvPolynomial.C) a b)
      map_smul' := fun r x ↦ Subtype.ext (by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul])
    }⟩
  have hH5Neg6 : Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf A (-6 : ℤ)) 5 ≃ₗ[ℂ] ℂ) := by
    obtain ⟨b, -⟩ := (projective_space_monomial_cohomology (-6 : ℤ)).2.2.2.2.1
    let a0 : {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = 6} :=
      ⟨fun _ ↦ 1, fun i ↦ by norm_num, by simp [Finset.sum_const]⟩
    have hsing : ∀ x : {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = 6}, x = a0 := by
      intro x
      apply Subtype.ext
      funext i
      have hpos : ∀ j, 0 < x.1 j := x.2.1
      have hsum : ∑ j : Fin 6, x.1 j = 6 := x.2.2
      have h0 : ∑ j : Fin 6, (x.1 j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum]
        simp [Finset.sum_const]
      have hge : ∀ j, 0 ≤ x.1 j - 1 := fun j ↦ by have := hpos j; omega
      have heq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ hge j)).mp h0
      have hi := heq i (Finset.mem_univ i)
      show x.1 i = 1
      omega
    have hrange : Set.range b = {b a0} := by
      apply Set.Subset.antisymm
      · rintro y ⟨x, rfl⟩
        rw [hsing x]
        exact Set.mem_singleton (b a0)
      · exact Set.singleton_subset_iff.mpr ⟨a0, rfl⟩
    have hv : b a0 ≠ 0 := Module.Basis.ne_zero b a0
    have hspan : Submodule.span ℂ ({b a0} : Set _) = ⊤ := by
      rw [← hrange, Module.Basis.span_eq]
    let φ : ℂ →ₗ[ℂ] TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A (-6 : ℤ)) 5 :=
      { toFun := fun c ↦ c • b a0
        map_add' := fun x y ↦ add_smul x y _
        map_smul' := fun r x ↦ mul_smul r x _ }
    have hbij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        have hxy' : x • b a0 = y • b a0 := hxy
        have hsub : (x - y) • b a0 = 0 := by
          rw [sub_smul, hxy', sub_self]
        have h0 : x - y = 0 := by
          rcases smul_eq_zero.mp hsub with h | h
          · exact h
          · exact absurd h hv
        exact sub_eq_zero.mp h0
      · intro x
        have hx : x ∈ Submodule.span ℂ ({b a0} : Set _) := by
          rw [hspan]
          exact Submodule.mem_top
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨c, hc⟩
    exact ⟨(LinearEquiv.ofBijective φ hbij).symm⟩
  -- Ambient vanishing helpers from `projective_space_monomial_cohomology`.
  have amb_mid : ∀ (k : ℤ) (q : ℕ), 0 < q → q < 5 →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A k) q) := by
    intro k q h1 h2
    exact (projective_space_monomial_cohomology k).2.2.1 q h1 h2
  have amb_high : ∀ (k : ℤ) (q : ℕ), 5 < q →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A k) q) := by
    intro k q h
    exact (projective_space_monomial_cohomology k).2.2.2.1 q h
  have amb_zero_neg : ∀ (k : ℤ), k < 0 →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A k) 0) := by
    intro k hk
    exact (projective_space_monomial_cohomology k).2.1 hk
  have amb_five_neg : ∀ (k : ℤ), (-6 : ℤ) < k →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A k) 5) := by
    intro k hk
    exact ((projective_space_monomial_cohomology k).2.2.2.2.2 hk).2
  have amb_all_neg : ∀ (k : ℤ), k < 0 → (-6 : ℤ) < k →
      ∀ q : ℕ, Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A k) q) := by
    intro k hk0 hk6 q
    by_cases h0 : q = 0
    · subst h0
      exact amb_zero_neg k hk0
    by_cases h5 : q = 5
    · subst h5
      exact amb_five_neg k hk6
    by_cases hmid : 0 < q ∧ q < 5
    · exact amb_mid k q hmid.1 hmid.2
    have hpos : 0 < q := Nat.pos_of_ne_zero h0
    have hge : 5 < q := by omega
    exact amb_high k q hge
  have hOPneg3 : ∀ q : ℕ, Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf A (-3 : ℤ)) q) :=
    amb_all_neg (-3) (by norm_num) (by norm_num)
  have hOPneg1 : ∀ q : ℕ, Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf A (-1 : ℤ)) q) :=
    amb_all_neg (-1) (by norm_num) (by norm_num)
  have hOPneg4 : ∀ q : ℕ, Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf A (-4 : ℤ)) q) :=
    amb_all_neg (-4) (by norm_num) (by norm_num)
  have hOP0pos : ∀ q : ℕ, 0 < q →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A (0 : ℤ)) q) := by
    intro q hq
    by_cases h5 : q = 5
    · subst h5
      exact amb_five_neg 0 (by norm_num)
    by_cases hmid : q < 5
    · exact amb_mid 0 q hq hmid
    have hge : 5 < q := by omega
    exact amb_high 0 q hge
  have hOPneg6 : ∀ q : ℕ, q ≠ 5 →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf A (-6 : ℤ)) q) := by
    intro q hq5
    by_cases h0 : q = 0
    · subst h0
      exact amb_zero_neg (-6) (by norm_num)
    by_cases hmid : 0 < q ∧ q < 5
    · exact amb_mid (-6) q hmid.1 hmid.2
    have hpos : 0 < q := Nat.pos_of_ne_zero h0
    have hge : 5 < q := by omega
    exact amb_high (-6) q hge
  obtain ⟨eR⟩ := hR0
  obtain ⟨eH5⟩ := hH5Neg6
  have hamb0 : Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf A (0 : ℤ)) 0 ≃ₗ[ℂ] ℂ) := by
    obtain ⟨e, -⟩ := (projective_space_monomial_cohomology (0 : ℤ)).1 (by norm_num)
    exact ⟨e.symm.trans eR.symm⟩
  obtain ⟨eAmb0⟩ := hamb0
  let g0 : (Proj.twistingSheaf A (0 : ℤ)) ⟶
      ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (0 : ℤ)))) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _
  -- Pushforward vanishing for the quotient terms.
  have hPush0 : ∀ q : ℕ, 0 < q →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (((Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (0 : ℤ))))) q) := by
    intro q hq
    exact subsingleton_cohomology_X₃ hSeq0 q (q + 1) rfl (hOP0pos q hq) (hOPneg3 (q + 1))
  have hPushNeg1 : ∀ q : ℕ,
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (((Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (-1 : ℤ))))) q) := by
    intro q
    exact subsingleton_cohomology_X₃ hSeqNeg1 q (q + 1) rfl (hOPneg1 q) (hOPneg4 (q + 1))
  have hPushNeg3 : ∀ q : ℕ, q ≠ 4 →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (((Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (-3 : ℤ))))) q) := by
    intro q hq
    exact subsingleton_cohomology_X₃ hSeqNeg3 q (q + 1) rfl (hOPneg3 q)
      (hOPneg6 (q + 1) (by omega))
  -- Transfer vanishing to the hypersurface via the closed-immersion comparison.
  have hOX0 : ∀ q : ℕ, 0 < q →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (0 : ℤ))) q) := by
    intro q hq
    have h := hPush0 q hq
    exact (AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
      (f := i) ℂ _ q).symm.toEquiv.subsingleton
  have hOXneg1 : ∀ q : ℕ,
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (-1 : ℤ))) q) := by
    intro q
    have h := hPushNeg1 q
    exact (AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
      (f := i) ℂ _ q).symm.toEquiv.subsingleton
  have hOXneg3 : ∀ q : ℕ, q ≠ 4 →
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (-3 : ℤ))) q) := by
    intro q hq
    have h := hPushNeg3 q hq
    exact (AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
      (f := i) ℂ _ q).symm.toEquiv.subsingleton
  -- `H⁰` of the structure sheaf is `ℂ`.
  have hg0bij : Function.Bijective
      (Scheme.Modules.cohomologyMapBaseLinear ℂ P g0 0) := by
    rw [coe_cohomologyMapBaseLinear]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyMap hSeq0 0 x).1 hx
      have hsub := hOPneg3 0
      have hy : y = 0 := @Subsingleton.elim _ hsub y 0
      rw [hy, map_zero]
    · exact cohomologyMap_surjective hSeq0 0 1 rfl (hOPneg3 1)
  have hH0 : Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (0 : ℤ))) 0 ≃ₗ[ℂ] ℂ) := by
    refine ⟨((AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
      (f := i) ℂ _ 0).symm.trans
      ((LinearEquiv.ofBijective _ hg0bij).symm.trans eAmb0))⟩
  -- `H⁴` of `𝒪_X(-3)` is `ℂ`.
  have hδbij : Function.Bijective
      (cohomologyδBaseLinear ℂ P hSeqNeg3 4 5 rfl) := by
    rw [coe_cohomologyδBaseLinear]
    exact cohomologyδ_bijective hSeqNeg3 4 5 rfl (hOPneg3 4) (hOPneg3 5)
  have hH4 : Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback i).obj (Proj.twistingSheaf A (-3 : ℤ))) 4 ≃ₗ[ℂ] ℂ) := by
    refine ⟨((AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
      (f := i) ℂ _ 4).symm.trans
      ((LinearEquiv.ofBijective _ hδbij).trans eH5))⟩
  exact ⟨hH0, hOX0, hOXneg1, hH4, hOXneg3⟩

end HodgeAtoms
