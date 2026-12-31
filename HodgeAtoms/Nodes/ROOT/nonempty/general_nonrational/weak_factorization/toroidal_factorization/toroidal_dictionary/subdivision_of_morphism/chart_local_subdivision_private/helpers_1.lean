module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_0
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Regular

import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Topology.Maps.Basic
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import StacksFrontier.CategoryTheory.Monoidal.MonObjImagePoint
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.Boundary
import TauCeti.Geometry.Toric.Algebraic.Cone.Inf
import TauCeti.Geometry.Toric.Algebraic.DenseTorus
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.Normal
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Coordinate model, diagonal scaling, and divisor shrinking helpers for `chart_local_subdivision`
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Multiplicative TopologicalSpace
open scoped TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms.ChartLocalSubdivision

/-! ### Helper 5: Torus translates of an open neighborhood of the closed orbit cover `𝔸^idx × 𝔾ₘ^m` -/

/-- Diagonal scaling `ℂ`-algebra automorphism on
`MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)`. -/
private noncomputable def diagonalScaleEquiv (idx : Type) [Fintype idx] (m : ℕ)
    (c : (idx → ℂˣ) × (Fin m → ℂˣ)) :
    (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ≃ₐ[ℂ]
    (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) :=
  Algebra.TensorProduct.congr
    (AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (fun r => (c.1 r : ℂ) • MvPolynomial.X r))
      (MvPolynomial.aeval (fun r => ((c.1 r : ℂ)⁻¹) • MvPolynomial.X r))
      (by apply MvPolynomial.algHom_ext; intro r; simp [smul_smul, Units.ne_zero])
      (by apply MvPolynomial.algHom_ext; intro r; simp [smul_smul, Units.ne_zero]))
    (AlgEquiv.ofAlgHom
      (AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) (Fin m →₀ ℤ)
        { toFun := fun g => AddMonoidAlgebra.single (toAdd g)
            (∏ j : Fin m, (c.2 j : ℂ) ^ ((toAdd g) j))
          map_one' := by simp [AddMonoidAlgebra.one_def]
          map_mul' := fun g₁ g₂ => by
            simp only [toAdd_mul, Finsupp.add_apply, AddMonoidAlgebra.single_mul_single]
            congr 1; rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ => zpow_add₀ (c.2 j).ne_zero _ _ })
      (AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) (Fin m →₀ ℤ)
        { toFun := fun g => AddMonoidAlgebra.single (toAdd g)
            (∏ j : Fin m, ((c.2 j : ℂ)⁻¹) ^ ((toAdd g) j))
          map_one' := by simp [AddMonoidAlgebra.one_def]
          map_mul' := fun g₁ g₂ => by
            simp only [toAdd_mul, Finsupp.add_apply, AddMonoidAlgebra.single_mul_single]
            congr 1; rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ => zpow_add₀ (inv_ne_zero (c.2 j).ne_zero) _ _ })
      (by
        apply AddMonoidAlgebra.algHom_ext
        · intro g
          simp only [AlgHom.comp_apply, AlgHom.id_apply, AddMonoidAlgebra.lift_single,
            one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, ← Finset.prod_mul_distrib]
          have : (∏ j : Fin m, ((c.2 j : ℂ)⁻¹) ^ (g j) * (c.2 j : ℂ) ^ (g j)) = 1 :=
            Finset.prod_eq_one fun j _ => by
              rw [← mul_zpow, inv_mul_cancel₀ (c.2 j).ne_zero, one_zpow]
          simpa only [mul_one] using congrArg (AddMonoidAlgebra.single g) this
        · exact Subsingleton.elim _ _)
      (by
        apply AddMonoidAlgebra.algHom_ext
        · intro g
          simp only [AlgHom.comp_apply, AlgHom.id_apply, AddMonoidAlgebra.lift_single,
            one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, ← Finset.prod_mul_distrib]
          have : (∏ j : Fin m, (c.2 j : ℂ) ^ (g j) * ((c.2 j : ℂ)⁻¹) ^ (g j)) = 1 :=
            Finset.prod_eq_one fun j _ => by
              rw [← mul_zpow, mul_inv_cancel₀ (c.2 j).ne_zero, one_zpow]
          simpa only [mul_one] using congrArg (AddMonoidAlgebra.single g) this
        · exact Subsingleton.elim _ _))

/-- For an open subset `U` of `Spec (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))`
containing a closed point `yq` at which every affine coordinate `X r` vanishes, the translates of
`U` under all diagonal scaling automorphisms cover the entire spectrum. -/
private theorem diagonal_translates_cover_affineSpace_prod_torus
    {idx : Type} [Fintype idx] [DecidableEq idx] (m : ℕ)
    (U : Set (Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)))))
    (hU : IsOpen U)
    (yq : Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))))
    (hyq_cl : IsClosed ({yq} : Set _))
    (hyq_U : yq ∈ U)
    (hyq_zero : ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈ yq.asIdeal) :
    ∀ y : Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))),
      ∃ c : (idx → ℂˣ) × (Fin m → ℂˣ),
        Spec.map (CommRingCat.ofHom (diagonalScaleEquiv idx m c).toRingHom) y ∈ U := by
  let R := MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let scale : (idx → ℂˣ) × (Fin m → ℂˣ) → (R ≃ₐ[ℂ] R) := diagonalScaleEquiv idx m
  have hscale_tmul : ∀ (c : (idx → ℂˣ) × (Fin m → ℂˣ))
      (p : MvPolynomial idx ℂ) (q : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)),
      scale c (p ⊗ₜ[ℂ] q) =
        MvPolynomial.aeval (fun r => (c.1 r : ℂ) • MvPolynomial.X r) p ⊗ₜ[ℂ]
          (AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) (Fin m →₀ ℤ)
            { toFun := fun g => AddMonoidAlgebra.single (toAdd g)
                (∏ j : Fin m, (c.2 j : ℂ) ^ ((toAdd g) j))
              map_one' := by simp [AddMonoidAlgebra.one_def]
              map_mul' := fun g₁ g₂ => by
                simp only [toAdd_mul, Finsupp.add_apply, AddMonoidAlgebra.single_mul_single]
                congr 1
                rw [← Finset.prod_mul_distrib]
                apply Finset.prod_congr rfl
                intro j _
                exact zpow_add₀ (c.2 j).ne_zero _ _ } q) := by
    intro c p q
    rfl
  have hscale_comp : ∀ c₁ c₂ : (idx → ℂˣ) × (Fin m → ℂˣ),
      (scale c₂).toAlgHom.comp (scale c₁).toAlgHom =
        (scale (fun r => c₁.1 r * c₂.1 r, fun j => c₁.2 j * c₂.2 j)).toAlgHom := by
    intro c₁ c₂
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      intro r
      change scale c₂ (scale c₁ (MvPolynomial.X r ⊗ₜ[ℂ] 1)) =
        scale (fun r => c₁.1 r * c₂.1 r, fun j => c₁.2 j * c₂.2 j) (MvPolynomial.X r ⊗ₜ[ℂ] 1)
      rw [hscale_tmul, hscale_tmul, hscale_tmul]
      simp only [MvPolynomial.aeval_X, map_one, map_smul, smul_smul, Units.val_mul]
    · apply AddMonoidAlgebra.algHom_ext
      · intro g
        change scale c₂ (scale c₁ (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)) =
          scale (fun r => c₁.1 r * c₂.1 r, fun j => c₁.2 j * c₂.2 j)
            (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)
        rw [hscale_tmul, hscale_tmul, hscale_tmul]
        simp only [map_one, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.smul_single]
        congr 2
        rw [smul_eq_mul, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [Units.val_mul, mul_zpow]
      · exact Subsingleton.elim _ _
  have hscale_one : (scale (fun _ => 1, fun _ => 1)).toAlgHom = AlgHom.id ℂ R := by
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      intro r
      change scale (fun _ => 1, fun _ => 1) (MvPolynomial.X r ⊗ₜ[ℂ] 1) = MvPolynomial.X r ⊗ₜ[ℂ] 1
      rw [hscale_tmul]
      simp only [MvPolynomial.aeval_X, Units.val_one, one_smul, map_one]
    · apply AddMonoidAlgebra.algHom_ext
      · intro g
        change scale (fun _ => 1, fun _ => 1) (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1) =
          1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1
        rw [hscale_tmul]
        simp only [map_one, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, Units.val_one, one_zpow, Finset.prod_const_one]
      · exact Subsingleton.elim _ _
  let W : Set (Spec (CommRingCat.of R)) :=
    ⋃ c : (idx → ℂˣ) × (Fin m → ℂˣ),
      (Spec.map (CommRingCat.ofHom (scale c).toRingHom)) ⁻¹' U
  have hW_open : IsOpen W := isOpen_iUnion fun c => hU.preimage (Spec.map _).continuous
  have hW_inv : ∀ (c : (idx → ℂˣ) × (Fin m → ℂˣ)) (z : Spec (CommRingCat.of R)),
      z ∈ Wᶜ → Spec.map (CommRingCat.ofHom (scale c).toRingHom) z ∈ Wᶜ := by
    intro c z hz hmem
    apply hz
    simp only [W, Set.mem_iUnion, Set.mem_preimage] at hmem ⊢
    obtain ⟨c', hc'⟩ := hmem
    refine ⟨(fun r => c'.1 r * c.1 r, fun j => c'.2 j * c.2 j), ?_⟩
    have hpt : Spec.map (CommRingCat.ofHom (scale (fun r => c'.1 r * c.1 r, fun j => c'.2 j * c.2 j)).toRingHom) z =
        Spec.map (CommRingCat.ofHom (scale c').toRingHom)
          (Spec.map (CommRingCat.ofHom (scale c).toRingHom) z) := by
      apply PrimeSpectrum.ext
      change Ideal.comap (scale _).toRingHom z.asIdeal =
        Ideal.comap (scale c').toRingHom (Ideal.comap (scale c).toRingHom z.asIdeal)
      rw [Ideal.comap_comap]
      congr 1
      exact (congrArg AlgHom.toRingHom (hscale_comp c' c)).symm
    rwa [hpt]
  suffices hW_univ : W = Set.univ by
    intro y
    have hy : y ∈ W := hW_univ.symm ▸ Set.mem_univ y
    simpa [W] using hy
  by_contra hne
  have hWc_ne : Wᶜ.Nonempty := Set.nonempty_compl.mpr hne
  have : Algebra.FiniteType ℂ R := by
    let φ : MvPolynomial (idx ⊕ (Fin m ⊕ Fin m)) ℂ →ₐ[ℂ] R :=
      MvPolynomial.aeval (Sum.elim
        (fun r => MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)))
        (Sum.elim
          (fun j => (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℂ))
          (fun j => (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-1 : ℤ)) (1 : ℂ))))
    have hsurj : Function.Surjective φ := by
      have hleft : ∀ p : MvPolynomial idx ℂ, ∃ q, φ q = p ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) := by
        intro p
        refine ⟨MvPolynomial.rename Sum.inl p, ?_⟩
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, MvPolynomial.C_eq_smul_one,
            ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def,
            ← Algebra.algebraMap_eq_smul_one]
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, TensorProduct.add_tmul]
        | mul_X p r ih =>
          rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inl,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hright : ∀ x : AddMonoidAlgebra ℂ (Fin m →₀ ℤ),
          ∃ q, φ q = (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] x := by
        intro x
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero]⟩
        | add x₁ x₂ ih₁ ih₂ =>
          obtain ⟨q₁, hq₁⟩ := ih₁; obtain ⟨q₂, hq₂⟩ := ih₂
          exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, TensorProduct.tmul_add]⟩
        | single g r =>
          suffices ∃ q, φ q = (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g (1 : ℂ) by
            obtain ⟨q, hq⟩ := this
            refine ⟨r • q, ?_⟩
            rw [map_smul, hq, ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          induction g using Finsupp.induction with
          | zero => exact ⟨1, by rw [map_one, ← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]⟩
          | single_add j a g' hj ha ih =>
            clear ha
            obtain ⟨p', hp'⟩ := ih
            have hsingle : ∃ q, φ q = (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
                AddMonoidAlgebra.single (Finsupp.single j a) (1 : ℂ) := by
              induction a using Int.induction_on with
              | zero =>
                exact ⟨1, by rw [Finsupp.single_zero, map_one, ← AddMonoidAlgebra.one_def,
                  Algebra.TensorProduct.one_def]⟩
              | succ n ihn =>
                obtain ⟨q, hq⟩ := ihn
                refine ⟨q * MvPolynomial.X (Sum.inr (Sum.inl j)), ?_⟩
                rw [map_mul, hq, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl,
                  Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
                  one_mul, ← Finsupp.single_add]
              | pred n ihn =>
                obtain ⟨q, hq⟩ := ihn
                refine ⟨q * MvPolynomial.X (Sum.inr (Sum.inr j)), ?_⟩
                rw [map_mul, hq, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inr,
                  Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
                  one_mul, ← Finsupp.single_add, sub_eq_add_neg]
            obtain ⟨q, hq⟩ := hsingle
            refine ⟨q * p', ?_⟩
            rw [map_mul, hq, hp', Algebra.TensorProduct.tmul_mul_tmul, one_mul,
              AddMonoidAlgebra.single_mul_single, mul_one]
      intro z
      refine TensorProduct.inductionOn z (fun p x => ?_) (fun z₁ z₂ ih₁ ih₂ => ?_)
      · obtain ⟨q₁, hq₁⟩ := hleft p
        obtain ⟨q₂, hq₂⟩ := hright x
        refine ⟨q₁ * q₂, ?_⟩
        rw [map_mul, hq₁, hq₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · obtain ⟨q₁, hq₁⟩ := ih₁; obtain ⟨q₂, hq₂⟩ := ih₂
        exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]⟩
    exact Algebra.FiniteType.of_surjective φ hsurj
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : JacobsonSpace (Spec (CommRingCat.of R)) :=
    LocallyOfFiniteType.jacobsonSpace (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  obtain ⟨y₀, hy₀_Wc, hy₀_cl⟩ : ∃ y₀ ∈ Wᶜ, IsClosed ({y₀} : Set (Spec (CommRingCat.of R))) := by
    have hcl := JacobsonSpace.closure_inter_closedPoints hW_open.isClosed_compl
    by_contra hemp
    push Not at hemp
    have : Wᶜ ∩ closedPoints (Spec (CommRingCat.of R)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ => hemp x hx1 hx2
    rw [this, closure_empty] at hcl
    exact hWc_ne.ne_empty hcl.symm
  let toAlgHom : ∀ z : Spec (CommRingCat.of R), IsClosed ({z} : Set _) →
      ∃ ev : R →ₐ[ℂ] ℂ, RingHom.ker ev.toRingHom = z.asIdeal := by
    intro z hz
    let pt := (AlgebraicGeometry.pointEquivClosedPoint
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))).symm ⟨z, hz⟩
    let evRing : R →+* ℂ := (Spec.preimage pt.val).hom
    have hspec : pt.val = Spec.map (CommRingCat.ofHom evRing) :=
      (Spec.map_preimage pt.val).symm
    have hcomm : ∀ a : ℂ, evRing (algebraMap ℂ R a) = a := by
      have hcomp : Spec.map (CommRingCat.ofHom (evRing.comp (algebraMap ℂ R))) =
          Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
        rw [show CommRingCat.ofHom (evRing.comp (algebraMap ℂ R)) =
            CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom evRing from rfl,
          Spec.map_comp, ← hspec, pt.property, show CommRingCat.ofHom (RingHom.id ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl,
          Spec.map_id]
      exact fun a => ConcreteCategory.congr_hom (Spec.map_injective hcomp) a
    let ev : R →ₐ[ℂ] ℂ := { evRing with commutes' := hcomm }
    refine ⟨ev, ?_⟩
    have hpt_eq : pt.val (IsLocalRing.closedPoint ℂ) = z :=
      Subtype.ext_iff.mp ((AlgebraicGeometry.pointEquivClosedPoint _).apply_symm_apply ⟨z, hz⟩)
    rw [← hpt_eq, hspec]
    ext x
    change ev x = 0 ↔ x ∈ Ideal.comap ev.toRingHom (IsLocalRing.closedPoint ℂ).asIdeal
    rw [Ideal.mem_comap]
    have hbot : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [hbot, Ideal.mem_bot]
    rfl
  obtain ⟨ev₀, hev₀⟩ := toAlgHom y₀ hy₀_cl
  obtain ⟨evq, hevq⟩ := toAlgHom yq hyq_cl
  let a : idx → ℂ := fun r => ev₀ (MvPolynomial.X r ⊗ₜ[ℂ] 1)
  let b₀ : Fin m → ℂˣ := fun j =>
    Units.mkOfMulEqOne (ev₀ (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) 1))
      (ev₀ (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-1)) 1)) (by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          AddMonoidAlgebra.single_mul_single, one_mul, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one])
  let bq : Fin m → ℂˣ := fun j =>
    Units.mkOfMulEqOne (evq (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) 1))
      (evq (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-1)) 1)) (by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          AddMonoidAlgebra.single_mul_single, one_mul, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one])
  have hev_torus : ∀ (ev : R →ₐ[ℂ] ℂ) (b : Fin m → ℂˣ)
      (_ : ∀ j, (b j : ℂ) = ev (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) 1))
      (g : Fin m →₀ ℤ),
      ev (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1) = ∏ j : Fin m, (b j : ℂ) ^ (g j) := by
    intro ev b hb g
    have hsingle : ∀ (j : Fin m) (k : ℤ),
        ev (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j k) 1) = (b j : ℂ) ^ k := by
      intro j k
      have hneg1 : ev (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-1)) 1) = ((b j)⁻¹ : ℂ) := by
        apply mul_left_cancel₀ (b j).ne_zero
        rw [hb j, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          AddMonoidAlgebra.single_mul_single, one_mul, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one,
          ← hb j, mul_inv_cancel₀ (b j).ne_zero]
      induction k using Int.induction_on with
      | zero =>
        rw [Finsupp.single_zero, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def,
          map_one, zpow_zero]
      | succ n ih =>
        have hmul : (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j ((n : ℤ) + 1)) (1 : ℂ) =
            ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (n : ℤ)) (1 : ℂ)) *
            ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℂ)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
            one_mul, Finsupp.single_add]
        rw [hmul, map_mul, ih, ← hb j, zpow_add₀ (b j).ne_zero, zpow_one]
      | pred n ih =>
        have hmul : (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-(n : ℤ) - 1)) (1 : ℂ) =
            ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-(n : ℤ))) (1 : ℂ)) *
            ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j (-1 : ℤ)) (1 : ℂ)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
            one_mul, ← Finsupp.single_add, sub_eq_add_neg]
        rw [hmul, map_mul, ih, hneg1, sub_eq_add_neg, zpow_add₀ (b j).ne_zero, zpow_neg_one]
    induction g using Finsupp.induction with
    | zero =>
      rw [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one]
      simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one]
    | single_add j k g' hj _ ih =>
      have hmul : (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j k + g') (1 : ℂ) =
          ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j k) (1 : ℂ)) *
          ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g' (1 : ℂ)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single, one_mul]
      rw [hmul, map_mul, hsingle j k, ih]
      have hprod : ∏ i : Fin m, (b i : ℂ) ^ ((Finsupp.single j k + g') i) =
          (b j : ℂ) ^ k * ∏ i : Fin m, (b i : ℂ) ^ (g' i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hj0 : g' j = 0 := Finsupp.notMem_support_iff.mp hj
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hj0, add_zero, zpow_zero, one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hij.symm h).elim), zero_add]
      exact hprod.symm
  let γ : R →ₐ[ℂ] Polynomial ℂ :=
    Algebra.TensorProduct.lift
      (MvPolynomial.aeval (fun r => Polynomial.C (a r) * Polynomial.X))
      (AddMonoidAlgebra.lift ℂ _ _
        { toFun := fun g => Polynomial.C (∏ j : Fin m, (b₀ j : ℂ) ^ ((toAdd g) j))
          map_one' := by simp
          map_mul' := fun g₁ g₂ => by
            simp only [toAdd_mul, Finsupp.add_apply, ← map_mul]
            congr 1
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro j _
            exact zpow_add₀ (b₀ j).ne_zero _ _ })
      (fun _ _ => mul_comm _ _)
  have hγ_tmul : ∀ (p : MvPolynomial idx ℂ) (q : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)),
      γ (p ⊗ₜ[ℂ] q) =
        MvPolynomial.aeval (fun r => Polynomial.C (a r) * Polynomial.X) p *
        AddMonoidAlgebra.lift ℂ (Polynomial ℂ) (Fin m →₀ ℤ)
          { toFun := fun g => Polynomial.C (∏ j : Fin m, (b₀ j : ℂ) ^ ((toAdd g) j))
            map_one' := by simp
            map_mul' := fun g₁ g₂ => by
              simp only [toAdd_mul, Finsupp.add_apply, ← map_mul]
              congr 1
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro j _
              exact zpow_add₀ (b₀ j).ne_zero _ _ } q :=
    fun p q => Algebra.TensorProduct.lift_tmul _ _ _ p q
  have hpre_closed : IsClosed ((Spec.map (CommRingCat.ofHom γ.toRingHom)) ⁻¹' Wᶜ) :=
    hW_open.isClosed_compl.preimage (Spec.map _).continuous
  have h0_mem : (⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
      Spec (CommRingCat.of (Polynomial ℂ))) ∈
      (Spec.map (CommRingCat.ofHom γ.toRingHom)) ⁻¹' Wᶜ := by
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hpre_closed
    rw [hI]
    intro f hfI
    have hf0 : f = 0 := by
      by_contra hfne
      have hroots : ∀ lam : ℂˣ, Polynomial.eval (lam : ℂ) f = 0 := by
        intro lam
        let ev_lam : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval (lam : ℂ)
        let P_lam : Spec (CommRingCat.of (Polynomial ℂ)) :=
          ⟨RingHom.ker ev_lam.toRingHom, RingHom.ker_isPrime ev_lam.toRingHom⟩
        have hPlam_in : P_lam ∈ (Spec.map (CommRingCat.ofHom γ.toRingHom)) ⁻¹' Wᶜ := by
          have heq_ev : ev_lam.comp γ = ev₀.comp (scale (fun _ => lam, fun _ => 1)).toAlgHom := by
            apply Algebra.TensorProduct.ext
            · apply MvPolynomial.algHom_ext
              intro r
              change ev_lam (γ (MvPolynomial.X r ⊗ₜ[ℂ] 1)) =
                ev₀ (scale (fun _ => lam, fun _ => 1) (MvPolynomial.X r ⊗ₜ[ℂ] 1))
              rw [hγ_tmul, hscale_tmul]
              simp only [map_one, mul_one, MvPolynomial.aeval_X, ev_lam, map_mul,
                Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, a]
              rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]
            · apply AddMonoidAlgebra.algHom_ext
              · intro g
                change ev_lam (γ (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)) =
                  ev₀ (scale (fun _ => lam, fun _ => 1) (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1))
                rw [hγ_tmul, hscale_tmul]
                simp only [map_one, one_mul, AddMonoidAlgebra.lift_single, one_smul,
                  MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ev_lam, Polynomial.aeval_C,
                  Algebra.algebraMap_self, RingHom.id_apply, Units.val_one, one_zpow,
                  Finset.prod_const_one]
                exact (hev_torus ev₀ b₀ (fun _ => rfl) g).symm
              · exact Subsingleton.elim _ _
          have hpt : Spec.map (CommRingCat.ofHom γ.toRingHom) P_lam =
              Spec.map (CommRingCat.ofHom (scale (fun _ => lam, fun _ => 1)).toRingHom) y₀ := by
            apply PrimeSpectrum.ext
            change Ideal.comap γ.toRingHom P_lam.asIdeal =
              Ideal.comap (scale (fun _ => lam, fun _ => 1)).toRingHom y₀.asIdeal
            rw [← hev₀]
            ext x
            exact iff_of_eq (congrArg (· = 0) (AlgHom.congr_fun heq_ev x))
          change Spec.map (CommRingCat.ofHom γ.toRingHom) P_lam ∈ Wᶜ
          rw [hpt]
          exact hW_inv (fun _ => lam, fun _ => 1) y₀ hy₀_Wc
        have hmem := (hI ▸ hPlam_in) hfI
        simpa [P_lam, ev_lam] using hmem
      have hinf : Set.Infinite {z : ℂ | Polynomial.eval z f = 0} := by
        refine Set.Infinite.mono (s := Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ))) ?_ ?_
        · rintro _ ⟨n, rfl⟩
          exact hroots (Units.mk0 ((n + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        · exact Set.infinite_range_of_injective (fun n₁ n₂ h =>
            Nat.succ.inj (Nat.cast_injective h))
      exact hinf (Polynomial.finite_setOfPred_isRoot hfne)
    rw [hf0]
    exact Ideal.zero_mem _
  have hyq_Wc : yq ∈ Wᶜ := by
    let c_fix : (idx → ℂˣ) × (Fin m → ℂˣ) := (fun _ => 1, fun j => bq j * (b₀ j)⁻¹)
    have hhit : Spec.map (CommRingCat.ofHom (scale c_fix).toRingHom)
        (Spec.map (CommRingCat.ofHom γ.toRingHom)
          ⟨Ideal.span {Polynomial.X},
            (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩) = yq := by
      apply PrimeSpectrum.ext
      change Ideal.comap (scale c_fix).toRingHom
          (Ideal.comap γ.toRingHom (Ideal.span {Polynomial.X})) = yq.asIdeal
      rw [← hevq]
      have hev0_comp : (Polynomial.aeval (0 : ℂ)).comp (γ.comp (scale c_fix).toAlgHom) = evq := by
        apply Algebra.TensorProduct.ext
        · apply MvPolynomial.algHom_ext
          intro r
          have hxr : evq (MvPolynomial.X r ⊗ₜ[ℂ] 1) = 0 := by
            have := hyq_zero r
            rw [← hevq] at this
            exact this
          change Polynomial.aeval (0 : ℂ) (γ (scale c_fix (MvPolynomial.X r ⊗ₜ[ℂ] 1))) =
            evq (MvPolynomial.X r ⊗ₜ[ℂ] 1)
          rw [hscale_tmul]
          simp only [c_fix, map_one, MvPolynomial.aeval_X, Units.val_one, one_smul]
          rw [hγ_tmul]
          simp only [map_one, mul_one, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C,
            Polynomial.aeval_X, mul_zero, hxr]
        · apply AddMonoidAlgebra.algHom_ext
          · intro g
            change Polynomial.aeval (0 : ℂ) (γ (scale c_fix (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1))) =
              evq (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)
            rw [hscale_tmul]
            simp only [map_one, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
              OneHom.coe_mk, toAdd_ofAdd, c_fix]
            rw [show AddMonoidAlgebra.single g (∏ j : Fin m, ((bq j * (b₀ j)⁻¹ : ℂˣ) : ℂ) ^ (g j)) =
                (∏ j : Fin m, ((bq j * (b₀ j)⁻¹ : ℂˣ) : ℂ) ^ (g j)) • AddMonoidAlgebra.single g (1 : ℂ) by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
              TensorProduct.tmul_smul, map_smul, map_smul, hγ_tmul]
            simp only [map_one, one_mul, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
              OneHom.coe_mk, toAdd_ofAdd, Polynomial.aeval_C, Algebra.algebraMap_self,
              RingHom.id_apply, smul_eq_mul]
            rw [hev_torus evq bq (fun _ => rfl) g, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro j _
            rw [Units.val_mul, mul_zpow, mul_assoc, ← mul_zpow, Units.val_inv_eq_inv_val,
              inv_mul_cancel₀ (b₀ j).ne_zero, one_zpow, mul_one]
          · exact Subsingleton.elim _ _
      ext x
      have hker : RingHom.ker (Polynomial.aeval (0 : ℂ)).toRingHom =
          Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
        ext p
        rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
          Polynomial.coeff_zero_eq_eval_zero]
        change Polynomial.aeval (0 : ℂ) p = 0 ↔ Polynomial.eval 0 p = 0
        rw [Polynomial.coe_aeval_eq_eval]
      change (γ (scale c_fix x)) ∈ Ideal.span {Polynomial.X} ↔ evq x = 0
      rw [← hker, RingHom.mem_ker]
      exact iff_of_eq (congrArg (· = 0) (AlgHom.congr_fun hev0_comp x))
    rw [← hhit]
    exact hW_inv c_fix _ h0_mem
  apply hyq_Wc
  refine Set.mem_iUnion.mpr ⟨(fun _ => 1, fun _ => 1), ?_⟩
  have hpt : Spec.map (CommRingCat.ofHom (scale (fun _ => 1, fun _ => 1)).toRingHom) yq = yq := by
    apply PrimeSpectrum.ext
    change Ideal.comap (scale (fun _ => 1, fun _ => 1)).toAlgHom.toRingHom yq.asIdeal = yq.asIdeal
    rw [hscale_one]
    exact Ideal.comap_id _
  change Spec.map (CommRingCat.ofHom (scale (fun _ => 1, fun _ => 1)).toRingHom) yq ∈ U
  rw [hpt]
  exact hyq_U


/-- Étale-cover descent of `UniversallyClosed`: if a morphism `g : Z ⟶ U` pulls back to a
universally closed morphism along each member of a jointly surjective family of étale morphisms
`e_k : V_k ⟶ U`, then `g` itself is universally closed. -/
theorem universallyClosed_of_etale_cover_pullback
    {Z U : Scheme} (g : Z ⟶ U) {ι : Type*}
    (V W : ι → Scheme) (e_map : ∀ k, V k ⟶ U) [∀ k, Etale (e_map k)]
    (hcov : ∀ u : U, ∃ (k : ι) (v : V k), e_map k v = u)
    (eZ : ∀ k, W k ⟶ Z) (fV : ∀ k, W k ⟶ V k)
    (hpb : ∀ k, IsPullback (eZ k) (fV k) g (e_map k))
    [∀ k, UniversallyClosed (fV k)] :
    UniversallyClosed g := by
  rw [universallyClosed_iff]
  intro Z' T i₁ i₂ g' hpbT C hC
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨k, v, hv⟩ := hcov (i₂ t)
  let V_T := pullback i₂ (e_map k)
  let pT : V_T ⟶ T := pullback.fst i₂ (e_map k)
  let pV : V_T ⟶ V k := pullback.snd i₂ (e_map k)
  have hpb_VT : IsPullback pT pV i₂ (e_map k) := IsPullback.of_hasPullback i₂ (e_map k)
  have : Etale pT := MorphismProperty.of_isPullback hpb_VT.flip inferInstance
  have hpT_open : IsOpenMap pT.base :=
    Stacks.AlgebraicGeometry.isOpenMap_of_etale pT inferInstance
  let W_T := pullback pT g'
  let fV_T : W_T ⟶ V_T := pullback.fst pT g'
  let qZ' : W_T ⟶ Z' := pullback.snd pT g'
  have hpb_WT : IsPullback qZ' fV_T g' pT := (IsPullback.of_hasPullback pT g').flip
  have hpb_outer : IsPullback (qZ' ≫ i₁) fV_T g (pV ≫ e_map k) := by
    have h := IsPullback.paste_horiz hpb_WT hpbT.flip
    rwa [pullback.condition] at h
  let qW : W_T ⟶ W k := (hpb k).lift (qZ' ≫ i₁) (fV_T ≫ pV) (by
    calc (qZ' ≫ i₁) ≫ g = qZ' ≫ (i₁ ≫ g) := Category.assoc _ _ _
      _ = qZ' ≫ (g' ≫ i₂) := by rw [← hpbT.w]
      _ = (qZ' ≫ g') ≫ i₂ := (Category.assoc _ _ _).symm
      _ = (fV_T ≫ pT) ≫ i₂ := by rw [pullback.condition]
      _ = fV_T ≫ (pT ≫ i₂) := Category.assoc _ _ _
      _ = fV_T ≫ (pV ≫ e_map k) := by rw [pullback.condition]
      _ = (fV_T ≫ pV) ≫ e_map k := (Category.assoc _ _ _).symm)
  have hpb_W : IsPullback qW fV_T (fV k) pV :=
    IsPullback.of_right (by simpa only [qW, (hpb k).lift_fst] using hpb_outer)
      ((hpb k).lift_snd _ _ _) (hpb k)
  have hfV_T_closed : IsClosedMap fV_T.base :=
    (universallyClosed_iff (fV k)).mp inferInstance qW pV fV_T hpb_W.flip
  have hset : pT.base ⁻¹' (g'.base '' C) = fV_T.base '' (qZ'.base ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨z', hz'C, hz'eq⟩
      obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback y z' hz'eq.symm
      exact ⟨w, by simpa [qZ', hw2] using hz'C, hw1⟩
    · rintro ⟨w, hwC, rfl⟩
      refine ⟨qZ'.base w, hwC, ?_⟩
      exact (congrFun (congrArg (fun m => m.base) (pullback.condition (f := pT) (g := g'))) w).symm
  have hpre_open : IsOpen (pT.base ⁻¹' (g'.base '' C)ᶜ) := by
    rw [Set.preimage_compl, hset]
    exact (hfV_T_closed _ (hC.preimage qZ'.continuous)).isOpen_compl
  refine ⟨pT.base '' (pT.base ⁻¹' (g'.base '' C)ᶜ), Set.image_preimage_subset _ _,
    hpT_open _ hpre_open, ?_⟩
  obtain ⟨y, hy1, _⟩ := Scheme.Pullback.exists_preimage_pullback t v hv.symm
  exact ⟨y, by simpa [pT, hy1] using ht, hy1⟩

/-- Any nonempty torus-invariant open subscheme of a `ToricVarietyOver 𝐒` contains the dense torus. -/
theorem range_embedding_subset_of_modHom
    (X : ToricVarietyOver 𝐒) (Y : Scheme) (j : Y ⟶ X.X.left) [IsOpenImmersion j]
    (hY_ne : Nonempty Y)
    (actionY : ModObj (splitTorusOver 𝐒 (ULift (Fin X.rank))).X (Over.mk (j ≫ X.X.hom)))
    (hmod : letI := actionY; letI := X.action;
      IsModHom (splitTorusOver 𝐒 (ULift (Fin X.rank))).X
        (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X)) :
    Set.range X.embedding.left ⊆ Set.range j := by
  let T_grp := splitTorusOver 𝐒 (ULift (Fin X.rank))
  let T := T_grp.X
  let : ModObj T (Over.mk (j ≫ X.X.hom)) := actionY
  let : ModObj T X.X := X.action
  have : IsModHom T (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X) := hmod
  obtain ⟨y₀⟩ := hY_ne
  obtain ⟨_, ht₀, ⟨t₀, rfl⟩⟩ :=
    X.embedding_dense.inter_open_nonempty (Set.range j) j.isOpenEmbedding.isOpen_range ⟨j y₀, y₀, rfl⟩
  let U_T : T.left.Opens := X.embedding.left ⁻¹ᵁ j.opensRange
  have ht₀' : t₀ ∈ U_T := ht₀
  have hS_sub : ∀ s₁ s₂ : 𝐒, s₁ = s₂ := fun s₁ s₂ => by
    have := s₁.isPrime
    have := s₂.isPrime
    apply PrimeSpectrum.ext
    rw [Ideal.eq_bot_of_prime s₁.asIdeal, Ideal.eq_bot_of_prime s₂.asIdeal]
  have hU_surj : Surjective (U_T.ι ≫ T.hom) :=
    ⟨fun s => ⟨⟨t₀, ht₀'⟩, hS_sub _ s⟩⟩
  let u : U_T.toScheme ⟶ Y :=
    IsOpenImmersion.lift j (U_T.ι ≫ X.embedding.left) (by rintro _ ⟨x, rfl⟩; exact x.2)
  have hu : u ≫ j = U_T.ι ≫ X.embedding.left := IsOpenImmersion.lift_fac _ _ _
  let Y_ov : Over 𝐒 := Over.mk (j ≫ X.X.hom)
  let U_ov : Over 𝐒 := Over.mk (U_T.ι ≫ T.hom)
  let u_ov : U_ov ⟶ Y_ov := Over.homMk u (by
    change u ≫ j ≫ X.X.hom = U_T.ι ≫ T.hom
    rw [← Category.assoc, hu, Category.assoc, Over.w X.embedding])
  let ι_ov : U_ov ⟶ T := Over.homMk U_T.ι rfl
  let j_ov : Y_ov ⟶ X.X := Over.homMk j rfl
  let fst_ov : T ⊗ U_ov ⟶ T := fst T U_ov
  let snd_ov : T ⊗ U_ov ⟶ U_ov := snd T U_ov
  let h_ov : T ⊗ U_ov ⟶ Y_ov :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
      (snd_ov ≫ u_ov) ≫ actionY.smul
  have hh_comp : h_ov ≫ j_ov = fst_ov ≫ X.embedding := by
    have hu_j : u_ov ≫ j_ov = ι_ov ≫ X.embedding := Over.OverMorphism.ext hu
    have hmul_cancel :
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
          (snd_ov ≫ ι_ov) ≫ MonObj.mul = fst_ov := by
      have h1 :
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ ι_ov) =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv))
            (snd_ov ≫ ι_ov) ≫ (MonObj.mul ▷ T) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1, Category.assoc, MonObj.mul_assoc]
      have h2 :
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv))
            (snd_ov ≫ ι_ov) ≫ (α_ T T T).hom =
          CartesianMonoidalCategory.lift fst_ov
            (snd_ov ≫ ι_ov ≫ CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp
      have h3 :
          CartesianMonoidalCategory.lift fst_ov
            (snd_ov ≫ ι_ov ≫ CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T)) ≫
            (T ◁ MonObj.mul) =
          CartesianMonoidalCategory.lift fst_ov
            (snd_ov ≫ ι_ov ≫ (CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T) ≫ MonObj.mul)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
            Category.assoc, Category.assoc]
      rw [← Category.assoc, h2, ← Category.assoc, h3, GrpObj.left_inv]
      have h4 :
          CartesianMonoidalCategory.lift fst_ov
            (snd_ov ≫ ι_ov ≫ SemiCartesianMonoidalCategory.toUnit T ≫ (MonObj.one (X := T))) =
          fst_ov ≫ (ρ_ T).inv ≫ (T ◁ (MonObj.one (X := T))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd]
          rw [← Category.assoc snd_ov, ← Category.assoc (snd_ov ≫ ι_ov),
            ← Category.assoc fst_ov, ← Category.assoc (fst_ov ≫ (ρ_ T).inv)]
          exact congrArg (· ≫ MonObj.one) (Subsingleton.elim _ _)
      rw [h4, Category.assoc, Category.assoc, MonObj.mul_one]
      simp
    calc h_ov ≫ j_ov
        = CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ u_ov) ≫ (actionY.smul ≫ j_ov) := by simp only [h_ov, Category.assoc]
      _ = CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ u_ov) ≫ ((T ◁ j_ov) ≫ X.action.smul) := by
            have hsmul : actionY.smul ≫ j_ov = (T ◁ j_ov) ≫ X.action.smul :=
              IsModHom.smul_hom (A := T) (f := j_ov)
            rw [hsmul]
      _ = CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ ι_ov) ≫ (T ◁ X.embedding) ≫ X.action.smul := by
            rw [← Category.assoc _ (T ◁ j_ov), ← Category.assoc _ (T ◁ X.embedding)]
            refine congrArg (· ≫ X.action.smul) ?_
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [Category.assoc, hu_j]
      _ = (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ ι_ov) ≫ MonObj.mul) ≫ X.embedding := by
            rw [X.action_extends_multiplication, Category.assoc]
      _ = fst_ov ≫ X.embedding := by rw [hmul_cancel]
  have hpb_ov : IsPullback fst_ov.left snd_ov.left T.hom U_ov.hom :=
    isPullback_overTensor T U_ov
  have hfst_surj : Surjective fst_ov.left :=
    MorphismProperty.of_isPullback hpb_ov.flip hU_surj
  rintro _ ⟨t, rfl⟩
  obtain ⟨w, hw⟩ := hfst_surj.surj t
  refine ⟨h_ov.left w, ?_⟩
  have h1 := congrFun (congrArg (fun m => m.base) (congrArg Over.Hom.left hh_comp)) w
  simpa [j_ov, hw] using h1

/-- Canonical `ℂ`-algebra isomorphism
`MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ ((idx →₀ ℕ) × (Fin m →₀ ℤ))`. -/
private noncomputable def mvPolynomialTensorTorusAlgEquiv (idx : Type) [Fintype idx] (m : ℕ) :
    (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ ((idx →₀ ℕ) × (Fin m →₀ ℤ)) := by
  classical
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let R := MvPolynomial idx ℂ ⊗[ℂ] T_alg
  let Q_alg := AddMonoidAlgebra ℂ ((idx →₀ ℕ) × (Fin m →₀ ℤ))
  let fwd : R →ₐ[ℂ] Q_alg :=
    Algebra.TensorProduct.lift
      (MvPolynomial.aeval (fun r => AddMonoidAlgebra.single (Finsupp.single r 1, (0 : Fin m →₀ ℤ)) (1 : ℂ)))
      (AddMonoidAlgebra.lift ℂ Q_alg (Fin m →₀ ℤ)
        { toFun := fun g => AddMonoidAlgebra.single ((0 : idx →₀ ℕ), toAdd g) (1 : ℂ)
          map_one' := by rw [toAdd_one, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
          map_mul' := fun g₁ g₂ => by
            rw [toAdd_mul, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, add_zero] })
      (fun _ _ => Commute.all _ _)
  let inv : Q_alg →ₐ[ℂ] R :=
    AddMonoidAlgebra.lift ℂ R ((idx →₀ ℕ) × (Fin m →₀ ℤ))
      { toFun := fun g => MvPolynomial.monomial (toAdd g).1 (1 : ℂ) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (toAdd g).2 (1 : ℂ)
        map_one' := by
          rw [toAdd_one, Prod.fst_zero, Prod.snd_zero, MvPolynomial.monomial_zero',
            MvPolynomial.C_1, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
        map_mul' := fun g₁ g₂ => by
          rw [toAdd_mul, Prod.fst_add, Prod.snd_add, Algebra.TensorProduct.tmul_mul_tmul,
            MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.single_mul_single, one_mul] }
  have hleft : inv.comp fwd = AlgHom.id ℂ R := by
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext; intro r
      change inv (fwd (MvPolynomial.X r ⊗ₜ[ℂ] 1)) = MvPolynomial.X r ⊗ₜ[ℂ] 1
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, MvPolynomial.aeval_X]
      dsimp only [inv]
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, MvPolynomial.X,
        ← AddMonoidAlgebra.one_def]
    · apply AddMonoidAlgebra.algHom_ext
      · intro g
        change inv (fwd (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)) =
          1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        dsimp only [inv]
        rw [AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [← MvPolynomial.C_1]; rfl
      · exact Subsingleton.elim _ _
  have hright : fwd.comp inv = AlgHom.id ℂ Q_alg := by
    apply AddMonoidAlgebra.algHom_ext
    · intro p
      change fwd (inv (AddMonoidAlgebra.single p 1)) = AddMonoidAlgebra.single p 1
      dsimp only [inv]
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lift_single, one_smul]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      have hmon : MvPolynomial.aeval
          (fun r => AddMonoidAlgebra.single (Finsupp.single r 1, (0 : Fin m →₀ ℤ)) (1 : ℂ))
          (MvPolynomial.monomial p.1 (1 : ℂ)) =
          AddMonoidAlgebra.single (p.1, (0 : Fin m →₀ ℤ)) (1 : ℂ) := by
        rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
        have hpr : ∀ s : Finset idx,
            ∏ r ∈ s, (AddMonoidAlgebra.single (Finsupp.single r 1, (0 : Fin m →₀ ℤ)) (1 : ℂ)) ^ (p.1 r) =
            AddMonoidAlgebra.single (∑ r ∈ s, Finsupp.single r (p.1 r), (0 : Fin m →₀ ℤ)) (1 : ℂ) := by
          intro s
          induction s using Finset.induction with
          | empty => rw [Finset.prod_empty, Finset.sum_empty, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
          | insert r s hr ih =>
            rw [Finset.prod_insert hr, Finset.sum_insert hr, ih]
            have hpow : ∀ n : ℕ,
                (AddMonoidAlgebra.single (Finsupp.single r 1, (0 : Fin m →₀ ℤ)) (1 : ℂ)) ^ n =
                AddMonoidAlgebra.single (Finsupp.single r n, (0 : Fin m →₀ ℤ)) (1 : ℂ) := by
              intro n
              induction n with
              | zero => rw [pow_zero, Finsupp.single_zero, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
              | succ n ihn =>
                rw [pow_succ, ihn, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk,
                  add_zero, ← Finsupp.single_add]
            rw [hpow (p.1 r), AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, add_zero]
        rw [hpr p.1.support]
        congr 2
        exact p.1.sum_single
      rw [hmon, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, add_zero, zero_add]
    · exact Subsingleton.elim _ _
  exact AlgEquiv.ofAlgHom fwd inv hright hleft

/-- Standard coordinate model `Spec (ℂ[X_r] ⊗ ℂ[Fin m →₀ ℤ]) ≅ 𝔸(idx; 𝐒) ×_𝐒 𝔾ₘ^m`:
provides the isomorphism over `𝐒`, zero-locus characterization of coordinate hyperplanes,
smoothness over `𝐒`, Krull dimension at every closed point, and `IsDomain`. -/
theorem spec_mvPolynomial_tensor_torus_data (idx : Type) [Fintype idx] (m : ℕ) :
    let R := MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
    ∃ eP : Spec (CommRingCat.of R) ≅
        (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left,
      eP.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ∧
      (∀ (r : idx) (y : Spec (CommRingCat.of R)),
        (eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) y ∈
          (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈ y.asIdeal) ∧
      Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) ∧
      (∀ y : Spec (CommRingCat.of R), IsClosed ({y} : Set _) →
        ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk y) = (Nat.card idx + m : ℕ)) ∧
      IsDomain R := by
  classical
  intro R
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let B_tor := MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ))
  let eT_alg : B_tor ≃ₐ[ℂ] T_alg := (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin m →₀ ℤ)).symm
  let e1 : (splitTorusOver 𝐒 (Fin m)).X.left ≅ (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.left :=
    (Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (Fin m)))
  let e2 : (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.left ≅ Spec (CommRingCat.of B_tor) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin m)))
  let e3 : Spec (CommRingCat.of B_tor) ≅ Spec (CommRingCat.of T_alg) :=
    { hom := Spec.map (CommRingCat.ofHom eT_alg.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eT_alg.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have : eT_alg.symm.toRingHom.comp eT_alg.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eT_alg.symm_apply_apply x
        rw [show CommRingCat.ofHom eT_alg.toRingHom ≫ CommRingCat.ofHom eT_alg.symm.toRingHom =
            CommRingCat.ofHom (eT_alg.symm.toRingHom.comp eT_alg.toRingHom) from rfl, this]
        exact Spec.map_id _
      inv_hom_id := by
        rw [← Spec.map_comp]
        have : eT_alg.toRingHom.comp eT_alg.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eT_alg.apply_symm_apply x
        rw [show CommRingCat.ofHom eT_alg.symm.toRingHom ≫ CommRingCat.ofHom eT_alg.toRingHom =
            CommRingCat.ofHom (eT_alg.toRingHom.comp eT_alg.symm.toRingHom) from rfl, this]
        exact Spec.map_id _ }
  let isoT : (splitTorusOver 𝐒 (Fin m)).X.left ≅ Spec (CommRingCat.of T_alg) := e1 ≪≫ e2 ≪≫ e3
  have he2_hom : e2.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_tor)) =
      (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.hom := by
    have haux : ∀ (G H : Grp (Over 𝐒)) (_ : G = H)
        (A : CommRingCat) (pf : G.X.left = Spec A) (pf' : H.X.left = Spec A)
        (f : Spec A ⟶ 𝐒),
        eqToHom pf' ≫ f = H.X.hom → eqToHom pf ≫ f = G.X.hom := by
      rintro G _ rfl A pf pf' f hf; exact hf
    exact haux _ _
      (TauCeti.DiagonalizableGroup.groupScheme_def ℂ (TauCeti.SplitTorus.characterGroup (Fin m)))
      _ (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin m)))
      _ _
      (TauCeti.hopfSpec_obj_X_hom ℂ
        (TauCeti.DiagonalizableGroup.coordinateRing ℂ
          (TauCeti.SplitTorus.characterGroup (Fin m))).obj).symm
  have hT_w : isoT.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ T_alg)) := by
    calc isoT.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom
        = e3.inv ≫ e2.inv ≫ (e1.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom) := by
          simp only [isoT, Iso.trans_inv, Category.assoc]
      _ = e3.inv ≫ e2.inv ≫ (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.hom := by
          congr 2; exact Over.w ((Grp.forget (Over 𝐒)).map (splitTorusOverSpecIso ℂ (Fin m)).inv)
      _ = e3.inv ≫ e2.inv ≫ e2.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_tor)) := by
          rw [← he2_hom]
      _ = e3.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_tor)) := by simp
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ T_alg)) := by
          simp only [e3, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
          exact eT_alg.commutes a
  let isoA : (𝔸(idx; 𝐒).asOver 𝐒).left ≅ Spec (CommRingCat.of (MvPolynomial idx ℂ)) :=
    AffineSpace.SpecIso idx (CommRingCat.of ℂ)
  have hA_w : isoA.inv ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial idx ℂ))) :=
    AffineSpace.SpecIso_inv_over (CommRingCat.of ℂ)
  have hpb := isPullback_overTensor (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X
  let pbIso : pullback (𝔸(idx; 𝐒).asOver 𝐒).hom (splitTorusOver 𝐒 (Fin m)).X.hom ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial idx ℂ))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ T_alg))) :=
    { hom := pullback.lift (pullback.fst _ _ ≫ isoA.hom) (pullback.snd _ _ ≫ isoT.hom) (by
        rw [Category.assoc, Category.assoc, ← hA_w, ← hT_w, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id_assoc, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ isoA.inv) (pullback.snd _ _ ≫ isoT.inv) (by
        rw [Category.assoc, Category.assoc, hA_w, hT_w, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id,
            Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp] }
  let eP : Spec (CommRingCat.of R) ≅
      (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left :=
    (hpb.isoPullback ≪≫ pbIso ≪≫ pullbackSpecIso ℂ (MvPolynomial idx ℂ) T_alg).symm
  have heP_fst : eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        MvPolynomial idx ℂ →+* R)) ≫ isoA.inv := by
    simp only [eP, Iso.symm_hom, Iso.trans_inv, Category.assoc]
    have h1 : hpb.isoPullback.inv ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
        pullback.fst _ _ := by
      rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_fst]
    rw [h1]
    have h2 : pbIso.inv ≫ pullback.fst _ _ = pullback.fst _ _ ≫ isoA.inv := pullback.lift_fst _ _ _
    rw [h2, ← Category.assoc, pullbackSpecIso_inv_fst]
  have heP_over : eP.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
    have hhom_eq : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
        (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom :=
      (Over.w (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X)).symm
    rw [hhom_eq, ← Category.assoc, heP_fst, Category.assoc, hA_w, ← Spec.map_comp]
    exact congrArg Spec.map (by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      exact (Algebra.TensorProduct.includeLeft : MvPolynomial idx ℂ →ₐ[ℂ] R).commutes a)
  have hzeroLocus : ∀ (r : idx) (y : Spec (CommRingCat.of R)),
      (eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) y ∈
        (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal := by
    intro r y
    let φ : Spec (CommRingCat.of R) ⟶ 𝔸(idx; 𝐒) :=
      eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    have hφ_app : φ.appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) := by
      change (eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left).appTop
        (AffineSpace.coord 𝐒 r) = _
      rw [heP_fst]
      change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        MvPolynomial idx ℂ →+* R))).appTop (isoA.inv.appTop (AffineSpace.coord 𝐒 r)) = _
      rw [show isoA.inv.appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial idx ℂ))).inv (MvPolynomial.X r) from
        AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of ℂ) r]
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          MvPolynomial idx ℂ →+* R))) (MvPolynomial.X r)).symm
    change φ y ∈ (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔ _
    rw [Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [Scheme.mem_basicOpen (𝔸(idx; 𝐒)) _ (φ y) trivial]
    have hger : (Spec (CommRingCat.of R)).presheaf.germ ⊤ y trivial (φ.appTop (AffineSpace.coord 𝐒 r)) =
        (φ.stalkMap y).hom ((𝔸(idx; 𝐒)).presheaf.germ ⊤ (φ y) trivial (AffineSpace.coord 𝐒 r)) :=
      (Scheme.Hom.germ_stalkMap_apply φ ⊤ y trivial (AffineSpace.coord 𝐒 r)).symm
    rw [← isUnit_map_iff (φ.stalkMap y).hom, ← hger, hφ_app,
      ← Scheme.mem_basicOpen (Spec (CommRingCat.of R)) _ y trivial,
      mem_basicOpen_spec_ΓSpecIso_inv_iff, not_not]
  -- Open immersion `Spec R ↪ Spec (MvPolynomial (idx ⊕ Fin m) ℂ)` via localization away from `∏ X (inr j)`.
  let P_pol := MvPolynomial (idx ⊕ Fin m) ℂ
  let ι_alg : P_pol →ₐ[ℂ] R :=
    MvPolynomial.aeval (Sum.elim (fun r => MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg))
      (fun j => (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) (1 : ℂ)))
  let : Algebra P_pol R := ι_alg.toRingHom.toAlgebra
  let f_loc : P_pol := ∏ j : Fin m, MvPolynomial.X (Sum.inr j)
  have hι_f : algebraMap P_pol R f_loc =
      (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (∑ j : Fin m, Finsupp.single j 1) (1 : ℂ) := by
    change ι_alg (∏ j : Fin m, MvPolynomial.X (Sum.inr j)) = _
    rw [map_prod]
    have hprod : ∀ s : Finset (Fin m),
        ∏ j ∈ s, ι_alg (MvPolynomial.X (Sum.inr j)) =
        (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (∑ j ∈ s, Finsupp.single j 1) (1 : ℂ) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        dsimp only [ι_alg]
        rw [MvPolynomial.aeval_X, Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          AddMonoidAlgebra.single_mul_single, one_mul]
    exact hprod Finset.univ
  have hι_pow : ∀ k : ℕ, algebraMap P_pol R (f_loc ^ k) =
      (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (k • ∑ j : Fin m, Finsupp.single j 1) (1 : ℂ) := by
    intro k
    induction k with
    | zero => simp [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
    | succ k ih =>
      rw [pow_succ, map_mul, ih, hι_f, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  -- Injectivity of `ι_alg`: transport to `AddMonoidAlgebra ℂ ((idx →₀ ℕ) × (Fin m →₀ ℤ))`.
  have hι_inj : Function.Injective (algebraMap P_pol R) := by
    let Q_alg := AddMonoidAlgebra ℂ ((idx →₀ ℕ) × (Fin m →₀ ℤ))
    let toQ : R →ₐ[ℂ] Q_alg := (mvPolynomialTensorTorusAlgEquiv idx m).toAlgHom
    have htoQ_X : ∀ r : idx, toQ (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) =
        AddMonoidAlgebra.single (Finsupp.single r 1, (0 : Fin m →₀ ℤ)) (1 : ℂ) := fun r => by
      change (mvPolynomialTensorTorusAlgEquiv idx m) (MvPolynomial.X r ⊗ₜ[ℂ] 1) = _
      simp [mvPolynomialTensorTorusAlgEquiv]
    have htoQ_T : ∀ j : Fin m, toQ ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single (Finsupp.single j 1) (1 : ℂ)) =
        AddMonoidAlgebra.single ((0 : idx →₀ ℕ), Finsupp.single j 1) (1 : ℂ) := fun j => by
      change (mvPolynomialTensorTorusAlgEquiv idx m) (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) 1) = _
      simp [mvPolynomialTensorTorusAlgEquiv]
    have htoQ_mon : ∀ (d : idx ⊕ Fin m →₀ ℕ) (c : ℂ),
        toQ (ι_alg (MvPolynomial.monomial d c)) =
          AddMonoidAlgebra.single
            (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl r)),
             Finsupp.equivFunOnFinite.symm (fun j => (d (Sum.inr j) : ℤ))) c := by
      intro d c
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finsupp.prod]
      have hprod : ∀ s : Finset (idx ⊕ Fin m),
          toQ (ι_alg (∏ a ∈ s, MvPolynomial.X a ^ d a)) =
          AddMonoidAlgebra.single
            (∑ a ∈ s, Sum.elim (fun r => Finsupp.single r (d (Sum.inl r))) (fun _ => 0) a,
             ∑ a ∈ s, Sum.elim (fun _ => 0) (fun j => Finsupp.single j (d (Sum.inr j) : ℤ)) a)
            (1 : ℂ) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          rw [Finset.prod_empty, map_one, map_one, Finset.sum_empty, Finset.sum_empty,
            Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, map_mul, map_mul, ih, Finset.sum_insert ha, Finset.sum_insert ha]
          cases a with
          | inl r =>
            have hpow : ∀ n : ℕ, toQ (ι_alg (MvPolynomial.X (Sum.inl r) ^ n)) =
                AddMonoidAlgebra.single (Finsupp.single r n, (0 : Fin m →₀ ℤ)) (1 : ℂ) := by
              intro n
              induction n with
              | zero =>
                rw [pow_zero, map_one, map_one, Finsupp.single_zero, Prod.mk_zero_zero,
                  AddMonoidAlgebra.one_def]
              | succ n ihn =>
                rw [pow_succ, map_mul, map_mul, ihn]
                have hXr : ι_alg (MvPolynomial.X (Sum.inl r)) = MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) := by
                  dsimp only [ι_alg]; rw [MvPolynomial.aeval_X, Sum.elim_inl]
                rw [hXr, htoQ_X r, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk,
                  add_zero, ← Finsupp.single_add]
            rw [hpow (d (Sum.inl r)), AddMonoidAlgebra.single_mul_single, one_mul]
            simp
          | inr j =>
            have hpow : ∀ n : ℕ, toQ (ι_alg (MvPolynomial.X (Sum.inr j) ^ n)) =
                AddMonoidAlgebra.single ((0 : idx →₀ ℕ), Finsupp.single j (n : ℤ)) (1 : ℂ) := by
              intro n
              induction n with
              | zero =>
                rw [pow_zero, map_one, map_one, Nat.cast_zero, Finsupp.single_zero,
                  Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
              | succ n ihn =>
                rw [pow_succ, map_mul, map_mul, ihn]
                have hXj : ι_alg (MvPolynomial.X (Sum.inr j)) =
                    (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (Finsupp.single j 1) (1 : ℂ) := by
                  dsimp only [ι_alg]; rw [MvPolynomial.aeval_X, Sum.elim_inr]
                rw [hXj, htoQ_T j, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk,
                  add_zero, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one]
            rw [hpow (d (Sum.inr j)), AddMonoidAlgebra.single_mul_single, one_mul]
            simp
      rw [hprod d.support, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      congr 1
      apply Prod.ext
      · ext r
        change (∑ a ∈ d.support, Sum.elim (fun r' => Finsupp.single r' (d (Sum.inl r'))) (fun _ => 0) a) r =
          d (Sum.inl r)
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        by_cases hr : Sum.inl r ∈ d.support
        · rw [Finset.sum_eq_single (Sum.inl r)]
          · simp
          · intro b _ hne
            cases b with
            | inl r' =>
              have hrr : r' ≠ r := fun h => hne (congrArg Sum.inl h)
              simp [hrr]
            | inr _ => simp
          · intro h; exact absurd hr h
        · rw [Finset.sum_eq_zero]
          · exact (Finsupp.notMem_support_iff.mp hr).symm
          · intro b hb
            cases b with
            | inl r' =>
              have hne : r' ≠ r := fun h => hr (h ▸ hb)
              simp [hne]
            | inr _ => simp
      · ext j
        change (∑ a ∈ d.support, Sum.elim (fun _ => 0) (fun j' => Finsupp.single j' (d (Sum.inr j') : ℤ)) a) j =
          (d (Sum.inr j) : ℤ)
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        by_cases hj : Sum.inr j ∈ d.support
        · rw [Finset.sum_eq_single (Sum.inr j)]
          · simp
          · intro b _ hne
            cases b with
            | inl _ => simp
            | inr j' =>
              have hjj : j' ≠ j := fun h => hne (congrArg Sum.inr h)
              simp [hjj]
          · intro h; exact absurd hj h
        · rw [Finset.sum_eq_zero]
          · simp [Finsupp.notMem_support_iff.mp hj]
          · intro b hb
            cases b with
            | inl _ => simp
            | inr j' =>
              have hne : j' ≠ j := fun h => hj (h ▸ hb)
              simp [hne]
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hpQ : (toQ (ι_alg p)).coeff = 0 := by
      rw [show ι_alg p = 0 from hp, map_zero, AddMonoidAlgebra.coeff_zero]
    ext d
    have hcoeff := congrArg (fun q : ((idx →₀ ℕ) × (Fin m →₀ ℤ)) →₀ ℂ =>
      q (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl r)),
         Finsupp.equivFunOnFinite.symm (fun j => (d (Sum.inr j) : ℤ)))) hpQ
    rw [Finsupp.zero_apply] at hcoeff
    rw [show p = ∑ d' ∈ p.support, MvPolynomial.monomial d' (p.coeff d') from p.as_sum,
      map_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hcoeff
    have hterm : ∀ d' ∈ p.support,
        (toQ (ι_alg (MvPolynomial.monomial d' (p.coeff d')))).coeff
          (Finsupp.equivFunOnFinite.symm (fun r => d (Sum.inl r)),
           Finsupp.equivFunOnFinite.symm (fun j => (d (Sum.inr j) : ℤ))) =
        if d' = d then p.coeff d' else 0 := by
      intro d' _
      rw [htoQ_mon, AddMonoidAlgebra.coeff_single]
      by_cases hdd : d' = d
      · subst hdd; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hdd)]
        apply Finsupp.single_eq_of_ne
        intro heq
        apply hdd
        ext a
        cases a with
        | inl r =>
          have h1 := congrArg (fun x => x.1 r) heq
          exact h1.symm
        | inr j =>
          have h1 := congrArg (fun x => x.2 j) heq
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h1
          exact_mod_cast h1.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
    by_cases hd : d ∈ p.support
    · simpa [hd] using hcoeff
    · exact Finsupp.notMem_support_iff.mp hd
  have hloc : IsLocalization.Away f_loc R := by
    refine IsLocalization.Away.mk f_loc ?_ ?_ (fun a b hab => ⟨0, by simp [hι_inj hab]⟩)
    · rw [hι_f]
      exact isUnit_iff_exists_inv.mpr
        ⟨(1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single (-(∑ j : Fin m, Finsupp.single j 1)) (1 : ℂ), by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
            one_mul, add_neg_cancel, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]⟩
    · intro s
      refine TensorProduct.inductionOn s (fun p q => ?_) (fun s₁ s₂ ih₁ ih₂ => ?_)
      · induction q using AddMonoidAlgebra.induction_linear with
        | zero => exact ⟨0, 0, by simp⟩
        | add q₁ q₂ ih₁ ih₂ =>
          obtain ⟨k₁, a₁, h₁⟩ := ih₁
          obtain ⟨k₂, a₂, h₂⟩ := ih₂
          refine ⟨k₁ + k₂, a₁ * f_loc ^ k₂ + a₂ * f_loc ^ k₁, ?_⟩
          rw [TensorProduct.tmul_add, add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
            ← mul_assoc, h₁, mul_comm ((algebraMap P_pol R) f_loc ^ k₁), ← mul_assoc, h₂]
        | single g c =>
          let k : ℕ := ∑ j : Fin m, (- g j).toNat
          have hnonneg : ∀ j : Fin m, 0 ≤ g j + (k : ℤ) := fun j => by
            have hle : (- g j).toNat ≤ k :=
              Finset.single_le_sum (f := fun j => (- g j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          let p' : P_pol := MvPolynomial.rename Sum.inl p
          let q' : P_pol := MvPolynomial.C c * ∏ j : Fin m, MvPolynomial.X (Sum.inr j) ^ (g j + (k : ℤ)).toNat
          refine ⟨k, p' * q', ?_⟩
          have hp'_eq : algebraMap P_pol R p' = p ⊗ₜ[ℂ] (1 : T_alg) := by
            change ι_alg (MvPolynomial.rename Sum.inl p) = _
            induction p using MvPolynomial.induction_on with
            | C a =>
              rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
                MvPolynomial.algebraMap_eq]
            | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, TensorProduct.add_tmul]
            | mul_X p₁ r ih =>
              rw [map_mul, MvPolynomial.rename_X, map_mul, ih]
              dsimp only [ι_alg]
              rw [MvPolynomial.aeval_X, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          have hq'_eq : algebraMap P_pol R q' =
              (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
                AddMonoidAlgebra.single (g + k • ∑ j : Fin m, Finsupp.single j 1) c := by
            change ι_alg (MvPolynomial.C c * ∏ j : Fin m, MvPolynomial.X (Sum.inr j) ^ (g j + (k : ℤ)).toNat) = _
            rw [map_mul, MvPolynomial.aeval_C, map_prod]
            have hprod : ∀ s : Finset (Fin m),
                ∏ j ∈ s, ι_alg (MvPolynomial.X (Sum.inr j) ^ (g j + (k : ℤ)).toNat) =
                (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
                  AddMonoidAlgebra.single (∑ j ∈ s, Finsupp.single j (g j + (k : ℤ))) (1 : ℂ) := by
              intro s
              induction s using Finset.induction with
              | empty => simp [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
              | insert j s hj ih =>
                rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
                have hpow_j : ∀ n : ℕ, ι_alg (MvPolynomial.X (Sum.inr j) ^ n) =
                    (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
                      AddMonoidAlgebra.single (Finsupp.single j (n : ℤ)) (1 : ℂ) := by
                  intro n
                  induction n with
                  | zero => simp [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
                  | succ n ihn =>
                    rw [pow_succ, map_mul, ihn]
                    dsimp only [ι_alg]
                    rw [MvPolynomial.aeval_X, Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul,
                      one_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← Finsupp.single_add,
                      Nat.cast_add, Nat.cast_one]
                rw [hpow_j, Int.toNat_of_nonneg (hnonneg j),
                  Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
                  one_mul]
            rw [hprod Finset.univ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
              ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            congr 2
            ext j
            simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.add_apply, Finsupp.smul_apply,
              nsmul_eq_mul, Finsupp.single_apply]
            rw [Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ j]
            simp
          rw [← map_pow, hι_pow k, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            AddMonoidAlgebra.single_mul_single, mul_one, map_mul, hp'_eq, hq'_eq,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · obtain ⟨k₁, a₁, h₁⟩ := ih₁
        obtain ⟨k₂, a₂, h₂⟩ := ih₂
        refine ⟨k₁ + k₂, a₁ * f_loc ^ k₂ + a₂ * f_loc ^ k₁, ?_⟩
        rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
          ← mul_assoc, h₁, mul_comm ((algebraMap P_pol R) f_loc ^ k₁), ← mul_assoc, h₂]
  have hι_oi : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap P_pol R))) :=
    IsOpenImmersion.of_isLocalization f_loc
  have hι_over : Spec.map (CommRingCat.ofHom (algebraMap P_pol R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    exact ι_alg.commutes a
  have hP_smooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol))) := by
    have h1 : (AffineSpace.SpecIso (idx ⊕ Fin m) (CommRingCat.of ℂ)).inv ≫
        (𝔸(idx ⊕ Fin m; 𝐒) ↘ 𝐒) = Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol)) :=
      AffineSpace.SpecIso_inv_over (CommRingCat.of ℂ)
    rw [← h1]
    infer_instance
  have hR_smooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
    rw [← hι_over]
    infer_instance
  have hdim : ∀ y : Spec (CommRingCat.of R), IsClosed ({y} : Set _) →
      ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk y) = (Nat.card idx + m : ℕ) := by
    intro y hy
    let g_oi := Spec.map (CommRingCat.ofHom (algebraMap P_pol R))
    have : Etale g_oi := inferInstance
    let pt := (AlgebraicGeometry.pointEquivClosedPoint
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))).symm ⟨y, hy⟩
    have hpt_y : pt.val (IsLocalRing.closedPoint ℂ) = y :=
      Subtype.ext_iff.mp ((AlgebraicGeometry.pointEquivClosedPoint _).apply_symm_apply ⟨y, hy⟩)
    let ptP : {f : 𝐒 ⟶ Spec (CommRingCat.of P_pol) //
        f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol)) = 𝟙 𝐒} :=
      ⟨pt.val ≫ g_oi, by rw [Category.assoc, hι_over]; exact pt.property⟩
    have hyP_cl : IsClosed ({g_oi y} : Set _) := by
      have hcl := ((AlgebraicGeometry.pointEquivClosedPoint
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol)))) ptP).2
      have heq : ptP.val (IsLocalRing.closedPoint ℂ) = g_oi y := by
        change g_oi (pt.val (IsLocalRing.closedPoint ℂ)) = g_oi y
        rw [hpt_y]
      exact heq ▸ hcl
    have h1 := Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale g_oi y
    have h2 := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_stalk_of_isIntegral
      ℂ (Spec (CommRingCat.of P_pol)) (Spec.map (CommRingCat.ofHom (algebraMap ℂ P_pol)))
      (g_oi y) hyP_cl
    have h3 : topologicalKrullDim (Spec (CommRingCat.of P_pol)) = ringKrullDim P_pol :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (CommRingCat.of P_pol)
    have h4 : ringKrullDim P_pol = (Nat.card (idx ⊕ Fin m) : WithBot ℕ∞) :=
      Stacks.MvPolynomial.ringKrullDim_mvPolynomial ℂ (idx ⊕ Fin m)
    have hcard : Nat.card (idx ⊕ Fin m) = Nat.card idx + m := by
      simp
    rw [h1, ← h2, h3, h4, hcard]
  have hR_domain : IsDomain R := by
    have hf_ne : f_loc ≠ 0 := by
      intro h0
      have h1 := @IsLocalization.map_units P_pol _ (Submonoid.powers f_loc) R _ _ hloc
        ⟨f_loc, 1, pow_one f_loc⟩
      rw [h0, map_zero] at h1
      exact not_isUnit_zero h1
    have hle : Submonoid.powers f_loc ≤ nonZeroDivisors P_pol := by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hf_ne)
    exact @IsLocalization.isDomain_of_le_nonZeroDivisors P_pol _ (Submonoid.powers f_loc) R _ _ hloc _ hle
  exact ⟨eP, heP_over, hzeroLocus, hR_smooth, hdim, hR_domain⟩

/-- For a regular cone `σ` on a lattice `i : N →+ V`, its affine coordinate ring is `ℂ`-isomorphic
to `MvPolynomial (ToricRay σ) ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)`, matching the dense torus
with the complement of the coordinate hyperplanes, sending the cone-orbit point to a point in all
coordinate hyperplanes, and realizing every diagonal scaling on a `ToricVarietyOver 𝐒` model as
left translation by a `ℂ`-point of its dense torus. -/
theorem regular_affine_toric_algEquiv_mvPolynomial_tensor_torus
    {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : TauCeti.Toric.IsRegularCone i σ) :
    haveI : Finite (TauCeti.Toric.ToricRay σ) := TauCeti.Toric.ToricRay.finite_of_fg hσ.fg
    letI : Fintype (TauCeti.Toric.ToricRay σ) := Fintype.ofFinite _
    ∃ (m : ℕ)
      (E : TauCeti.Toric.affineCoordinateRing hi σ ≃ₐ[ℂ]
        (MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))),
      (∀ y : Spec (CommRingCat.of
          (MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))),
        Spec.map (CommRingCat.ofHom E.toRingHom) y ∈
          Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi (bot_isFaceOf_toric hσ.toIsToricCone)) ↔
        ∀ ρ : TauCeti.Toric.ToricRay σ,
          MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ y.asIdeal) ∧
      (∀ y₀ : TauCeti.Toric.affineToricScheme hi σ,
        (∀ k : TauCeti.Toric.dualSemigroup hi σ,
          MonoidAlgebra.single (ofAdd k) (1 : ℂ) ∈ y₀.asIdeal ↔
            -k.1 ∉ TauCeti.Toric.dualSemigroup hi σ) →
        ∀ ρ : TauCeti.Toric.ToricRay σ,
          MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈
            (Spec.map (CommRingCat.ofHom E.symm.toRingHom) y₀).asIdeal) := by
  classical
  have : Finite (TauCeti.Toric.ToricRay σ) := TauCeti.Toric.ToricRay.finite_of_fg hσ.fg
  let : Fintype (TauCeti.Toric.ToricRay σ) := Fintype.ofFinite _
  obtain ⟨m, b, hb⟩ := hσ.exists_basis_sum
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let R := MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ ⊗[ℂ] T_alg
  let eAdd : TauCeti.Toric.dualSemigroup hi σ ≃+
      ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin m →₀ ℤ)) :=
    TauCeti.Toric.regularDualSemigroupEquiv hi hσ.toIsToricCone hb
  let E₁ : TauCeti.Toric.affineCoordinateRing hi σ ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin m →₀ ℤ)) :=
    (MonoidAlgebra.domCongr ℂ ℂ eAdd.toMultiplicative).trans
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _).symm
  let E₂ : AddMonoidAlgebra ℂ ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin m →₀ ℤ)) ≃ₐ[ℂ] R :=
    (mvPolynomialTensorTorusAlgEquiv (TauCeti.Toric.ToricRay σ) m).symm
  let E : TauCeti.Toric.affineCoordinateRing hi σ ≃ₐ[ℂ] R := E₁.trans E₂
  have hE_coord : ∀ ρ : TauCeti.Toric.ToricRay σ,
      E (MonoidAlgebra.single (ofAdd (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))) (1 : ℂ)) =
        MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) := fun ρ => by
    have h1 : E₁ (MonoidAlgebra.single (ofAdd (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))) (1 : ℂ)) =
        AddMonoidAlgebra.single (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)) (1 : ℂ) := by
      simp [E₁, MonoidAlgebra.domCongr_single]
    change E₂ (E₁ _) = _
    rw [h1]
    apply E₂.symm.injective
    rw [E₂.symm_apply_apply]
    symm
    change (mvPolynomialTensorTorusAlgEquiv (TauCeti.Toric.ToricRay σ) m) (MvPolynomial.X ρ ⊗ₜ[ℂ] 1) = _
    simp [mvPolynomialTensorTorusAlgEquiv]
  -- Dense torus characterization: localization away from `m0 := eAdd.symm (∑ ρ, (single ρ 1, 0))`.
  let m0 : TauCeti.Toric.dualSemigroup hi σ :=
    eAdd.symm (∑ ρ : TauCeti.Toric.ToricRay σ, (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))
  have hE_m0 : E (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)) =
      (∏ ρ : TauCeti.Toric.ToricRay σ, MvPolynomial.X ρ) ⊗ₜ[ℂ] (1 : T_alg) := by
    have hsum : m0 = ∑ ρ : TauCeti.Toric.ToricRay σ,
        eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)) := by
      simp only [m0, map_sum]
    have hprod_s : ∀ s : Finset (TauCeti.Toric.ToricRay σ),
        MonoidAlgebra.single (ofAdd (∑ ρ ∈ s, eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))) (1 : ℂ) =
        ∏ ρ ∈ s, MonoidAlgebra.single (ofAdd (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))) (1 : ℂ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [MonoidAlgebra.one_def]
      | insert ρ s hρ ih =>
        rw [Finset.sum_insert hρ, Finset.prod_insert hρ, ← ih, ofAdd_add,
          MonoidAlgebra.single_mul_single, one_mul]
    rw [hsum, hprod_s Finset.univ, map_prod]
    simp only [hE_coord]
    have htmul : ∀ s : Finset (TauCeti.Toric.ToricRay σ),
        ∏ ρ ∈ s, ((MvPolynomial.X ρ : MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ) ⊗ₜ[ℂ] (1 : T_alg)) =
          (∏ ρ ∈ s, (MvPolynomial.X ρ : MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ)) ⊗ₜ[ℂ] (1 : T_alg) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [Algebra.TensorProduct.one_def]
      | insert ρ s hρ ih =>
        rw [Finset.prod_insert hρ, Finset.prod_insert hρ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact htmul Finset.univ
  -- Show `faceAffineCoordinateRingMap hi (bot_isFaceOf_toric hσ.toIsToricCone)` is localization away from `single (ofAdd m0) 1`.
  have hface_range : Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi
      (bot_isFaceOf_toric hσ.toIsToricCone)) =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)) :
        Set (PrimeSpectrum (TauCeti.Toric.affineCoordinateRing hi σ))) := by
    let faceMap := TauCeti.Toric.faceAffineCoordinateRingMap hi (bot_isFaceOf_toric hσ.toIsToricCone)
    let : Algebra (TauCeti.Toric.affineCoordinateRing hi σ) (TauCeti.Toric.affineCoordinateRing hi ⊥) :=
      faceMap.toRingHom.toAlgebra
    have hface_inj : Function.Injective faceMap := by
      intro x y hxy
      ext g
      obtain ⟨k, rfl⟩ := ofAdd.surjective g
      let k_bot : TauCeti.Toric.dualSemigroup hi ⊥ :=
        ⟨k.1, TauCeti.Toric.dualSemigroup_anti hi (bot_isFaceOf_toric hσ.toIsToricCone).le k.2⟩
      have hcoeff_eq : ∀ f : TauCeti.Toric.affineCoordinateRing hi σ,
          (faceMap f).coeff (ofAdd k_bot) = f.coeff (ofAdd k) := fun f => by
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single g' c =>
          obtain ⟨k', rfl⟩ := ofAdd.surjective g'
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single, MonoidAlgebra.coeff_single,
            MonoidAlgebra.coeff_single]
          by_cases hkk : k' = k
          · subst hkk; simp [k_bot]
          · have hne1 : ofAdd k ≠ ofAdd k' := fun heq => hkk (ofAdd.injective heq).symm
            have hne2 : ofAdd k_bot ≠ ofAdd (⟨k'.1, TauCeti.Toric.dualSemigroup_anti hi
                (bot_isFaceOf_toric hσ.toIsToricCone).le k'.2⟩ : TauCeti.Toric.dualSemigroup hi ⊥) :=
              fun heq => hkk (Subtype.ext (congrArg Subtype.val (ofAdd.injective heq)).symm)
            rw [Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne1]
      have hc := congrArg (fun p : TauCeti.Toric.affineCoordinateRing hi ⊥ => p.coeff (ofAdd k_bot)) hxy
      rwa [hcoeff_eq, hcoeff_eq] at hc
    have hloc_bot : IsLocalization.Away (MonoidAlgebra.single (ofAdd m0) (1 : ℂ))
        (TauCeti.Toric.affineCoordinateRing hi ⊥) := by
      refine IsLocalization.Away.mk (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)) ?_ ?_
        (fun a b hab => ⟨0, by simp [hface_inj hab]⟩)
      · change IsUnit (faceMap (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)))
        rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
        exact isUnit_iff_exists_inv.mpr
          ⟨MonoidAlgebra.single (ofAdd (⟨-m0.1, by rw [TauCeti.Toric.dualSemigroup_bot]; exact AddSubmonoid.mem_top _⟩ :
            TauCeti.Toric.dualSemigroup hi ⊥)) (1 : ℂ), by
            rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
            convert MonoidAlgebra.one_def.symm
            rw [← ofAdd_zero]
            exact congrArg ofAdd (Subtype.ext (add_neg_cancel m0.1))⟩
      · intro s
        induction s using MonoidAlgebra.induction_linear with
        | zero => exact ⟨0, 0, by simp⟩
        | add s₁ s₂ ih₁ ih₂ =>
          obtain ⟨k₁, a₁, h₁⟩ := ih₁
          obtain ⟨k₂, a₂, h₂⟩ := ih₂
          refine ⟨k₁ + k₂, a₁ * (MonoidAlgebra.single (ofAdd m0) 1) ^ k₂ +
              a₂ * (MonoidAlgebra.single (ofAdd m0) 1) ^ k₁, ?_⟩
          rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
            ← mul_assoc, h₁, mul_comm ((algebraMap _ _ (MonoidAlgebra.single (ofAdd m0) 1)) ^ k₁),
            ← mul_assoc, h₂]
        | single g c =>
          obtain ⟨k, rfl⟩ := ofAdd.surjective g
          let n : ℕ := ∑ ρ : TauCeti.Toric.ToricRay σ, (- k.1 (b (Sum.inl ρ))).toNat
          have hm0_val : ∀ ρ : TauCeti.Toric.ToricRay σ, m0.1 (b (Sum.inl ρ)) = 1 := fun ρ => by
            have h1 := TauCeti.Toric.coe_regularDualSemigroupEquiv_fst_apply hi hσ.toIsToricCone hb m0 ρ
            have h2 : (eAdd m0).1 ρ = 1 := by
              simp [eAdd, m0, Prod.fst_sum, Finset.sum_apply, Finsupp.single_apply]
            change ((eAdd m0).1 ρ : ℤ) = _ at h1
            rw [h2] at h1
            exact h1.symm
          have hmem : k.1 + n • m0.1 ∈ TauCeti.Toric.dualSemigroup hi σ := by
            rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hσ.toIsToricCone
              (fun ρ => hb ρ)]
            intro ρ
            rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hm0_val ρ, nsmul_eq_mul, mul_one]
            have hle : (- k.1 (b (Sum.inl ρ))).toNat ≤ n :=
              Finset.single_le_sum (f := fun ρ => (- k.1 (b (Sum.inl ρ))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
            omega
          refine ⟨n, MonoidAlgebra.single (ofAdd ⟨k.1 + n • m0.1, hmem⟩) c, ?_⟩
          have hpow : (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)) ^ n =
              MonoidAlgebra.single (ofAdd (n • m0)) (1 : ℂ) := by
            induction n with
            | zero => simp [MonoidAlgebra.one_def]
            | succ r ihr =>
              rw [pow_succ, ihr, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, succ_nsmul]
          change MonoidAlgebra.single (ofAdd k) c *
              (faceMap (MonoidAlgebra.single (ofAdd m0) 1)) ^ n =
              faceMap (MonoidAlgebra.single (ofAdd ⟨k.1 + n • m0.1, hmem⟩) c)
          rw [← map_pow, hpow, TauCeti.Toric.faceAffineCoordinateRingMap_single,
            TauCeti.Toric.faceAffineCoordinateRingMap_single,
            MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
          rfl
    rw [TauCeti.Toric.faceAffineToricSchemeMap_def]
    exact PrimeSpectrum.localization_away_comap_range _ (MonoidAlgebra.single (ofAdd m0) (1 : ℂ))
  refine ⟨m, E, ?_, ?_⟩
  · intro y
    rw [hface_range]
    change MonoidAlgebra.single (ofAdd m0) (1 : ℂ) ∉ Ideal.comap E.toRingHom y.asIdeal ↔ _
    rw [Ideal.mem_comap]
    change E (MonoidAlgebra.single (ofAdd m0) (1 : ℂ)) ∉ y.asIdeal ↔ _
    rw [hE_m0]
    have hprod_mem : ((∏ ρ : TauCeti.Toric.ToricRay σ, MvPolynomial.X ρ) ⊗ₜ[ℂ] (1 : T_alg)) ∈ y.asIdeal ↔
        ∃ ρ : TauCeti.Toric.ToricRay σ, MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal := by
      have htmul : ∀ s : Finset (TauCeti.Toric.ToricRay σ),
          ((∏ ρ ∈ s, (MvPolynomial.X ρ : MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ)) ⊗ₜ[ℂ] (1 : T_alg)) =
            ∏ ρ ∈ s, ((MvPolynomial.X ρ : MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ) ⊗ₜ[ℂ] (1 : T_alg)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert ρ s hρ ih =>
          rw [Finset.prod_insert hρ, Finset.prod_insert hρ, ← ih,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [htmul Finset.univ, y.isPrime.prod_mem_iff]
      simp
    rw [hprod_mem, not_exists]
  · intro y₀ hy₀ ρ
    change E.symm (MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)) ∈ y₀.asIdeal
    have heq : E.symm (MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)) =
        MonoidAlgebra.single (ofAdd (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))) (1 : ℂ) := by
      apply E.injective
      rw [E.apply_symm_apply, hE_coord ρ]
    rw [heq, hy₀]
    intro hneg
    have hval : (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ))).1 (b (Sum.inl ρ)) = 1 := by
      have h1 := TauCeti.Toric.coe_regularDualSemigroupEquiv_fst_apply hi hσ.toIsToricCone hb
        (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ))) ρ
      change ((eAdd (eAdd.symm (Finsupp.single ρ 1, (0 : Fin m →₀ ℤ)))).1 ρ : ℤ) = _ at h1
      rw [eAdd.apply_symm_apply, Finsupp.single_eq_same] at h1
      exact h1.symm
    have hnonneg := (TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hσ.toIsToricCone
      (fun ρ' => hb ρ') _).mp hneg ρ
    rw [AddMonoidHom.neg_apply, hval] at hnonneg
    omega

/-- Localization embedding of `R = MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)` into
the torus Laurent algebra `MonoidAlgebra ℂ (Multiplicative ((idx →₀ ℤ) × (Fin m →₀ ℤ)))`, whose
spectrum map is an open immersion onto the complement of the coordinate hyperplanes. -/
private theorem mvPolynomial_tensor_torus_openImmersion_torus
    (idx : Type) [Fintype idx] (m : ℕ) :
    let R := MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
    let M_T := (idx →₀ ℤ) × (Fin m →₀ ℤ)
    let B_M := MonoidAlgebra ℂ (Multiplicative M_T)
    ∃ ι_M : R →ₐ[ℂ] B_M,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) ∧
      Set.range (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) =
        {y : Spec (CommRingCat.of R) | ∀ r : idx,
          MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ y.asIdeal} ∧
      (∀ r : idx, ι_M (MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ))) =
        MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ)) ∧
      (∀ g : Fin m →₀ ℤ, ι_M ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g (1 : ℂ)) =
        MonoidAlgebra.single (ofAdd ((0 : idx →₀ ℤ), g)) (1 : ℂ)) := by
  classical
  intro R M_T B_M
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let ι_M : R →ₐ[ℂ] B_M :=
    Algebra.TensorProduct.lift
      (MvPolynomial.aeval (fun r => MonoidAlgebra.single (ofAdd (Finsupp.single r (1 : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ)))
      (AddMonoidAlgebra.lift ℂ B_M (Fin m →₀ ℤ)
        { toFun := fun g => MonoidAlgebra.single (ofAdd ((0 : idx →₀ ℤ), toAdd g)) (1 : ℂ)
          map_one' := by rw [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, MonoidAlgebra.one_def]
          map_mul' := fun g₁ g₂ => by
            rw [toAdd_mul, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
              Prod.mk_add_mk, add_zero] })
      (fun _ _ => Commute.all _ _)
  let : Algebra R B_M := ι_M.toRingHom.toAlgebra
  let f_X : R := (∏ r : idx, MvPolynomial.X r) ⊗ₜ[ℂ] (1 : T_alg)
  have hι_fX : algebraMap R B_M f_X =
      MonoidAlgebra.single (ofAdd (∑ r : idx, Finsupp.single r (1 : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
    change ι_M ((∏ r : idx, MvPolynomial.X r) ⊗ₜ[ℂ] 1) = _
    dsimp only [ι_M]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, map_prod]
    have hpr : ∀ s : Finset idx,
        ∏ r ∈ s, MonoidAlgebra.single (ofAdd (Finsupp.single r (1 : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) =
        MonoidAlgebra.single (ofAdd (∑ r ∈ s, Finsupp.single r (1 : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
      intro s
      induction s using Finset.induction with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, Prod.mk_zero_zero, ofAdd_zero, MonoidAlgebra.one_def]
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MonoidAlgebra.single_mul_single,
          one_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero]
    trans (∏ r : idx, MonoidAlgebra.single (ofAdd (Finsupp.single r (1 : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ))
    · exact Finset.prod_congr rfl fun r _ => MvPolynomial.aeval_X _ r
    · exact hpr Finset.univ
  have hι_M_inj : Function.Injective ι_M := by
    let eAddAlg := mvPolynomialTensorTorusAlgEquiv idx m
    let embM : Multiplicative ((idx →₀ ℕ) × (Fin m →₀ ℤ)) →* Multiplicative M_T :=
      { toFun := fun g => ofAdd ((toAdd g).1.mapRange (Nat.cast : ℕ → ℤ) (Nat.cast_zero), (toAdd g).2)
        map_one' := by
          rw [toAdd_one, Prod.fst_zero, Prod.snd_zero, Finsupp.mapRange_zero, Prod.mk_zero_zero,
            ofAdd_zero]
        map_mul' := fun g₁ g₂ => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
          congr 2
          ext r; simp }
    have hembM_inj : Function.Injective embM := by
      intro g₁ g₂ h
      have h1 := ofAdd.injective h
      apply toAdd.injective
      apply Prod.ext
      · ext r
        have h2 := congrArg (fun p : M_T => p.1 r) h1
        simpa [embM] using h2
      · exact congrArg (fun p : M_T => p.2) h1
    have hcomp_M : ι_M.comp eAddAlg.symm.toAlgHom =
        (MonoidAlgebra.mapDomainAlgHom ℂ ℂ embM).comp
          (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _).toAlgHom := by
      apply AddMonoidAlgebra.algHom_ext
      · intro p
        change ι_M (eAddAlg.symm (AddMonoidAlgebra.single p 1)) = _
        have hsymm : eAddAlg.symm (AddMonoidAlgebra.single p 1) =
            MvPolynomial.monomial p.1 (1 : ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single p.2 (1 : ℂ) := by
          change (mvPolynomialTensorTorusAlgEquiv idx m).symm (AddMonoidAlgebra.single p 1) = _
          simp [mvPolynomialTensorTorusAlgEquiv]
        rw [hsymm]
        dsimp only [ι_M]
        rw [Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        have hmon : MvPolynomial.aeval
            (fun r => MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ))
            (MvPolynomial.monomial p.1 (1 : ℂ)) =
            MonoidAlgebra.single (ofAdd (p.1.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero, (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
          rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
          have hpr : ∀ s : Finset idx,
              ∏ r ∈ s, (MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ)) ^ (p.1 r) =
              MonoidAlgebra.single (ofAdd (∑ r ∈ s, Finsupp.single r (p.1 r : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
            intro s
            induction s using Finset.induction with
            | empty =>
              rw [Finset.prod_empty, Finset.sum_empty, Prod.mk_zero_zero, ofAdd_zero, MonoidAlgebra.one_def]
            | insert r s hr ih =>
              rw [Finset.prod_insert hr, Finset.sum_insert hr, ih]
              have hpow : ∀ n : ℕ,
                  (MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ)) ^ n =
                  MonoidAlgebra.single (ofAdd (Finsupp.single r (n : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
                intro n
                induction n with
                | zero =>
                  rw [pow_zero, Nat.cast_zero, Finsupp.single_zero, Prod.mk_zero_zero, ofAdd_zero,
                    MonoidAlgebra.one_def]
                | succ n ihn =>
                  rw [pow_succ, ihn, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
                    Prod.mk_add_mk, add_zero, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one]
              rw [hpow (p.1 r), MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
                Prod.mk_add_mk, add_zero]
          rw [hpr p.1.support]
          congr 3; ext r
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange_apply]
          by_cases hr : r ∈ p.1.support
          · rw [Finset.sum_eq_single r]
            · simp
            · intro b _ hne; simp [hne]
            · intro h; exact absurd hr h
          · rw [Finset.sum_eq_zero]
            · simp [Finsupp.notMem_support_iff.mp hr]
            · intro b hb
              have hne : b ≠ r := fun h => hr (h ▸ hb)
              simp [hne]
        rw [hmon, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero,
          zero_add]
        simp [embM]
      · exact Subsingleton.elim _ _
    intro x y hxy
    have h1 : (ι_M.comp eAddAlg.symm.toAlgHom) (eAddAlg x) = (ι_M.comp eAddAlg.symm.toAlgHom) (eAddAlg y) := by
      change ι_M (eAddAlg.symm (eAddAlg x)) = ι_M (eAddAlg.symm (eAddAlg y))
      rw [eAddAlg.symm_apply_apply, eAddAlg.symm_apply_apply, hxy]
    rw [hcomp_M] at h1
    have h2 := MonoidAlgebra.mapDomain_injective hembM_inj h1
    have h3 := (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _).injective h2
    exact eAddAlg.injective h3
  have hloc_M : IsLocalization.Away f_X B_M := by
    refine IsLocalization.Away.mk f_X ?_ ?_ (fun a b hab => ⟨0, by simp [hι_M_inj hab]⟩)
    · rw [hι_fX]
      exact isUnit_iff_exists_inv.mpr
        ⟨MonoidAlgebra.single (ofAdd (-(∑ r : idx, Finsupp.single r 1), (0 : Fin m →₀ ℤ))) (1 : ℂ), by
          rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Prod.mk_add_mk,
            add_neg_cancel, add_zero, Prod.mk_zero_zero, ofAdd_zero, ← MonoidAlgebra.one_def]⟩
    · intro s
      induction s using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add s₁ s₂ ih₁ ih₂ =>
        obtain ⟨k₁, a₁, h₁⟩ := ih₁
        obtain ⟨k₂, a₂, h₂⟩ := ih₂
        refine ⟨k₁ + k₂, a₁ * f_X ^ k₂ + a₂ * f_X ^ k₁, ?_⟩
        rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
          ← mul_assoc, h₁, mul_comm ((algebraMap R B_M) f_X ^ k₁), ← mul_assoc, h₂]
      | single g a =>
        obtain ⟨⟨u, v⟩, rfl⟩ := ofAdd.surjective g
        let k : ℕ := ∑ r : idx, (- u r).toNat
        have hnonneg : ∀ r : idx, 0 ≤ u r + (k : ℤ) := fun r => by
          have hle : (- u r).toNat ≤ k :=
            Finset.single_le_sum (f := fun r => (- u r).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          omega
        let d : idx →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun r => (u r + (k : ℤ)).toNat)
        refine ⟨k, MvPolynomial.monomial d a ⊗ₜ[ℂ] AddMonoidAlgebra.single v (1 : ℂ), ?_⟩
        have hpow_fX : algebraMap R B_M (f_X ^ k) =
            MonoidAlgebra.single (ofAdd (k • ∑ r : idx, Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
          induction k with
          | zero => rw [pow_zero, map_one, zero_smul, Prod.mk_zero_zero, ofAdd_zero, MonoidAlgebra.one_def]
          | succ n ihn =>
            rw [pow_succ, map_mul, ihn, hι_fX, MonoidAlgebra.single_mul_single, one_mul,
              ← ofAdd_add, Prod.mk_add_mk, add_zero, succ_nsmul]
        rw [← map_pow, hpow_fX, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add, Prod.mk_add_mk, add_zero]
        change _ = ι_M (MvPolynomial.monomial d a ⊗ₜ[ℂ] AddMonoidAlgebra.single v 1)
        dsimp only [ι_M]
        rw [Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Finsupp.prod]
        have hpr : ∀ s : Finset idx,
            ∏ r ∈ s, (MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ)) ^ (d r) =
            MonoidAlgebra.single (ofAdd (∑ r ∈ s, Finsupp.single r (d r : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty, Prod.mk_zero_zero, ofAdd_zero, MonoidAlgebra.one_def]
          | insert r s hr ih =>
            rw [Finset.prod_insert hr, Finset.sum_insert hr, ih]
            have hpow : ∀ n : ℕ,
                (MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ)) ^ n =
                MonoidAlgebra.single (ofAdd (Finsupp.single r (n : ℤ), (0 : Fin m →₀ ℤ))) (1 : ℂ) := by
              intro n
              induction n with
              | zero =>
                rw [pow_zero, Nat.cast_zero, Finsupp.single_zero, Prod.mk_zero_zero, ofAdd_zero,
                  MonoidAlgebra.one_def]
              | succ n ihn =>
                rw [pow_succ, ihn, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
                  Prod.mk_add_mk, add_zero, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one]
            rw [hpow (d r), MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
              Prod.mk_add_mk, add_zero]
        rw [hpr d.support, smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
          Prod.mk_add_mk, add_zero, zero_add, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        congr 3; ext r
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
          nsmul_eq_mul, Finsupp.single_apply]
        rw [Finset.sum_ite_eq' Finset.univ r]
        simp only [Finset.mem_univ, ↓reduceIte, mul_one]
        by_cases hr : r ∈ d.support
        · rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            change u r + (k : ℤ) = ((u r + (k : ℤ)).toNat : ℤ)
            exact (Int.toNat_of_nonneg (hnonneg r)).symm
          · intro b _ hne; simp [hne]
          · intro h; exact absurd hr h
        · rw [Finset.sum_eq_zero]
          · have h0 : (u r + (k : ℤ)).toNat = 0 := Finsupp.notMem_support_iff.mp hr
            have h1 := hnonneg r
            omega
          · intro b hb
            have hne : b ≠ r := fun h => hr (h ▸ hb)
            simp [hne]
  have hspec_ι_oi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) :=
    IsOpenImmersion.of_isLocalization f_X
  have hspec_ι_range : Set.range (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) =
      {y : Spec (CommRingCat.of R) | ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∉ y.asIdeal} := by
    change Set.range (PrimeSpectrum.comap (algebraMap R B_M)) = _
    rw [PrimeSpectrum.localization_away_comap_range B_M f_X]
    ext y
    change f_X ∉ y.asIdeal ↔ _
    have hprod_mem : f_X ∈ y.asIdeal ↔ ∃ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal := by
      have htmul : ∀ s : Finset idx,
          ((∏ r ∈ s, (MvPolynomial.X r : MvPolynomial idx ℂ)) ⊗ₜ[ℂ] (1 : T_alg)) =
          ∏ r ∈ s, ((MvPolynomial.X r : MvPolynomial idx ℂ) ⊗ₜ[ℂ] (1 : T_alg)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert r s hr ih =>
          rw [Finset.prod_insert hr, Finset.prod_insert hr, ← ih,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change ((∏ r : idx, MvPolynomial.X r) ⊗ₜ[ℂ] (1 : T_alg)) ∈ y.asIdeal ↔ _
      rw [htmul Finset.univ, y.isPrime.prod_mem_iff]
      simp
    rw [hprod_mem, not_exists]
    rfl
  refine ⟨ι_M, hspec_ι_oi, hspec_ι_range, ?_, ?_⟩
  · intro r
    dsimp only [ι_M]
    rw [Algebra.TensorProduct.lift_tmul, MvPolynomial.aeval_X, map_one, mul_one]
  · intro g
    dsimp only [ι_M]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AddMonoidAlgebra.lift_single, one_smul]
    rfl

section SplitTorusLeftMul

open scoped CategoryTheory.MonObj

/-- Left multiplication by a `ℂ`-point of `TauCeti.SplitTorus.groupScheme ℂ I` induced by a
character `χ` corresponds on `Spec (MonoidAlgebra ℂ G)` to the diagonal character scaling
`single g 1 ↦ χ g • single g 1`. -/
private theorem splitTorus_left_mul_spec_eq {I : Type} [Finite I]
    (χ : TauCeti.SplitTorus.characterGroup I →* ℂˣ)
    (eG₂ : (TauCeti.SplitTorus.groupScheme ℂ I).X.left ≅
      Spec (CommRingCat.of (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup I))))
    (heG₂_eq : eG₂ = eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup I)))
    (heG₂_hom : eG₂.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup I)))) =
      (TauCeti.SplitTorus.groupScheme ℂ I).X.hom)
    (unitIso : 𝟙_ (Over 𝐒) ≅ (Spec (CommRingCat.of ℂ)).asOver 𝐒)
    (scaleG_alg : MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup I) →ₐ[ℂ]
      MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup I))
    (hscaleG : ∀ g, scaleG_alg (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g (χ g : ℂ)) :
    ∃ t_G : (Spec (CommRingCat.of ℂ)).asOver 𝐒 ⟶ (TauCeti.SplitTorus.groupScheme ℂ I).X,
      (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit (TauCeti.SplitTorus.groupScheme ℂ I).X ≫
          unitIso.hom ≫ t_G)
        (𝟙 (TauCeti.SplitTorus.groupScheme ℂ I).X) ≫ MonObj.mul).left =
        eG₂.hom ≫ Spec.map (CommRingCat.ofHom scaleG_alg.toRingHom) ≫ eG₂.inv := by
  let G := TauCeti.SplitTorus.characterGroup I
  let B_G := MonoidAlgebra ℂ G
  let T_G := (TauCeti.SplitTorus.groupScheme ℂ I).X
  let t_G : (Spec (CommRingCat.of ℂ)).asOver 𝐒 ⟶ T_G :=
    (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := ℂ) (A := ℂ) G).symm χ
  refine ⟨t_G, ?_⟩
  let p_spec : (Spec (CommRingCat.of B_G)).asOver 𝐒 ⟶ T_G :=
    Over.homMk eG₂.inv (by
      change eG₂.inv ≫ T_G.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G))
      rw [← heG₂_hom, Iso.inv_hom_id_assoc])
  let p_const : (Spec (CommRingCat.of B_G)).asOver 𝐒 ⟶ T_G :=
    (Spec.map (CommRingCat.ofHom (Algebra.ofId ℂ B_G).toRingHom)).asOver 𝐒 ≫ t_G
  have hp_spec_char : ∀ g : G,
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := ℂ) (A := B_G) G p_spec g : B_G) =
        MonoidAlgebra.single g (1 : ℂ) := by
    intro g
    rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe]
    have hleft := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (R := ℂ) (A := B_G) G p_spec
    have hid : p_spec.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) = 𝟙 _ := by
      change eG₂.inv ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) = 𝟙 _
      rw [heG₂_eq]
      exact (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G)).inv_hom_id
    rw [hid] at hleft
    have hring : (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := B_G) G p_spec).ofConv.toRingHom =
        RingHom.id B_G := by
      apply RingHom.ext; intro x
      have hspec : Spec.map (CommRingCat.ofHom
          (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := B_G) G p_spec).ofConv.toRingHom) =
          Spec.map (CommRingCat.ofHom (RingHom.id B_G)) := by
        rw [show CommRingCat.ofHom (RingHom.id B_G) = 𝟙 _ from rfl, Spec.map_id]
        exact hleft.symm
      exact ConcreteCategory.congr_hom (Spec.map_injective hspec) x
    exact RingHom.congr_fun hring (MonoidAlgebra.single g 1)
  have hp_const_char : ∀ g : G,
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv (R := ℂ) (A := B_G) G p_const g : B_G) =
        algebraMap ℂ B_G (χ g : ℂ) := by
    intro g
    have hnat := TauCeti.DiagonalizableGroup.schemePointsMulEquiv_mapValue (R := ℂ) (A := ℂ) (B := B_G)
      G (Algebra.ofId ℂ B_G) t_G
    have h1 := congrArg (fun (f : G →* B_Gˣ) => (f g : B_G)) hnat
    simpa [p_const, t_G] using h1
  have hprod_eq : p_const * p_spec =
      p_spec ≫ CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul := by
    change CartesianMonoidalCategory.lift p_const p_spec ≫ MonObj.mul = _
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.comp_lift]
      dsimp only [p_const]
      rw [← Category.assoc p_spec, ← Category.assoc (p_spec ≫ _)]
      congr 1
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (Algebra.ofId ℂ B_G).toRingHom) = _
      have h1 : (p_spec ≫ SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom).left =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) := by
        have hw := Over.w (p_spec ≫ SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom)
        have hid : ((Spec (CommRingCat.of ℂ)).asOver 𝐒).hom = 𝟙 𝐒 := by
          change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 𝐒
          rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from
            CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id]
        rw [hid] at hw
        change (p_spec ≫ SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom).left ≫ 𝟙 𝐒 =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) at hw
        exact (Category.comp_id _).symm.trans hw
      exact h1.symm
    · simp
  have hchar_mul : ∀ g : G,
      (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := B_G) G
        (p_const * p_spec)).ofConv (MonoidAlgebra.single g 1) =
      scaleG_alg (MonoidAlgebra.single g 1) := by
    intro g
    rw [← TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe, map_mul]
    change (TauCeti.DiagonalizableGroup.schemePointsMulEquiv G p_const g : B_G) *
      (TauCeti.DiagonalizableGroup.schemePointsMulEquiv G p_spec g : B_G) = _
    rw [hp_const_char g, hp_spec_char g, hscaleG g]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  have halg_eq : (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := B_G) G
      (p_const * p_spec)).ofConv = scaleG_alg := by
    apply MonoidAlgebra.algHom_ext
    · exact hchar_mul
    · exact Subsingleton.elim _ _
  have hleft := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
    (R := ℂ) (A := B_G) G (p_const * p_spec)
  change (p_const * p_spec).left ≫ eqToHom _ =
    Spec.map (CommRingCat.ofHom ((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := B_G) G
      (p_const * p_spec)).ofConv.toRingHom)) at hleft
  rw [halg_eq, hprod_eq] at hleft
  have hleft' : (eG₂.inv ≫ (CartesianMonoidalCategory.lift
      (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul).left) ≫
      eG₂.hom = Spec.map (CommRingCat.ofHom scaleG_alg.toRingHom) := by
    change (eG₂.inv ≫ (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul).left) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) = _ at hleft
    rw [heG₂_eq] at hleft ⊢
    exact hleft
  calc (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul).left
      = eG₂.hom ≫ ((eG₂.inv ≫ (CartesianMonoidalCategory.lift
          (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul).left) ≫
          eG₂.hom) ≫ eG₂.inv := by simp [Category.assoc]
    _ = eG₂.hom ≫ Spec.map (CommRingCat.ofHom scaleG_alg.toRingHom) ≫ eG₂.inv := by rw [hleft']

end SplitTorusLeftMul

/-- In a Cartesian monoidal category, left translation on a `ModObj` by a point `t` of a `GrpObj`
and left translation by `t ≫ GrpObj.inv` are two-sided inverses. -/
theorem modObj_left_translate_comp_inv
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (T X : C) [GrpObj T] [ModObj T X] (t : 𝟙_ C ⟶ T) :
    (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X) ≫
      ModObj.smul (C := C) (D := C) (M := T) (X := X)) ≫
    (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X) ≫
      ModObj.smul (C := C) (D := C) (M := T) (X := X)) = 𝟙 X := by
  have hcomp :
      (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X) ≫
        ModObj.smul (C := C) (D := C) (M := T) (X := X)) ≫
      CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X) =
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv)
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X)) ≫
        (T ◁ ModObj.smul (C := C) (D := C) (M := T) (X := X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc _ (SemiCartesianMonoidalCategory.toUnit X) (t ≫ GrpObj.inv),
        ← Category.assoc (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X))]
      exact congrArg (· ≫ t ≫ GrpObj.inv) (Subsingleton.elim (α := X ⟶ 𝟙_ C) _ _)
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
  rw [← Category.assoc, hcomp, Category.assoc, ModObj.mul_smul_self_flip]
  have hassoc :
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv)
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X)) ≫
        (α_ T T X).inv =
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T))
        (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [← Category.assoc, hassoc, CartesianMonoidalCategory.lift_whiskerRight_assoc,
    Category.assoc, Category.assoc, GrpObj.left_inv]
  have hone :
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫
          SemiCartesianMonoidalCategory.toUnit T ≫ (MonObj.one (X := T))) (𝟙 X) =
      (λ_ X).inv ≫ ((MonObj.one (X := T)) ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc (SemiCartesianMonoidalCategory.toUnit X),
        ← Category.assoc (SemiCartesianMonoidalCategory.toUnit X ≫ t),
        ← Category.assoc (λ_ X).inv]
      exact congrArg (· ≫ MonObj.one) (Subsingleton.elim (α := X ⟶ 𝟙_ C) _ _)
    · simp
  rw [hone, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]

/-- Companion to `modObj_left_translate_comp_inv`: left translation by `t ≫ GrpObj.inv` followed by
left translation by `t` is the identity. -/
theorem modObj_left_translate_inv_comp
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (T X : C) [GrpObj T] [ModObj T X] (t : 𝟙_ C ⟶ T) :
    (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X) ≫
      ModObj.smul (C := C) (D := C) (M := T) (X := X)) ≫
    (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X) ≫
      ModObj.smul (C := C) (D := C) (M := T) (X := X)) = 𝟙 X := by
  have hcomp :
      (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X) ≫
        ModObj.smul (C := C) (D := C) (M := T) (X := X)) ≫
      CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X) =
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t)
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X)) ≫
        (T ◁ ModObj.smul (C := C) (D := C) (M := T) (X := X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc _ (SemiCartesianMonoidalCategory.toUnit X) t,
        ← Category.assoc (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X))]
      exact congrArg (· ≫ t) (Subsingleton.elim (α := X ⟶ 𝟙_ C) _ _)
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
  rw [← Category.assoc, hcomp, Category.assoc, ModObj.mul_smul_self_flip]
  have hassoc :
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t)
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ GrpObj.inv) (𝟙 X)) ≫
        (α_ T T X).inv =
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫ CartesianMonoidalCategory.lift (𝟙 T) GrpObj.inv)
        (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [← Category.assoc, hassoc, CartesianMonoidalCategory.lift_whiskerRight_assoc,
    Category.assoc, Category.assoc, GrpObj.right_inv]
  have hone :
      CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit X ≫ t ≫
          SemiCartesianMonoidalCategory.toUnit T ≫ (MonObj.one (X := T))) (𝟙 X) =
      (λ_ X).inv ≫ ((MonObj.one (X := T)) ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc (SemiCartesianMonoidalCategory.toUnit X),
        ← Category.assoc (SemiCartesianMonoidalCategory.toUnit X ≫ t),
        ← Category.assoc (λ_ X).inv]
      exact congrArg (· ≫ MonObj.one) (Subsingleton.elim (α := X ⟶ 𝟙_ C) _ _)
    · simp
  rw [hone, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]

/-- Equivariant compatibility of an embedding `T ⟶ X` with left translation by a point `t : 𝟙_ C ⟶ T`. -/
private theorem modObj_embedding_left_translate
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (T X : C) [MonObj T] [ModObj T X] (emb : T ⟶ X)
    (hext : (T ◁ emb) ≫ ModObj.smul (C := C) (D := C) (M := T) (X := X) = MonObj.mul ≫ emb)
    (t : 𝟙_ C ⟶ T) :
    emb ≫ (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit X ≫ t) (𝟙 X) ≫
      ModObj.smul (C := C) (D := C) (M := T) (X := X)) =
    (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T ≫ t) (𝟙 T) ≫
      MonObj.mul) ≫ emb := by
  rw [Category.assoc (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T ≫ t) (𝟙 T)),
    ← hext, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
      ← Category.assoc emb]
    exact congrArg (· ≫ t) (Subsingleton.elim (α := T ⟶ 𝟙_ C) _ _)
  · simp

/-- Lifting the dense torus embedding of a `ToricVarietyOver 𝐒` model to a `Spec`-level
isomorphism over `Spec ℂ` between the coordinate rings of the split torus and the open torus in
`Spec (MvPolynomial idx ℂ ⊗ AddMonoidAlgebra ℂ (Fin m →₀ ℤ))`. -/
private theorem exists_torus_spec_iso
    (Y₂ : ToricVarietyOver 𝐒) (idx : Type) [Fintype idx] (m : ℕ)
    (ψ : Y₂.X.left ≅ Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))))
    (hψ_over : ψ.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)))) = Y₂.X.hom)
    (hψ_torus : ∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
      ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ (ψ.hom y).asIdeal)
    (ι_M : (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative ((idx →₀ ℤ) × (Fin m →₀ ℤ))))
    (hspec_ι_oi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ι_M.toRingHom)))
    (hspec_ι_range : Set.range (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) =
      {y | ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ y.asIdeal})
    (eG₁ : (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X.left ≅
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.left)
    (heG₁ : eG₁ = (Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso
      (splitTorusOverSpecIso ℂ (ULift (Fin Y₂.rank)))))
    (eG₂ : (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.left ≅
      Spec (CommRingCat.of (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))))))
    (heG₂ : eG₂ = eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))))) :
    ∃ eGM : Spec (CommRingCat.of (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))))) ≅
        Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative ((idx →₀ ℤ) × (Fin m →₀ ℤ))))),
      (eG₂.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank)))))) =
        (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.hom) ∧
      (eGM.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative ((idx →₀ ℤ) × (Fin m →₀ ℤ)))))) =
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))))))) ∧
      (Y₂.embedding.left ≫ ψ.hom =
        eG₁.hom ≫ eG₂.hom ≫ eGM.hom ≫ Spec.map (CommRingCat.ofHom ι_M.toRingHom)) := by
  classical
  let R := MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let M_T := (idx →₀ ℤ) × (Fin m →₀ ℤ)
  let B_M := MonoidAlgebra ℂ (Multiplicative M_T)
  let G := TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))
  let B_G := MonoidAlgebra ℂ G
  let T_Y := (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X
  have hemb_in : Set.range (Y₂.embedding.left ≫ ψ.hom) ⊆
      Set.range (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) := by
    rw [hspec_ι_range]
    rintro _ ⟨t, rfl⟩
    exact (hψ_torus (Y₂.embedding.left t)).mp ⟨t, rfl⟩
  let eT_hom : T_Y.left ⟶ Spec (CommRingCat.of B_M) :=
    IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom ι_M.toRingHom)) (Y₂.embedding.left ≫ ψ.hom) hemb_in
  have heT_fac : eT_hom ≫ Spec.map (CommRingCat.ofHom ι_M.toRingHom) = Y₂.embedding.left ≫ ψ.hom :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion eT_hom := by
    have : IsOpenImmersion (eT_hom ≫ Spec.map (CommRingCat.ofHom ι_M.toRingHom)) := by
      rw [heT_fac]
      have := Y₂.embedding_isOpenImmersion
      infer_instance
    exact IsOpenImmersion.of_comp eT_hom (Spec.map (CommRingCat.ofHom ι_M.toRingHom))
  have heT_surj : Surjective eT_hom := ⟨fun z => by
    have hz : ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∉
        (Spec.map (CommRingCat.ofHom ι_M.toRingHom) z).asIdeal := by
      have hmem : Spec.map (CommRingCat.ofHom ι_M.toRingHom) z ∈
          {y : Spec (CommRingCat.of R) | ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∉ y.asIdeal} :=
        hspec_ι_range ▸ ⟨z, rfl⟩
      exact hmem
    let y : Y₂.X.left := ψ.inv (Spec.map (CommRingCat.ofHom ι_M.toRingHom) z)
    have hy_in : y ∈ Set.range Y₂.embedding.left :=
      (hψ_torus y).mpr (by simpa [y] using hz)
    obtain ⟨t, ht⟩ := hy_in
    refine ⟨t, hspec_ι_oi.base_open.injective ?_⟩
    have h1 := congrFun (congrArg (fun m => m.base) heT_fac) t
    simpa [y, ht] using h1⟩
  have : IsIso eT_hom := (isIso_iff_isOpenImmersion_and_surjective eT_hom).mpr ⟨inferInstance, heT_surj⟩
  let eT : T_Y.left ≅ Spec (CommRingCat.of B_M) := asIso eT_hom
  have heG₂_hom : eG₂.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) =
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.hom := by
    rw [heG₂]
    have haux : ∀ (H₁ H₂ : Grp (Over 𝐒)) (_ : H₁ = H₂)
        (A : CommRingCat) (pf : H₁.X.left = Spec A) (pf' : H₂.X.left = Spec A)
        (f : Spec A ⟶ 𝐒),
        eqToHom pf' ≫ f = H₂.X.hom → eqToHom pf ≫ f = H₁.X.hom := by
      rintro H₁ _ rfl A pf pf' f hf; exact hf
    exact haux _ _ (TauCeti.DiagonalizableGroup.groupScheme_def ℂ G) _
      (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) _ _
      (TauCeti.hopfSpec_obj_X_hom ℂ (TauCeti.DiagonalizableGroup.coordinateRing ℂ G).obj).symm
  let eGM : Spec (CommRingCat.of B_G) ≅ Spec (CommRingCat.of B_M) :=
    eG₂.symm ≪≫ eG₁.symm ≪≫ eT
  have heGM_over : eGM.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_M)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) := by
    have heT_over : eT.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_M)) = T_Y.hom := by
      have hι_C : Spec.map (CommRingCat.ofHom ι_M.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B_M)) := by
        rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
        exact ι_M.commutes
      rw [← hι_C, ← Category.assoc, asIso_hom, heT_fac, Category.assoc,
        hψ_over, Over.w Y₂.embedding]
    have heG₁_over : eG₁.inv ≫ T_Y.hom =
        (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.hom := by
      rw [heG₁]
      exact Over.w ((Grp.forget (Over 𝐒)).map (splitTorusOverSpecIso ℂ (ULift (Fin Y₂.rank))).inv)
    calc eGM.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_M))
        = eG₂.inv ≫ eG₁.inv ≫ eT.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_M)) := by
          simp only [eGM, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      _ = eG₂.inv ≫ eG₁.inv ≫ T_Y.hom := by rw [heT_over]
      _ = eG₂.inv ≫ (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.hom := by
          rw [heG₁_over]
      _ = eG₂.inv ≫ eG₂.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) := by rw [← heG₂_hom]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ B_G)) := by rw [Iso.inv_hom_id_assoc]
  have hemb_ψ : Y₂.embedding.left ≫ ψ.hom =
      eG₁.hom ≫ eG₂.hom ≫ eGM.hom ≫ Spec.map (CommRingCat.ofHom ι_M.toRingHom) := by
    rw [← heT_fac]
    simp only [eGM, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  exact ⟨eGM, heG₂_hom, heGM_over, hemb_ψ⟩

/-- Extracting a `ℂ`-algebra map and additive lattice isomorphism from a `Spec ℂ`-isomorphism
between spectra of Laurent monoid algebras of free finite-rank abelian groups. -/
private theorem monoidAlgebra_spec_iso_character_equiv
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module.Free ℤ M₁] [Module.Finite ℤ M₁]
    [AddCommGroup M₂] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
    (eGM : Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative M₂))) ≅
      Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative M₁))))
    (heGM_over : eGM.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative M₁)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative M₂))))) :
    ∃ (φAlg : MonoidAlgebra ℂ (Multiplicative M₁) →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative M₂))
      (α : M₁ ≃+ M₂) (u_fwd : Multiplicative M₁ →* ℂˣ),
      (Spec.map (CommRingCat.ofHom φAlg.toRingHom) = eGM.hom) ∧
      (∀ x : M₁, φAlg (MonoidAlgebra.single (ofAdd x) (1 : ℂ)) =
        MonoidAlgebra.single (ofAdd (α x)) (u_fwd (ofAdd x) : ℂ)) := by
  let B₁ := MonoidAlgebra ℂ (Multiplicative M₁)
  let B₂ := MonoidAlgebra ℂ (Multiplicative M₂)
  let φRing : B₁ →+* B₂ := (Spec.preimage eGM.hom).hom
  let φRingInv : B₂ →+* B₁ := (Spec.preimage eGM.inv).hom
  have hφ_spec : Spec.map (CommRingCat.ofHom φRing) = eGM.hom := Spec.map_preimage eGM.hom
  have hφInv_spec : Spec.map (CommRingCat.ofHom φRingInv) = eGM.inv := Spec.map_preimage eGM.inv
  let φAlg : B₁ →ₐ[ℂ] B₂ :=
    { toRingHom := φRing
      commutes' := fun a => by
        have hcomp : Spec.map (CommRingCat.ofHom (φRing.comp (algebraMap ℂ B₁))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ B₂)) := by
          rw [show CommRingCat.ofHom (φRing.comp (algebraMap ℂ B₁)) =
              CommRingCat.ofHom (algebraMap ℂ B₁) ≫ CommRingCat.ofHom φRing from rfl,
            Spec.map_comp, hφ_spec, heGM_over]
        exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) a }
  let φAlgInv : B₂ →ₐ[ℂ] B₁ :=
    { toRingHom := φRingInv
      commutes' := fun a => by
        have hcomp : Spec.map (CommRingCat.ofHom (φRingInv.comp (algebraMap ℂ B₂))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ B₁)) := by
          rw [show CommRingCat.ofHom (φRingInv.comp (algebraMap ℂ B₂)) =
              CommRingCat.ofHom (algebraMap ℂ B₂) ≫ CommRingCat.ofHom φRingInv from rfl,
            Spec.map_comp, hφInv_spec, ← heGM_over, ← Category.assoc, eGM.inv_hom_id,
            Category.id_comp]
        exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) a }
  have hφ_left : ∀ x : B₁, φAlgInv (φAlg x) = x := fun x => by
    have hcomp : Spec.map (CommRingCat.ofHom (φRingInv.comp φRing)) =
        Spec.map (CommRingCat.ofHom (RingHom.id B₁)) := by
      rw [show CommRingCat.ofHom (φRingInv.comp φRing) =
          CommRingCat.ofHom φRing ≫ CommRingCat.ofHom φRingInv from rfl,
        Spec.map_comp, hφ_spec, hφInv_spec, eGM.inv_hom_id,
        show CommRingCat.ofHom (RingHom.id B₁) = 𝟙 _ from rfl, Spec.map_id]
    exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) x
  have hφ_right : ∀ y : B₂, φAlg (φAlgInv y) = y := fun y => by
    have hcomp : Spec.map (CommRingCat.ofHom (φRing.comp φRingInv)) =
        Spec.map (CommRingCat.ofHom (RingHom.id B₂)) := by
      rw [show CommRingCat.ofHom (φRing.comp φRingInv) =
          CommRingCat.ofHom φRingInv ≫ CommRingCat.ofHom φRing from rfl,
        Spec.map_comp, hφ_spec, hφInv_spec, eGM.hom_inv_id,
        show CommRingCat.ofHom (RingHom.id B₂) = 𝟙 _ from rfl, Spec.map_id]
    exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) y
  obtain ⟨α_fwd, u_fwd, hfwd⟩ := monoidAlgebra_algHom_single_decomp φAlg
  obtain ⟨α_inv, u_inv, hinv⟩ := monoidAlgebra_algHom_single_decomp φAlgInv
  have hα_left : ∀ x : M₁, α_inv (α_fwd x) = x := fun x => by
    have h1 := hφ_left (MonoidAlgebra.single (ofAdd x) (1 : ℂ))
    rw [hfwd x, show MonoidAlgebra.single (ofAdd (α_fwd x)) (u_fwd (ofAdd x) : ℂ) =
        (u_fwd (ofAdd x) : ℂ) • MonoidAlgebra.single (ofAdd (α_fwd x)) (1 : ℂ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, hinv (α_fwd x),
      MonoidAlgebra.smul_single, smul_eq_mul] at h1
    have h2 := congrArg (fun f : B₁ => f.coeff (ofAdd x)) h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    by_contra hne
    rw [Finsupp.single_eq_of_ne (fun h => hne (ofAdd.injective h.symm))] at h2
    exact zero_ne_one h2
  have hα_right : ∀ y : M₂, α_fwd (α_inv y) = y := fun y => by
    have h1 := hφ_right (MonoidAlgebra.single (ofAdd y) (1 : ℂ))
    rw [hinv y, show MonoidAlgebra.single (ofAdd (α_inv y)) (u_inv (ofAdd y) : ℂ) =
        (u_inv (ofAdd y) : ℂ) • MonoidAlgebra.single (ofAdd (α_inv y)) (1 : ℂ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, hfwd (α_inv y),
      MonoidAlgebra.smul_single, smul_eq_mul] at h1
    have h2 := congrArg (fun f : B₂ => f.coeff (ofAdd y)) h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    by_contra hne
    rw [Finsupp.single_eq_of_ne (fun h => hne (ofAdd.injective h.symm))] at h2
    exact zero_ne_one h2
  let α : M₁ ≃+ M₂ :=
    { toFun := α_fwd, invFun := α_inv, left_inv := hα_left, right_inv := hα_right,
      map_add' := α_fwd.map_add' }
  exact ⟨φAlg, α, u_fwd, hφ_spec, hfwd⟩

/-- Realizing every diagonal scaling on `Spec (MvPolynomial idx ℂ ⊗ AddMonoidAlgebra ℂ (Fin m →₀ ℤ))`
as left translation by a `ℂ`-point of the dense torus of a `ToricVarietyOver 𝐒` model. -/
private theorem exists_torus_point_realizing_diagonal_scale
    (Y₂ : ToricVarietyOver 𝐒) (idx : Type) [Fintype idx] (m : ℕ)
    (ψ : Y₂.X.left ≅ Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))))
    (hψ_over : ψ.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)))) = Y₂.X.hom)
    (hψ_torus : ∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
      ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ (ψ.hom y).asIdeal)
    (c : (idx → ℂˣ) × (Fin m → ℂˣ)) :
    ∃ t : 𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X,
      (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫ Y₂.action.smul).left ≫ ψ.hom =
      ψ.hom ≫ Spec.map (CommRingCat.ofHom (diagonalScaleEquiv idx m c).toRingHom) := by
  classical
  let R := MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let scale : R ≃ₐ[ℂ] R := diagonalScaleEquiv idx m c
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let M_T := (idx →₀ ℤ) × (Fin m →₀ ℤ)
  let G := TauCeti.SplitTorus.characterGroup (ULift (Fin Y₂.rank))
  let B_G := MonoidAlgebra ℂ G
  let T_Y := (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X
  let eG_grp := splitTorusOverSpecIso ℂ (ULift (Fin Y₂.rank))
  let eG₁ : T_Y.left ≅ (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.left :=
    (Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso eG_grp)
  let eG₂ : (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X.left ≅ Spec (CommRingCat.of B_G) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G)
  obtain ⟨ι_M, hspec_ι_oi, hspec_ι_range, hι_M_X, hι_M_T⟩ :=
    mvPolynomial_tensor_torus_openImmersion_torus idx m
  obtain ⟨eGM, heG₂_hom, heGM_over, hemb_eGM⟩ :=
    exists_torus_spec_iso Y₂ idx m ψ hψ_over hψ_torus ι_M hspec_ι_oi hspec_ι_range eG₁ rfl eG₂ rfl
  have : Module.Free ℤ M_T := inferInstance
  have : Module.Finite ℤ M_T := inferInstance
  have : Module.Free ℤ (ULift (Fin Y₂.rank) →₀ ℤ) := inferInstance
  have : Module.Finite ℤ (ULift (Fin Y₂.rank) →₀ ℤ) := inferInstance
  obtain ⟨φAlg, α, u_fwd, hφ_spec, hfwd⟩ :=
    monoidAlgebra_spec_iso_character_equiv (M₁ := M_T) (M₂ := ULift (Fin Y₂.rank) →₀ ℤ) eGM heGM_over
  have hemb_ψ : Y₂.embedding.left ≫ ψ.hom =
      eG₁.hom ≫ eG₂.hom ≫ Spec.map (CommRingCat.ofHom (φAlg.comp ι_M).toRingHom) := by
    rw [hemb_eGM, ← hφ_spec, ← Spec.map_comp]
    rfl
  let lam_c : Multiplicative M_T →* ℂˣ :=
    { toFun := fun g =>
        (∏ r : idx, (c.1 r) ^ ((toAdd g).1 r)) * (∏ j : Fin m, (c.2 j) ^ ((toAdd g).2 j))
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        rw [toAdd_mul]
        change (∏ r : idx, c.1 r ^ ((toAdd g₁).1 r + (toAdd g₂).1 r)) *
            (∏ j : Fin m, c.2 j ^ ((toAdd g₁).2 j + (toAdd g₂).2 j)) = _
        have h1 : (∏ r : idx, c.1 r ^ ((toAdd g₁).1 r + (toAdd g₂).1 r)) =
            (∏ r : idx, c.1 r ^ (toAdd g₁).1 r) * (∏ r : idx, c.1 r ^ (toAdd g₂).1 r) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r _ => zpow_add _ _ _
        have h2 : (∏ j : Fin m, c.2 j ^ ((toAdd g₁).2 j + (toAdd g₂).2 j)) =
            (∏ j : Fin m, c.2 j ^ (toAdd g₁).2 j) * (∏ j : Fin m, c.2 j ^ (toAdd g₂).2 j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => zpow_add _ _ _
        rw [h1, h2, mul_mul_mul_comm] }
  let χ : G →* ℂˣ := lam_c.comp α.symm.toMultiplicative.toMonoidHom
  let unitIso : 𝟙_ (Over 𝐒) ≅ (Spec (CommRingCat.of ℂ)).asOver 𝐒 :=
    Over.isoMk (Iso.refl 𝐒) (by
      change 𝟙 𝐒 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 𝐒
      rw [Category.id_comp, show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from
        CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id])
  let T_G := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin Y₂.rank))).X
  let scaleG_alg : B_G →ₐ[ℂ] B_G :=
    MonoidAlgebra.lift ℂ B_G G
      { toFun := fun g => MonoidAlgebra.single g (χ g : ℂ)
        map_one' := by rw [map_one, Units.val_one, MonoidAlgebra.one_def]
        map_mul' := fun g₁ g₂ => by
          rw [map_mul, Units.val_mul, MonoidAlgebra.single_mul_single] }
  have hscaleG : ∀ g : G, scaleG_alg (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g (χ g : ℂ) := fun g => by
    dsimp only [scaleG_alg]
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  obtain ⟨t_G, hmul_T_G⟩ :=
    splitTorus_left_mul_spec_eq χ eG₂ rfl heG₂_hom unitIso scaleG_alg hscaleG
  let t : 𝟙_ (Over 𝐒) ⟶ T_Y :=
    unitIso.hom ≫ t_G ≫ (Grp.forget (Over 𝐒)).map eG_grp.inv
  refine ⟨t, ?_⟩
  have hring_comm : scaleG_alg.comp (φAlg.comp ι_M) = (φAlg.comp ι_M).comp scale.toAlgHom := by
    have hbm : ∀ m_el : M_T,
        scaleG_alg (φAlg (MonoidAlgebra.single (ofAdd m_el) (1 : ℂ))) =
        (lam_c (ofAdd m_el) : ℂ) • φAlg (MonoidAlgebra.single (ofAdd m_el) (1 : ℂ)) := fun m_el => by
      rw [hfwd m_el, show MonoidAlgebra.single (ofAdd (α m_el)) (u_fwd (ofAdd m_el) : ℂ) =
          (u_fwd (ofAdd m_el) : ℂ) • MonoidAlgebra.single (ofAdd (α m_el)) (1 : ℂ) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]
      change (u_fwd (ofAdd m_el) : ℂ) • scaleG_alg (MonoidAlgebra.single (ofAdd (α m_el) : G) 1) =
        (lam_c (ofAdd m_el) : ℂ) • (u_fwd (ofAdd m_el) : ℂ) • MonoidAlgebra.single (ofAdd (α m_el) : G) (1 : ℂ)
      rw [hscaleG (ofAdd (α m_el) : G)]
      have h1 : (u_fwd (ofAdd m_el) : ℂ) • MonoidAlgebra.single (ofAdd (α m_el) : G) (χ (ofAdd (α m_el) : G) : ℂ) =
          MonoidAlgebra.single (ofAdd (α m_el) : G) ((u_fwd (ofAdd m_el) : ℂ) * (χ (ofAdd (α m_el) : G) : ℂ)) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul]
      have h2 : (lam_c (ofAdd m_el) : ℂ) • (u_fwd (ofAdd m_el) : ℂ) • MonoidAlgebra.single (ofAdd (α m_el) : G) (1 : ℂ) =
          MonoidAlgebra.single (ofAdd (α m_el) : G) ((lam_c (ofAdd m_el) : ℂ) * (u_fwd (ofAdd m_el) : ℂ)) := by
        rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
      have hχ : χ (ofAdd (α m_el) : G) = lam_c (ofAdd m_el) := by
        change lam_c (ofAdd (α.symm (α m_el))) = lam_c (ofAdd m_el)
        rw [α.symm_apply_apply m_el]
      have hmid : MonoidAlgebra.single (ofAdd (α m_el) : G) ((u_fwd (ofAdd m_el) : ℂ) * (χ (ofAdd (α m_el) : G) : ℂ)) =
          MonoidAlgebra.single (ofAdd (α m_el) : G) ((lam_c (ofAdd m_el) : ℂ) * (u_fwd (ofAdd m_el) : ℂ)) :=
        congrArg (MonoidAlgebra.single (ofAdd (α m_el) : G))
          ((mul_comm _ _).trans (congrArg (fun u : ℂˣ => (u : ℂ) * (u_fwd (ofAdd m_el) : ℂ)) hχ))
      exact (h1.trans hmid).trans h2.symm
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext; intro r
      change scaleG_alg (φAlg (ι_M (MvPolynomial.X r ⊗ₜ[ℂ] 1))) =
        φAlg (ι_M (scale (MvPolynomial.X r ⊗ₜ[ℂ] 1)))
      have h1 : ι_M (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) =
          MonoidAlgebra.single (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) (1 : ℂ) := hι_M_X r
      have h2 : scale (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) =
          (c.1 r : ℂ) • (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) := by
        dsimp only [scale, diagonalScaleEquiv]
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
        change (MvPolynomial.aeval (fun r => (c.1 r : ℂ) • MvPolynomial.X r) (MvPolynomial.X r)) ⊗ₜ[ℂ] (1 : T_alg) = _
        rw [MvPolynomial.aeval_X, TensorProduct.smul_tmul']
      rw [h2, map_smul, map_smul, h1, hbm]
      congr 1
      have hlam_u : lam_c (ofAdd (Finsupp.single r 1, (0 : Fin m →₀ ℤ))) = c.1 r := by
        dsimp only [lam_c]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.zero_apply, zpow_zero,
          Finset.prod_const_one, mul_one]
        rw [Finset.prod_eq_single r]
        · simp
        · intro b _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
      exact congrArg Units.val hlam_u
    · apply AddMonoidAlgebra.algHom_ext
      · intro g
        change scaleG_alg (φAlg (ι_M (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1))) =
          φAlg (ι_M (scale (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)))
        have h1 : ι_M ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1) =
            MonoidAlgebra.single (ofAdd ((0 : idx →₀ ℤ), g)) (1 : ℂ) := hι_M_T g
        have h2 : scale ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1) =
            (∏ j : Fin m, (c.2 j : ℂ) ^ (g j)) • ((1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1) := by
          dsimp only [scale, diagonalScaleEquiv]
          rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
          change (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ]
            (AddMonoidAlgebra.lift ℂ T_alg (Fin m →₀ ℤ) _ (AddMonoidAlgebra.single g 1)) = _
          rw [AddMonoidAlgebra.lift_single, one_smul]
          change (1 : MvPolynomial idx ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single g (∏ j : Fin m, (c.2 j : ℂ) ^ (g j)) = _
          rw [← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h2, map_smul, map_smul, h1, hbm]
        congr 1
        have hlam_u : lam_c (ofAdd ((0 : idx →₀ ℤ), g)) = ∏ j : Fin m, (c.2 j) ^ (g j) := by
          simp [lam_c]
        change Units.coeHom ℂ (lam_c (ofAdd ((0 : idx →₀ ℤ), g))) = _
        rw [hlam_u, map_prod]
        exact Finset.prod_congr rfl fun j _ => map_zpow (Units.coeHom ℂ) (c.2 j) (g j)
      · exact Subsingleton.elim _ _
  have : IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := inferInstance
  have : IsIntegral Y₂.X.left := Y₂.integral
  have : IsOpenImmersion Y₂.embedding.left := Y₂.embedding_isOpenImmersion
  have hdense : Dense (Set.range Y₂.embedding.left) := Y₂.embedding_dense
  refine ext_of_dense_iUnion_range_of_isSeparated
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) ?_ (fun _ : Unit => Y₂.embedding.left)
    (by simpa [Set.iUnion_const] using hdense) (fun _ => ?_)
  · have hsc : Spec.map (CommRingCat.ofHom scale.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
      exact scale.commutes
    rw [Category.assoc, hψ_over, Over.w, Category.assoc, hsc, hψ_over]
  · have hact : Y₂.embedding ≫
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫
          Y₂.action.smul) =
        (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
          MonObj.mul) ≫ Y₂.embedding :=
      @modObj_embedding_left_translate _ _ _ T_Y Y₂.X _ Y₂.action Y₂.embedding
        Y₂.action_extends_multiplication t
    have htr_T : (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
        MonObj.mul).left =
        eG₁.hom ≫ (CartesianMonoidalCategory.lift
          (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫ MonObj.mul).left ≫
          eG₁.inv := by
      let eG_mon := (Grp.forget₂Mon (Over 𝐒)).mapIso eG_grp
      have hleftMul_eq : ∀ (M : Mon (Over 𝐒)) (p : 𝟙_ (Over 𝐒) ⟶ M.X),
          Stacks.CategoryTheory.Mon.leftMul M p =
          CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit M.X ≫ p) (𝟙 M.X) ≫
            MonObj.mul := fun M p => by
        rw [Stacks.CategoryTheory.Mon.leftMul, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.leftUnitor_inv_fst_assoc, CartesianMonoidalCategory.lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.leftUnitor_inv_snd, CartesianMonoidalCategory.lift_snd]
      have hcomp := Stacks.CategoryTheory.Mon.leftMul_comp_hom eG_mon.inv (unitIso.hom ≫ t_G)
      rw [hleftMul_eq, hleftMul_eq] at hcomp
      have hcomp_t :
          (CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫
            MonObj.mul) ≫ eG_mon.inv.hom =
          eG_mon.inv.hom ≫
            (CartesianMonoidalCategory.lift
              (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
              MonObj.mul) :=
        hcomp.trans (congrArg (eG_mon.inv.hom ≫ ·)
          (congrArg (fun p : 𝟙_ (Over 𝐒) ⟶ T_Y =>
            CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ p) (𝟙 T_Y) ≫
              MonObj.mul) (Category.assoc unitIso.hom t_G ((Grp.forget (Over 𝐒)).map eG_grp.inv))))
      have hhom_inv : eG_mon.hom.hom ≫ eG_mon.inv.hom = 𝟙 _ :=
        congrArg Mon.Hom.hom eG_mon.hom_inv_id
      have h1 :
          eG_mon.hom.hom ≫
            (CartesianMonoidalCategory.lift
              (SemiCartesianMonoidalCategory.toUnit T_G ≫ unitIso.hom ≫ t_G) (𝟙 T_G) ≫
              MonObj.mul) ≫ eG_mon.inv.hom =
          CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
            MonObj.mul :=
        (((congrArg (eG_mon.hom.hom ≫ ·) hcomp_t).trans
          (Category.assoc eG_mon.hom.hom eG_mon.inv.hom _).symm).trans
          (congrArg (· ≫ (CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫ MonObj.mul)) hhom_inv)).trans
          (Category.id_comp _)
      exact (congrArg Over.Hom.left h1).symm
    calc Y₂.embedding.left ≫
          (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫
            Y₂.action.smul).left ≫ ψ.hom
        = (Y₂.embedding.left ≫ (CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫ Y₂.action.smul).left) ≫ ψ.hom :=
          (Category.assoc _ _ _).symm
      _ = ((CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
            MonObj.mul).left ≫ Y₂.embedding.left) ≫ ψ.hom := by
          rw [← Over.comp_left, hact, Over.comp_left]
      _ = (CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit T_Y ≫ t) (𝟙 T_Y) ≫
            MonObj.mul).left ≫ (Y₂.embedding.left ≫ ψ.hom) := Category.assoc _ _ _
      _ = eG₁.hom ≫ eG₂.hom ≫ Spec.map (CommRingCat.ofHom scaleG_alg.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (φAlg.comp ι_M).toRingHom) := by
          rw [htr_T, hmul_T_G, hemb_ψ]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eG₁.hom ≫ eG₂.hom ≫ Spec.map (CommRingCat.ofHom (φAlg.comp ι_M).toRingHom) ≫
            Spec.map (CommRingCat.ofHom scale.toRingHom) := by
          rw [← Spec.map_comp, ← Spec.map_comp]
          congr 2
          apply congrArg Spec.map
          apply CommRingCat.hom_ext
          exact congrArg AlgHom.toRingHom hring_comm
      _ = Y₂.embedding.left ≫ ψ.hom ≫ Spec.map (CommRingCat.ofHom scale.toRingHom) := by
          rw [← Category.assoc eG₂.hom, ← Category.assoc eG₁.hom, ← hemb_ψ, Category.assoc]

/-- For an étale morphism `η : V ⟶ Spec (MvPolynomial ι ℂ ⊗ AddMonoidAlgebra ℂ (Fin m →₀ ℤ))`
from a Noetherian scheme sending `x₀` into the coordinate hyperplane `X ρ = 0`, there is a closed
subset `F ⊆ V` avoiding `x₀` such that `η⁻¹(X ρ = 0) ∩ W` is irreducible for every open
neighborhood `W` of `x₀` disjoint from `F`. -/
theorem shrink_toric_chart_irred_divisor
    {ι : Type} [Fintype ι] (m : ℕ) {V : Scheme} [NoetherianSpace V]
    (η : V ⟶ Spec (CommRingCat.of (MvPolynomial ι ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))))
    [Etale η] (x₀ : V) (ρ : ι)
    (hx₀ : MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈ (η x₀).asIdeal) :
    ∃ F : Set V, IsClosed F ∧ x₀ ∉ F ∧
      ∀ W : Set V, IsOpen W → x₀ ∈ W → W ⊆ Fᶜ →
        IsIrreducible
          ({x : V | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈ (η x).asIdeal} ∩ W) := by
  classical
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let R_ray := MvPolynomial ι ℂ ⊗[ℂ] T_alg
  let idx_ρ := {ρ' : ι // ρ' ≠ ρ}
  let R_ρ := MvPolynomial idx_ρ ℂ ⊗[ℂ] T_alg
  let q₀ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial idx_ρ ℂ :=
    MvPolynomial.aeval (fun ρ' => if h : ρ' = ρ then 0 else MvPolynomial.X ⟨ρ', h⟩)
  let i₀ : MvPolynomial idx_ρ ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    MvPolynomial.aeval (fun ρ' => MvPolynomial.X ρ'.1)
  let q_ρ : R_ray →ₐ[ℂ] R_ρ := Algebra.TensorProduct.map q₀ (AlgHom.id ℂ T_alg)
  let i_ρ : R_ρ →ₐ[ℂ] R_ray := Algebra.TensorProduct.map i₀ (AlgHom.id ℂ T_alg)
  have hq₀i₀ : q₀.comp i₀ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro ρ'
    simp [q₀, i₀, ρ'.2]
  have hq_surj : Function.Surjective q_ρ.toRingHom := fun z => by
    refine ⟨i_ρ z, ?_⟩
    change (q_ρ.comp i_ρ) z = z
    have hcomp : q_ρ.comp i_ρ = AlgHom.id ℂ R_ρ := by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext; intro ρ'
        change q_ρ (i_ρ (MvPolynomial.X ρ' ⊗ₜ[ℂ] 1)) = MvPolynomial.X ρ' ⊗ₜ[ℂ] 1
        dsimp only [q_ρ, i_ρ]
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          AlgHom.id_apply]
        have h1 : q₀ (i₀ (MvPolynomial.X ρ')) = MvPolynomial.X ρ' :=
          AlgHom.congr_fun hq₀i₀ (MvPolynomial.X ρ')
        rw [h1]
      · apply AddMonoidAlgebra.algHom_ext
        · intro g
          change q_ρ (i_ρ (1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1)) = 1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g 1
          dsimp only [q_ρ, i_ρ]
          rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one,
            AlgHom.id_apply, AlgHom.id_apply]
        · exact Subsingleton.elim _ _
    exact AlgHom.congr_fun hcomp z
  have hker_q : RingHom.ker q_ρ.toRingHom = Ideal.span {MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)} := by
    apply le_antisymm
    · intro z hz
      have hdiff : ∀ w : R_ray, w - i_ρ (q_ρ w) ∈ Ideal.span {MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)} := by
        intro w
        refine TensorProduct.inductionOn w (fun P Q => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
        · have hP : P - i₀ (q₀ P) ∈ Ideal.span {MvPolynomial.X ρ} := by
            induction P using MvPolynomial.induction_on with
            | C a => simp [q₀, i₀]
            | add P₁ P₂ h₁ h₂ =>
              have : (P₁ + P₂) - i₀ (q₀ (P₁ + P₂)) = (P₁ - i₀ (q₀ P₁)) + (P₂ - i₀ (q₀ P₂)) := by
                simp only [map_add]; ring
              rw [this]; exact Ideal.add_mem _ h₁ h₂
            | mul_X P₁ ρ' h₁ =>
              by_cases hρ' : ρ' = ρ
              · subst hρ'
                simp only [map_mul, q₀, MvPolynomial.aeval_X, ↓reduceDIte, mul_zero, map_zero,
                  sub_zero]
                exact Ideal.mul_mem_left _ P₁ (Ideal.subset_span (Set.mem_singleton _))
              · have hX : i₀ (q₀ (MvPolynomial.X ρ')) = MvPolynomial.X ρ' := by
                  simp [q₀, i₀, hρ']
                have : P₁ * MvPolynomial.X ρ' - i₀ (q₀ (P₁ * MvPolynomial.X ρ')) =
                    (P₁ - i₀ (q₀ P₁)) * MvPolynomial.X ρ' := by
                  rw [map_mul, map_mul, hX]; ring
                rw [this]; exact Ideal.mul_mem_right _ _ h₁
          obtain ⟨A, hA⟩ := Ideal.mem_span_singleton.mp hP
          change P ⊗ₜ[ℂ] Q - i₀ (q₀ P) ⊗ₜ[ℂ] Q ∈ _
          rw [← TensorProduct.sub_tmul, hA]
          have : (MvPolynomial.X ρ * A) ⊗ₜ[ℂ] Q = (MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)) * (A ⊗ₜ[ℂ] Q) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [this]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · have : (w₁ + w₂) - i_ρ (q_ρ (w₁ + w₂)) = (w₁ - i_ρ (q_ρ w₁)) + (w₂ - i_ρ (q_ρ w₂)) := by
            simp only [map_add]; ring
          rw [this]; exact Ideal.add_mem _ h₁ h₂
      have hz0 : q_ρ z = 0 := hz
      have h1 := hdiff z
      rwa [hz0, map_zero, sub_zero] at h1
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change q_ρ (MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)) = 0
      dsimp only [q_ρ, q₀]
      rw [Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X]
      simp only [↓reduceDIte, TensorProduct.zero_tmul]
  let inc_ρ : Spec (CommRingCat.of R_ρ) ⟶ Spec (CommRingCat.of R_ray) :=
    Spec.map (CommRingCat.ofHom q_ρ.toRingHom)
  have : IsClosedImmersion inc_ρ := IsClosedImmersion.spec_of_surjective _ hq_surj
  have hinc_range : Set.range inc_ρ =
      {y : Spec (CommRingCat.of R_ray) | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal} := by
    have hcl_eq : Set.range (PrimeSpectrum.comap q_ρ.toRingHom) =
        PrimeSpectrum.zeroLocus (RingHom.ker q_ρ.toRingHom : Set R_ray) :=
      (PrimeSpectrum.isClosed_range_comap_of_surjective R_ρ q_ρ.toRingHom hq_surj).closure_eq.symm.trans
        (PrimeSpectrum.closure_range_comap q_ρ.toRingHom)
    have hset : Set.range (PrimeSpectrum.comap q_ρ.toRingHom) =
        {y : PrimeSpectrum R_ray | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal} := by
      rw [hcl_eq]
      ext y
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, hker_q,
        Ideal.span_singleton_le_iff_mem]
      rfl
    exact hset
  let Z_ρ := pullback η inc_ρ
  let π₁ : Z_ρ ⟶ V := pullback.fst η inc_ρ
  let π₂ : Z_ρ ⟶ Spec (CommRingCat.of R_ρ) := pullback.snd η inc_ρ
  have : IsClosedImmersion π₁ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback η inc_ρ).flip inferInstance
  have : Etale π₂ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback η inc_ρ) inferInstance
  have hRρ_smooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R_ρ))) :=
    (spec_mvPolynomial_tensor_torus_data idx_ρ m).choose_spec.2.2.1
  have : Smooth (π₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R_ρ))) := inferInstance
  have hπ₁_range : Set.range π₁ =
      {x : V | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η x).asIdeal} := by
    rw [Scheme.Pullback.range_fst, hinc_range]; rfl
  have hx₀_in_π₁ : x₀ ∈ Set.range π₁ := hπ₁_range ▸ hx₀
  obtain ⟨z_p, hz_p⟩ := hx₀_in_π₁
  have : IsRegularLocalRing (Z_ρ.presheaf.stalk z_p) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth
      (π₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R_ρ))) z_p
  have : IsDomain (Z_ρ.presheaf.stalk z_p) := inferInstance
  have : NoetherianSpace Z_ρ :=
    π₁.isClosedEmbedding.isInducing.noetherianSpace
  have huniq_comp : ∀ C₁ C₂ : Set Z_ρ,
      C₁ ∈ irreducibleComponents Z_ρ → C₂ ∈ irreducibleComponents Z_ρ →
      z_p ∈ C₁ → z_p ∈ C₂ → C₁ = C₂ := by
    intro C₁ C₂ hC₁ hC₂ hz₁ hz₂
    obtain ⟨_, ⟨U', hU', rfl⟩, hzU, -⟩ :=
      Z_ρ.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z_p) isOpen_univ
    let U : Z_ρ.Opens := U'
    have hU : IsAffineOpen U := hU'
    let A := Γ(Z_ρ, U)
    let eU : U.toScheme ≅ Spec (CommRingCat.of A) := hU.isoSpec
    let ptA : PrimeSpectrum A := eU.hom ⟨z_p, hzU⟩
    have hst_U : IsIso (U.ι.stalkMap ⟨z_p, hzU⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 ⟨z_p, hzU⟩
    have hst_eU : IsIso (eU.hom.stalkMap ⟨z_p, hzU⟩) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := eU.hom)).mp inferInstance).2 ⟨z_p, hzU⟩
    have hst_iso : Z_ρ.presheaf.stalk z_p ≅ CommRingCat.of (Localization.AtPrime ptA.asIdeal) :=
      (@asIso _ _ _ _ (U.ι.stalkMap ⟨z_p, hzU⟩) hst_U) ≪≫
        (@asIso _ _ _ _ (eU.hom.stalkMap ⟨z_p, hzU⟩) hst_eU).symm ≪≫
        Spec.stalkIso (CommRingCat.of A) ptA
    have : IsDomain (Localization.AtPrime ptA.asIdeal) :=
      (hst_iso.commRingCatIsoToRingEquiv.symm.toMulEquiv).isDomain _
    let P₀ : Ideal A := Ideal.comap (algebraMap A (Localization.AtPrime ptA.asIdeal)) ⊥
    have hP₀_prime : P₀.IsPrime := Ideal.comap_isPrime _ ⊥
    let r₀ : PrimeSpectrum A := ⟨P₀, hP₀_prime⟩
    let x_gen : Z_ρ := U.ι (eU.inv r₀)
    have hle_cl : ∀ C ∈ irreducibleComponents Z_ρ, z_p ∈ C → C = closure {x_gen} := by
      intro C hC hzC
      have hC_cl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
      let ηC := hC.1.genericPoint
      have hgen : IsGenericPoint ηC C := hC.1.isGenericPoint_genericPoint hC_cl
      have hηU : ηC ∈ U := (hgen.specializes hzC).mem_open U.isOpen hzU
      let qC : PrimeSpectrum A := eU.hom ⟨ηC, hηU⟩
      have hspec_U : (⟨ηC, hηU⟩ : U.toScheme) ⤳ ⟨z_p, hzU⟩ :=
        U.ι.isOpenEmbedding.isInducing.specializes_iff.mp (hgen.specializes hzC)
      have hqC_le : qC.asIdeal ≤ ptA.asIdeal :=
        (PrimeSpectrum.le_iff_specializes qC ptA).mpr (hspec_U.map eU.hom.continuous)
      have hP₀_le : r₀.asIdeal ≤ qC.asIdeal := by
        intro a ha
        have ha0 : algebraMap A (Localization.AtPrime ptA.asIdeal) a = 0 := ha
        obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff ptA.asIdeal.primeCompl _ _).mp ha0
        have hs_not_q : s ∉ qC.asIdeal := fun h => (Ideal.mem_primeCompl_iff.mp hs) (hqC_le h)
        rcases qC.isPrime.mem_or_mem (by rw [hsa]; exact Ideal.zero_mem _) with h | h
        · exact absurd h hs_not_q
        · exact h
      have hr₀_spec : r₀ ⤳ qC := (PrimeSpectrum.le_iff_specializes r₀ qC).mp hP₀_le
      have hx₀_spec : x_gen ⤳ ηC := by
        have h1 := hr₀_spec.map (eU.inv ≫ U.ι).continuous
        have h2 : (eU.inv ≫ U.ι) qC = ηC := by
          change U.ι (eU.inv (eU.hom ⟨ηC, hηU⟩)) = ηC
          rw [show eU.inv (eU.hom ⟨ηC, hηU⟩) = ⟨ηC, hηU⟩ from
            congrFun (congrArg (fun k => k.base) eU.hom_inv_id) ⟨ηC, hηU⟩]
          rfl
        rwa [h2] at h1
      have hC_sub : C ⊆ closure {x_gen} := by
        rw [← hgen]
        exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx₀_spec))
          isClosed_closure
      exact le_antisymm hC_sub (hC.2 isIrreducible_singleton.closure hC_sub)
    exact (hle_cl C₁ hC₁ hz₁).trans (hle_cl C₂ hC₂ hz₂).symm
  obtain ⟨C₀, hC₀, hzC₀⟩ : ∃ C₀ ∈ irreducibleComponents Z_ρ, z_p ∈ C₀ := by
    have : z_p ∈ ⋃₀ irreducibleComponents Z_ρ := by rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
    exact Set.mem_sUnion.mp this
  let otherComps : Set (Set Z_ρ) := {C ∈ irreducibleComponents Z_ρ | C ≠ C₀}
  have hother_fin : otherComps.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  let F : Set V := ⋃ C ∈ otherComps, π₁ '' C
  have hF_closed : IsClosed F :=
    hother_fin.isClosed_biUnion fun C hC =>
      π₁.isClosedEmbedding.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hx₀_not_F : x₀ ∉ F := by
    simp only [F, Set.mem_iUnion, Set.mem_image]
    rintro ⟨C, ⟨hC_comp, hC_ne⟩, z, hzC, hz_eq⟩
    have hzz : z = z_p := π₁.isClosedEmbedding.injective (hz_eq.trans hz_p.symm)
    subst hzz
    exact hC_ne (huniq_comp C C₀ hC_comp hC₀ hzC hzC₀)
  refine ⟨F, hF_closed, hx₀_not_F, fun W hW_open hx₀W hWF => ?_⟩
  have hset_eq : ({x : V | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η x).asIdeal} ∩ W) =
      π₁ '' (C₀ ∩ π₁ ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨hxH, hxW⟩
      have hx_r : x ∈ Set.range π₁ := hπ₁_range.symm ▸ hxH
      obtain ⟨z, rfl⟩ := hx_r
      have hz_mem : z ∈ ⋃₀ irreducibleComponents Z_ρ := by
        rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
      obtain ⟨C, hC, hzC⟩ := Set.mem_sUnion.mp hz_mem
      have hCC₀ : C = C₀ := by
        by_contra hne
        exact hWF hxW (Set.mem_biUnion ⟨hC, hne⟩ ⟨z, hzC, rfl⟩)
      subst hCC₀
      exact ⟨z, ⟨hzC, hxW⟩, rfl⟩
    · rintro ⟨z, ⟨_, hzW⟩, rfl⟩
      exact ⟨hπ₁_range ▸ ⟨z, rfl⟩, hzW⟩
  rw [hset_eq]
  refine (?_ : IsIrreducible (C₀ ∩ π₁ ⁻¹' W)).image π₁ π₁.continuous.continuousOn
  refine ⟨⟨z_p, hzC₀, by show π₁ z_p ∈ W; rwa [hz_p]⟩, fun U₁ U₂ hU₁ hU₂ h₁ h₂ => ?_⟩
  obtain ⟨a, ⟨haC, haW⟩, haU₁⟩ := h₁
  obtain ⟨b, ⟨hbC, hbW⟩, hbU₂⟩ := h₂
  obtain ⟨z, hzC, ⟨hzU₁, hzW⟩, ⟨hzU₂, _⟩⟩ := hC₀.1.isPreirreducible
    (U₁ ∩ π₁ ⁻¹' W) (U₂ ∩ π₁ ⁻¹' W)
    (hU₁.inter (hW_open.preimage π₁.continuous)) (hU₂.inter (hW_open.preimage π₁.continuous))
    ⟨a, haC, haU₁, haW⟩ ⟨b, hbC, hbU₂, hbW⟩
  exact ⟨z, ⟨hzC, hzW⟩, hzU₁, hzU₂⟩

/-- Given a `ToricVarietyOver 𝐒` model `Y₂` isomorphic over `𝐒` to
`Spec (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))` matching the dense torus with
the complement of the coordinate hyperplanes, and an étale morphism `η_new : V_new ⟶ Y₂.X.left`
hitting a closed point `yq` in all coordinate hyperplanes, finitely many torus left-translates of
the image of `η_new` cover `Y₂.X.left`. -/
theorem exists_finite_torus_translate_cover_of_open_nhd
    (Y₂ : ToricVarietyOver 𝐒) (idx : Type) [Fintype idx] [DecidableEq idx] (m : ℕ)
    (ψ_idx : Y₂.X.left ≅ Spec (CommRingCat.of (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ))))
    (hψ_idx_over : ψ_idx.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial idx ℂ ⊗[ℂ] AddMonoidAlgebra ℂ (Fin m →₀ ℤ)))) = Y₂.X.hom)
    (hψ_idx_torus : ∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
      ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∉ (ψ_idx.hom y).asIdeal)
    {V_new : Scheme} (η_new : V_new ⟶ Y₂.X.left) [Etale η_new]
    (x₀ : V_new)
    (hyq_cl : IsClosed ({ψ_idx.hom (η_new x₀)} : Set _))
    (hyq_zero : ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ (Fin m →₀ ℤ)) ∈
      (ψ_idx.hom (η_new x₀)).asIdeal) :
    ∃ (N_cov : ℕ)
      (t_cov : Fin N_cov → (𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X)),
      ∀ y : Y₂.X.left, ∃ (k : Fin N_cov) (x : V_new),
        (CartesianMonoidalCategory.lift
          (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_cov k) (𝟙 Y₂.X) ≫
          Y₂.action.smul).left (η_new x) = y := by
  classical
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let R_idx := MvPolynomial idx ℂ ⊗[ℂ] T_alg
  let yq_idx : Spec (CommRingCat.of R_idx) := ψ_idx.hom (η_new x₀)
  let U_im : Set (Spec (CommRingCat.of R_idx)) := Set.range (η_new ≫ ψ_idx.hom)
  have hU_open : IsOpen U_im := by
    have : Etale (η_new ≫ ψ_idx.hom) := inferInstance
    have hopen : IsOpenMap (η_new ≫ ψ_idx.hom).base :=
      Stacks.AlgebraicGeometry.isOpenMap_of_etale (η_new ≫ ψ_idx.hom) inferInstance
    simpa [U_im] using hopen Set.univ isOpen_univ
  have hyq_in_U : yq_idx ∈ U_im := ⟨x₀, rfl⟩
  have hdiag := diagonal_translates_cover_affineSpace_prod_torus m U_im hU_open yq_idx hyq_cl
    hyq_in_U hyq_zero
  have hreal : ∀ c : (idx → ℂˣ) × (Fin m → ℂˣ),
      ∃ t : 𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X,
        ∀ y : Y₂.X.left,
          (Spec.map (CommRingCat.ofHom (diagonalScaleEquiv idx m c).toRingHom)) (ψ_idx.hom y) ∈ U_im →
          ∃ x : V_new,
            (CartesianMonoidalCategory.lift
              (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫
              Y₂.action.smul).left (η_new x) = y := by
    intro c
    obtain ⟨t_inv, ht_inv⟩ := exists_torus_point_realizing_diagonal_scale Y₂ idx m ψ_idx hψ_idx_over
      hψ_idx_torus c
    let t : 𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X := t_inv ≫ GrpObj.inv
    refine ⟨t, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    have h1 := congrFun (congrArg (fun k => k.base) ht_inv) y
    have h2 : (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_inv) (𝟙 Y₂.X) ≫ Y₂.action.smul).left y =
        η_new x := ψ_idx.hom.isOpenEmbedding.injective (h1.trans hx.symm)
    have hcancel :=
      @modObj_left_translate_comp_inv _ _ _
        (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X Y₂.X _ Y₂.action t_inv
    have h3 : (CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t) (𝟙 Y₂.X) ≫ Y₂.action.smul).left
        ((CartesianMonoidalCategory.lift
          (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_inv) (𝟙 Y₂.X) ≫ Y₂.action.smul).left y) = y :=
      congrFun (congrArg (fun k => k.base) (congrArg Over.Hom.left hcancel)) y
    rw [h2] at h3
    exact h3
  choose t_of_c ht_of_c using hreal
  let O_c : ((idx → ℂˣ) × (Fin m → ℂˣ)) → Set Y₂.X.left := fun c =>
    Set.range ((η_new ≫ (CartesianMonoidalCategory.lift
      (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_of_c c) (𝟙 Y₂.X) ≫ Y₂.action.smul).left))
  have hO_open : ∀ c, IsOpen (O_c c) := fun c => by
    let L_c := CartesianMonoidalCategory.lift
      (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_of_c c) (𝟙 Y₂.X) ≫ Y₂.action.smul
    let L_c_inv := CartesianMonoidalCategory.lift
      (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_of_c c ≫ GrpObj.inv) (𝟙 Y₂.X) ≫ Y₂.action.smul
    have : IsIso L_c.left := by
      have hLR : L_c ≫ L_c_inv = 𝟙 Y₂.X :=
        @modObj_left_translate_comp_inv _ _ _
          (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X Y₂.X _ Y₂.action (t_of_c c)
      have hRL : L_c_inv ≫ L_c = 𝟙 Y₂.X :=
        @modObj_left_translate_inv_comp _ _ _
          (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X Y₂.X _ Y₂.action (t_of_c c)
      exact ⟨⟨L_c_inv.left, congrArg Over.Hom.left hLR, congrArg Over.Hom.left hRL⟩⟩
    have : Etale (η_new ≫ L_c.left) := inferInstance
    have hopen : IsOpenMap (η_new ≫ L_c.left).base :=
      Stacks.AlgebraicGeometry.isOpenMap_of_etale (η_new ≫ L_c.left) inferInstance
    simpa [O_c, L_c] using hopen Set.univ isOpen_univ
  have hO_cov : (Set.univ : Set Y₂.X.left) ⊆ ⋃ c, O_c c := by
    intro y _
    obtain ⟨c, hc⟩ := hdiag (ψ_idx.hom y)
    exact Set.mem_iUnion.mpr ⟨c, ht_of_c c y hc⟩
  have hY_compact : IsCompact (Set.univ : Set Y₂.X.left) := by
    have hspec_compact : IsCompact (Set.univ : Set (Spec (CommRingCat.of R_idx))) := isCompact_univ
    have himg : ψ_idx.inv '' (Set.univ : Set (Spec (CommRingCat.of R_idx))) = Set.univ := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨ψ_idx.hom y, congrFun (congrArg (fun k => k.base) ψ_idx.hom_inv_id) y⟩
    rw [← himg]
    exact hspec_compact.image ψ_idx.inv.continuous
  obtain ⟨s_fin, hs_fin⟩ := hY_compact.elim_finite_subcover O_c hO_open hO_cov
  let eFin : Fin s_fin.card ≃ s_fin := s_fin.equivFin.symm
  refine ⟨s_fin.card, fun k => t_of_c (eFin k).1, fun y => ?_⟩
  have hy := hs_fin (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy
  obtain ⟨c, hc_s, x, hx⟩ := hy
  refine ⟨eFin.symm ⟨c, hc_s⟩, x, ?_⟩
  have heq : eFin (eFin.symm ⟨c, hc_s⟩) = ⟨c, hc_s⟩ := eFin.apply_symm_apply ⟨c, hc_s⟩
  dsimp only
  rw [heq]
  exact hx

end HodgeAtoms.ChartLocalSubdivision
