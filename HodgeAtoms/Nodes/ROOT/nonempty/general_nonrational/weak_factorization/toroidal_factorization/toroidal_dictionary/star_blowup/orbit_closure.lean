module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
public import TauCeti.Geometry.Toric.Algebraic.Regular
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import Hironaka.Scheme.Smooth.ExceptionalModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.monomial_ideal

/-!
# The closure of the orbit of a cone in the toric scheme of a regular fan

The closed set of a cone `τ` is the complement of the charts of the cones which do not contain `τ`.
On the chart of a cone containing `τ` its ideal is spanned by the monomials which are positive on
some ray of `τ`; it is the closure of the orbit of `τ` and its reduced subscheme is smooth.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric TopologicalSpace

namespace HodgeAtoms

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The closed subset of the toric scheme of a fan attached to a cone `τ`: the complement of the
charts of the cones which do not contain `τ`. -/
noncomputable def coneClosedSet (Φ : TauCeti.Toric.Fan i) (τ : Φ.cones) : Closeds Φ.algebraicRealization :=
  ⟨(⋃ (σ : Φ.cones) (_ : ¬ τ.1 ≤ σ.1), Set.range (Φ.affineToricChartι σ))ᶜ,
    isClosed_compl_iff.2 (isOpen_iUnion fun σ => isOpen_iUnion fun _ =>
      (Φ.affineToricChartι σ).isOpenEmbedding.isOpen_range)⟩

/-- A point lies in the closed set of `τ` exactly when it lies in no chart of a cone which does not
contain `τ`. -/
theorem mem_coneClosedSet (Φ : TauCeti.Toric.Fan i) (τ : Φ.cones) (x : Φ.algebraicRealization) :
    x ∈ coneClosedSet Φ τ ↔ ∀ σ : Φ.cones, x ∈ Set.range (Φ.affineToricChartι σ) → τ.1 ≤ σ.1 := by
  classical
  show (x ∉ ⋃ (σ : Φ.cones) (_ : ¬τ.1 ≤ σ.1), Set.range (Φ.affineToricChartι σ)) ↔ _
  rw [Set.mem_iUnion₂]
  constructor
  · intro hx σ hσ
    by_contra hle
    exact hx ⟨σ, hle, hσ⟩
  · intro hx h
    obtain ⟨σ, hle, hσ⟩ := h
    exact hle (hx σ hσ)

/-- The preimage of the closed set of `τ` in the chart of a cone `σ` containing `τ` is the zero
locus of the positive monomial ideal of the rays of `τ`. -/
theorem preimage_coneClosedSet (Φ : TauCeti.Toric.Fan i) (_hΦ : Φ.IsRegular)
    {τ σ : Φ.cones} (h : τ.1 ≤ σ.1) :
    ((coneClosedSet Φ τ).preimage (Φ.affineToricChartι σ).continuous :
        Set (Φ.affineToricChart σ)) =
      PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) : Set _) := by
    ext y
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hy
      rw [mem_coneClosedSet] at hy
      have hle : positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg) ≤ y.asIdeal := by
        rw [positiveMonomialIdeal_eq_span, Ideal.span_le]
        rintro g ⟨m, ⟨ρ, hρA, hmρ⟩, rfl⟩
        by_contra hgnot
        have hbasic : y ∈ PrimeSpectrum.basicOpen
            (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) := hgnot
        have hFface : (σ.1 ⊓ PointedCone.ofSubmodule
            (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ)))).IsFaceOf σ.1 :=
          PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice (m : N →+ ℤ)).1 m.property)
        have hFmem : (σ.1 ⊓ PointedCone.ofSubmodule
            (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ)))) ∈ Φ.cones :=
          Φ.mem_of_isFaceOf σ.2 hFface
        have hrange := range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone σ.2).fg m
        obtain ⟨z, hz⟩ : y ∈ Set.range (faceAffineToricSchemeMap Φ.lattice hFface) := by
          rw [hrange]
          exact hbasic
        have hpoint : Φ.affineToricChartι σ y ∈
            Set.range (Φ.affineToricChartι ⟨σ.1 ⊓ PointedCone.ofSubmodule
              (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ))), hFmem⟩) := by
          refine ⟨z, ?_⟩
          have hcomp := Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ)
            (τ := ⟨σ.1 ⊓ PointedCone.ofSubmodule
              (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ))), hFmem⟩) (σ := σ) hFface
          rw [← hz, ← Scheme.Hom.comp_apply, hcomp]
        have hleF : τ.1 ≤ σ.1 ⊓ PointedCone.ofSubmodule
            (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ))) :=
          hy _ hpoint
        have hρle : ρ.toPointedCone ≤ τ.1 := (ToricRay.mem_faceFinset _ _).1 hρA
        have hgenmem : i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ) ∈
            σ.1 ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter (m : N →+ ℤ))) :=
          hleF (hρle (primitiveGenerator_mem Φ.lattice (Φ.isToricCone σ.2) ρ))
        have hker : Φ.lattice.realCharacter (m : N →+ ℤ)
            (i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ)) = 0 :=
          (LinearMap.mem_ker).1 hgenmem.2
        rw [Φ.lattice.realCharacter_apply] at hker
        have h0 : (m : N →+ ℤ) (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ) = 0 := by
          exact_mod_cast hker
        omega
      exact fun f hf => hle hf
    · intro hy
      rw [mem_coneClosedSet]
      intro ρ hρrange
      by_contra hle
      have hinter : Φ.affineToricChartι σ y ∈ Set.range (Φ.affineToricChartι (σ ⊓ ρ)) := by
        rw [← Fan.range_affineToricChartι_inter_range_affineToricChartι]
        exact ⟨⟨y, rfl⟩, hρrange⟩
      obtain ⟨z, hz⟩ := hinter
      have hFface : (σ.1 ⊓ ρ.1).IsFaceOf σ.1 := Φ.inf_isFaceOf_left σ.2 ρ.2
      have hyface : y ∈ Set.range (faceAffineToricSchemeMap Φ.lattice hFface) := by
        refine ⟨z, (Φ.affineToricChartι σ).isOpenEmbedding.isEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply,
          Fan.faceAffineToricSchemeMap_comp_affineToricChartι (τ := σ ⊓ ρ) (σ := σ)
            (Φ.inf_isFaceOf_left σ.2 ρ.2)]
        exact hz
      set F : PointedCone ℝ V := σ.1 ⊓ ρ.1 with hFdef
      obtain ⟨m₀, hm₀mem, hm₀eq⟩ :=
        (Φ.isToricCone σ.2).rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice hFface
      have hranges : Set.range (⇑(faceAffineToricSchemeMap Φ.lattice hFface)) =
          Set.range (⇑(faceAffineToricSchemeMap Φ.lattice
            (PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice
              ((⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1) : N →+ ℤ)).1
              (⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1).property)))) := by
        clear_value F
        subst hm₀eq
        rfl
      have hrange2 := range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone σ.2).fg
        (⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1)
      have hnotmem : MonoidAlgebra.single
          (Multiplicative.ofAdd (⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1)) (1 : ℂ) ∉
          y.asIdeal := by
        have hbas : y ∈ (PrimeSpectrum.basicOpen (MonoidAlgebra.single
            (Multiplicative.ofAdd (⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1)) (1 : ℂ)) :
            Set (PrimeSpectrum (affineCoordinateRing Φ.lattice σ.1))) := by
          rw [← hrange2, ← hranges]
          exact hyface
        exact hbas
      have hτF : ¬ τ.1 ≤ F := fun hτ => hle (le_trans hτ inf_le_right)
      obtain ⟨ρ₁, hρ₁A, hρ₁not⟩ := ToricRay.exists_mem_faceFinset_not_le_of_not_le
        (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg (Φ.isToricCone τ.2).salient hτF
      have hm₀pos : 0 < ((⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1) : N →+ ℤ)
          (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) := by
        have hge : 0 ≤ ((⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1) : N →+ ℤ)
            (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) :=
          (mem_dualSemigroup_iff_of_isPrimitiveGenerator Φ.lattice (Φ.isToricCone σ.2)
            (fun ρ => isPrimitiveGenerator_primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ)
            m₀).1 hm₀mem ρ₁
        refine lt_of_le_of_ne hge (fun h0 => hρ₁not ?_)
        apply ToricRay.toPointedCone_le_of_mem ρ₁
          (fun x hx hx0 hnx => (Φ.isToricCone σ.2).salient x (ρ₁.val.isFaceOf.le hx) hx0
            (ρ₁.val.isFaceOf.le hnx))
          (primitiveGenerator_mem Φ.lattice (Φ.isToricCone σ.2) ρ₁)
        · intro hzero
          have hgen0 : primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁ = 0 := by
            have h2 : i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) = i 0 := by
              rw [hzero, map_zero]
            exact Φ.lattice.injective h2
          exact primitiveGenerator_ne_zero Φ.lattice (Φ.isToricCone σ.2) ρ₁ hgen0
        · have hgenσ : i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) ∈ σ.1 :=
            ρ₁.val.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone σ.2) ρ₁)
          have hker0 : Φ.lattice.realCharacter
              ((⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1) : N →+ ℤ)
              (i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁)) = 0 := by
            rw [Φ.lattice.realCharacter_apply]
            have h0' : ((⟨m₀, hm₀mem⟩ : dualSemigroup Φ.lattice σ.1) : N →+ ℤ)
                (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) = 0 := h0.symm
            rw [h0']
            simp
          have hmemF : i (primitiveGenerator Φ.lattice (Φ.isToricCone σ.2) ρ₁) ∈
              σ.1 ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter m₀)) :=
            ⟨hgenσ, (LinearMap.mem_ker).2 hker0⟩
          rw [hm₀eq] at hmemF
          exact hmemF
      apply hnotmem
      apply hy
      show MonoidAlgebra.single (Multiplicative.ofAdd ⟨m₀, hm₀mem⟩) (1 : ℂ) ∈
        positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)
      rw [positiveMonomialIdeal_eq_span]
      exact Ideal.subset_span ⟨⟨m₀, hm₀mem⟩, ⟨ρ₁, hρ₁A, hm₀pos⟩, rfl⟩

/-- On the chart of a cone `σ` containing `τ` of a regular fan, the vanishing ideal of the closed set
of `τ` is the ideal of the monomials positive on some ray of `τ`. -/
theorem comap_vanishingIdeal_coneClosedSet (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular)
    {τ σ : Φ.cones} (h : τ.1 ≤ σ.1) :
    (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap (Φ.affineToricChartι σ) =
      specIdealSheaf (positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) := by
  classical
  have hΦσ : IsRegularCone i σ.1 := Fan.isRegular_iff.1 hΦ _ σ.2
  have hprime : (positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
      (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)).IsPrime :=
    (positiveMonomialIdeal_isPrime_and_smooth Φ.lattice hΦσ _).1
  rw [Hironaka.Sequence.vanishingIdeal_comap_of_isOpenImmersion]
  have hcloseds : (coneClosedSet Φ τ).preimage (Φ.affineToricChartι σ).continuous =
      ⟨(PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) : Set _) :
        Set (Φ.affineToricChart σ)),
        PrimeSpectrum.isClosed_zeroLocus _⟩ :=
    TopologicalSpace.Closeds.ext (preimage_coneClosedSet Φ hΦ h)
  rw [hcloseds, AlgebraicGeometry.eq_specIdealSheaf (Scheme.IdealSheafData.vanishingIdeal _)]
  congr 1
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv]
  have hpre : (Spec.map (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv) ⁻¹'
        PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) : Set _) =
      PrimeSpectrum.zeroLocus (((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h)
            (Φ.isToricCone τ.2).fg)).map
          (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom) : Set _) := by
    ext y
    show PrimeSpectrum.comap (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom y ∈
        PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) : Set _) ↔
      (y : PrimeSpectrum (Γ(Spec (.of (affineCoordinateRing Φ.lattice σ.1)), ⊤))) ∈
        PrimeSpectrum.zeroLocus (((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h)
            (Φ.isToricCone τ.2).fg)).map
          (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom) : Set _)
    rw [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro h1
      apply (PrimeSpectrum.mem_zeroLocus y _).2
      exact Ideal.map_le_iff_le_comap.2 h1
    · intro h2
      have h2' := (PrimeSpectrum.mem_zeroLocus y _).1 h2
      exact Ideal.map_le_iff_le_comap.1 h2'
  have hImap : ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
      (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)).map
        (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom).IsPrime :=
    (Ideal.isPrime_map_iff_of_bijective _
      (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).symm.commRingCatIsoToRingEquiv.bijective).2 hprime
  have hvan : PrimeSpectrum.vanishingIdeal ((Spec.map
        (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv) ⁻¹'
        PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)) : Set _)) =
      (positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 h) (Φ.isToricCone τ.2).fg)).map
        (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom :=
    (congrArg PrimeSpectrum.vanishingIdeal hpre).trans (by
      rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, Ideal.IsPrime.radical hImap])
  exact (congrArg (Ideal.comap (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).inv.hom)
    hvan).trans (Ideal.comap_map_of_bijective _
      (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.1))).symm.commRingCatIsoToRingEquiv.bijective)

/-- The closed set of `τ` does not meet the chart of a cone which does not contain `τ`. -/
theorem comap_vanishingIdeal_coneClosedSet_of_not_le (Φ : TauCeti.Toric.Fan i) {τ σ : Φ.cones}
    (h : ¬ τ.1 ≤ σ.1) :
    (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap (Φ.affineToricChartι σ) = ⊤ := by
  rw [Hironaka.Sequence.vanishingIdeal_comap_of_isOpenImmersion]
  have hempty : (coneClosedSet Φ τ).preimage (Φ.affineToricChartι σ).continuous = ⊥ := by
    ext y
    simp only [TopologicalSpace.Closeds.coe_preimage, SetLike.mem_coe, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hy
    exact h ((mem_coneClosedSet Φ τ _).1 hy σ ⟨y, rfl⟩)
  rw [hempty]
  exact Scheme.IdealSheafData.vanishingIdeal_bot

/-- The orbit of `τ` is the part of its closed set lying in the chart of `τ`. -/
theorem orbit_eq_coneClosedSet_inter_range (Φ : TauCeti.Toric.Fan i) (τ : Φ.cones) :
    Set.range (Φ.affineToricChartι τ) \
      ⋃ (ρ : Φ.cones) (_ : ρ.1.IsFaceOf τ.1 ∧ ρ ≠ τ), Set.range (Φ.affineToricChartι ρ) =
    (coneClosedSet Φ τ : Set Φ.algebraicRealization) ∩ Set.range (Φ.affineToricChartι τ) := by
  classical
  ext x
  simp only [Set.mem_diff, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hxτ, hxnot⟩
    refine ⟨?_, hxτ⟩
    rw [mem_coneClosedSet]
    intro σ hxσ
    by_contra hle
    apply hxnot
    have hmem : x ∈ Set.range (Φ.affineToricChartι (σ ⊓ τ)) := by
      rw [← Fan.range_affineToricChartι_inter_range_affineToricChartι]
      exact ⟨hxσ, hxτ⟩
    simp only [Set.mem_iUnion]
    refine ⟨σ ⊓ τ, ⟨Φ.inf_isFaceOf_right σ.2 τ.2, ?_⟩, hmem⟩
    intro hστ
    apply hle
    have h2 : σ.1 ⊓ τ.1 = τ.1 := congrArg Subtype.val hστ
    exact inf_eq_right.1 h2
  · rintro ⟨hxZ, hxτ⟩
    refine ⟨hxτ, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    rintro ρ ⟨hρface, hρne⟩ hxρ
    exact hρne (Subtype.ext (le_antisymm hρface.le
      ((mem_coneClosedSet Φ τ x).1 hxZ ρ hxρ)))

/-- The closed set of `τ` is the closure of the orbit of `τ`: the chart of `τ` without the charts of
the proper faces of `τ`. -/
theorem closure_coneOrbit (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular) (τ : Φ.cones) :
    closure (Set.range (Φ.affineToricChartι τ) \
      ⋃ (ρ : Φ.cones) (_ : ρ.1.IsFaceOf τ.1 ∧ ρ ≠ τ), Set.range (Φ.affineToricChartι ρ)) =
        (coneClosedSet Φ τ : Set Φ.algebraicRealization) := by
  classical
  rw [orbit_eq_coneClosedSet_inter_range]
  apply le_antisymm
  · exact closure_minimal Set.inter_subset_left (coneClosedSet Φ τ).isClosed
  · intro x hx
    obtain ⟨σ, y, hy⟩ := Φ.exists_affineToricChartι_apply_eq x
    have hτσ : τ.1 ≤ σ.1 := (mem_coneClosedSet Φ τ x).1 hx σ ⟨y, hy⟩
    have hJσprime : (positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
          (Φ.isToricCone τ.2).fg)).IsPrime :=
      (positiveMonomialIdeal_isPrime_and_smooth Φ.lattice
        (Fan.isRegular_iff.1 hΦ _ σ.2) _).1
    have hJτprime : (positiveMonomialIdeal Φ.lattice (Φ.isToricCone τ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le τ.2 τ.2 le_rfl)
          (Φ.isToricCone τ.2).fg)).IsPrime :=
      (positiveMonomialIdeal_isPrime_and_smooth Φ.lattice
        (Fan.isRegular_iff.1 hΦ _ τ.2) _).1
    have hyZL : y ∈ PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
        (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
          (Φ.isToricCone τ.2).fg)) : Set _) := by
      have h1 : y ∈ ((coneClosedSet Φ τ).preimage
          (Φ.affineToricChartι σ).continuous : Set _) := by
        show Φ.affineToricChartι σ y ∈ coneClosedSet Φ τ
        rw [hy]
        exact hx
      rwa [preimage_coneClosedSet Φ hΦ hτσ] at h1
    set y₀ : Φ.affineToricChart τ :=
      ⟨positiveMonomialIdeal Φ.lattice (Φ.isToricCone τ.2)
        (ToricRay.faceFinset (Φ.isFaceOf_of_le τ.2 τ.2 le_rfl)
          (Φ.isToricCone τ.2).fg), hJτprime⟩ with hy₀def
    have hx₀Z : Φ.affineToricChartι τ y₀ ∈ coneClosedSet Φ τ := by
      have h1 : y₀ ∈ ((coneClosedSet Φ τ).preimage
          (Φ.affineToricChartι τ).continuous : Set _) := by
        rw [preimage_coneClosedSet Φ hΦ le_rfl]
        exact fun f hf => hf
      exact h1
    have hx₀range : Φ.affineToricChartι τ y₀ ∈ Set.range (Φ.affineToricChartι σ) := by
      have hτσ' : τ ⊓ σ = τ := Subtype.ext (inf_eq_left.2 hτσ)
      have h2 : Φ.affineToricChartι τ y₀ ∈ Set.range (Φ.affineToricChartι (τ ⊓ σ)) := by
        rw [hτσ']
        exact ⟨y₀, rfl⟩
      obtain ⟨z, hz⟩ := h2
      refine ⟨faceAffineToricSchemeMap Φ.lattice (Φ.inf_isFaceOf_right τ.2 σ.2) z, ?_⟩
      have hcomp := Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ)
        (τ := τ ⊓ σ) (σ := σ) (Φ.inf_isFaceOf_right τ.2 σ.2)
      rw [← Scheme.Hom.comp_apply, hcomp]
      exact hz
    obtain ⟨yσ, hyσ⟩ := hx₀range
    have hyσZL : yσ ∈ PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
        (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
          (Φ.isToricCone τ.2).fg)) : Set _) := by
      have h1 : yσ ∈ ((coneClosedSet Φ τ).preimage
          (Φ.affineToricChartι σ).continuous : Set _) := by
        show Φ.affineToricChartι σ yσ ∈ coneClosedSet Φ τ
        rw [hyσ]
        exact hx₀Z
      rwa [preimage_coneClosedSet Φ hΦ hτσ] at h1
    have hdense : PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
          (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
            (Φ.isToricCone τ.2).fg)) : Set _) ⊆
        closure (PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
            (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
              (Φ.isToricCone τ.2).fg)) : Set _) ∩
          (Φ.affineToricChartι σ) ⁻¹' Set.range (Φ.affineToricChartι τ)) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen
        (isIrreducible_zeroLocus_positiveMonomialIdeal Φ.lattice
          (Fan.isRegular_iff.1 hΦ _ σ.2) _).isPreirreducible
        ((Φ.affineToricChartι τ).isOpenEmbedding.isOpen_range.preimage
          (Φ.affineToricChartι σ).continuous)
        ⟨yσ, hyσZL, ⟨y₀, hyσ.symm⟩⟩
    have hsub : (Φ.affineToricChartι σ) '' (PrimeSpectrum.zeroLocus
          ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
            (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
              (Φ.isToricCone τ.2).fg)) : Set _) ∩
          (Φ.affineToricChartι σ) ⁻¹' Set.range (Φ.affineToricChartι τ)) ⊆
        (coneClosedSet Φ τ : Set Φ.algebraicRealization) ∩
          Set.range (Φ.affineToricChartι τ) := by
      rintro x' ⟨z, ⟨hzZL, hzpre⟩, rfl⟩
      refine ⟨?_, hzpre⟩
      have h1 : z ∈ ((coneClosedSet Φ τ).preimage
          (Φ.affineToricChartι σ).continuous : Set _) := by
        rwa [preimage_coneClosedSet Φ hΦ hτσ]
      exact h1
    have hmem : y ∈ closure (PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
          (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
            (Φ.isToricCone τ.2).fg)) : Set _) ∩
          (Φ.affineToricChartι σ) ⁻¹' Set.range (Φ.affineToricChartι τ)) :=
      hdense hyZL
    have h2 : Φ.affineToricChartι σ y ∈ closure ((Φ.affineToricChartι σ) ''
        (PrimeSpectrum.zeroLocus ((positiveMonomialIdeal Φ.lattice
            (Φ.isToricCone σ.2) (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hτσ)
              (Φ.isToricCone τ.2).fg)) : Set _) ∩
          (Φ.affineToricChartι σ) ⁻¹' Set.range (Φ.affineToricChartι τ))) :=
      image_closure_subset_closure_image (Φ.affineToricChartι σ).continuous ⟨y, hmem, rfl⟩
    rw [hy] at h2
    exact closure_mono hsub h2

/-- The closed set of `τ` in the toric scheme of a regular fan is irreducible. -/
theorem isIrreducible_coneClosedSet (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular) (τ : Φ.cones) :
    IsIrreducible (coneClosedSet Φ τ : Set Φ.algebraicRealization) := by
  classical
  rw [← closure_coneOrbit Φ hΦ τ, isIrreducible_iff_closure,
    orbit_eq_coneClosedSet_inter_range]
  have himg : (coneClosedSet Φ τ : Set Φ.algebraicRealization) ∩
        Set.range (Φ.affineToricChartι τ) =
      (Φ.affineToricChartι τ) '' PrimeSpectrum.zeroLocus
        ((positiveMonomialIdeal Φ.lattice (Φ.isToricCone τ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le τ.2 τ.2 le_rfl)
            (Φ.isToricCone τ.2).fg)) : Set _) := by
    rw [← preimage_coneClosedSet Φ hΦ le_rfl, TopologicalSpace.Closeds.coe_preimage,
      Set.image_preimage_eq_inter_range]
  rw [himg]
  exact (isIrreducible_zeroLocus_positiveMonomialIdeal Φ.lattice
    (Fan.isRegular_iff.1 hΦ _ τ.2) _).image _
    (Φ.affineToricChartι τ).continuous.continuousOn

/-- The reduced subscheme on the closed set of a cone of a regular fan is smooth over the complex
numbers. -/
theorem smooth_coneClosedSet (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular) (τ : Φ.cones) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
      Φ.algebraicRealizationStructureMap) := by
  classical
  haveI : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0})
    (Φ.affineToricOpenCover.pullback₁
      (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι)]
  intro σ
  have hpb := AlgebraicGeometry.isPullback_subschemeMap_comap (Z := Scheme.IdealSheafData.vanishingIdeal
    (coneClosedSet Φ τ)) (h := Φ.affineToricChartι σ)
  set hiso : Limits.pullback
        (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
        (Φ.affineToricChartι σ) ≅
      ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
        (Φ.affineToricChartι σ)).subscheme := hpb.isoPullback.symm with hhiso
  by_cases hle : τ.1 ≤ σ.1
  · have hcomap := comap_vanishingIdeal_coneClosedSet Φ hΦ hle
    have hΦσ : IsRegularCone i σ.1 := Fan.isRegular_iff.1 hΦ _ σ.2
    show Smooth (Limits.pullback.fst
        (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
        (Φ.affineToricChartι σ) ≫
      (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
        Φ.algebraicRealizationStructureMap)
    have hfst : Limits.pullback.fst
          (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
          (Φ.affineToricChartι σ) =
        hiso.hom ≫ Scheme.IdealSheafData.subschemeMap _ _ _
          (Scheme.IdealSheafData.le_map_comap _ _) :=
      hpb.isoPullback_inv_fst.symm
    have hcomp : Limits.pullback.fst
          (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
          (Φ.affineToricChartι σ) ≫
        (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
          Φ.algebraicRealizationStructureMap =
        hiso.hom ≫ (((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
          (Φ.affineToricChartι σ)).subschemeι ≫
            (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap)) := by
      calc Limits.pullback.fst
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
            (Φ.affineToricChartι σ) ≫
          (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
            Φ.algebraicRealizationStructureMap
          = (hiso.hom ≫ Scheme.IdealSheafData.subschemeMap _ _ _
              (Scheme.IdealSheafData.le_map_comap _ _)) ≫
            ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
              Φ.algebraicRealizationStructureMap) :=
          congrArg (· ≫ ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
            Φ.algebraicRealizationStructureMap)) hfst
        _ = hiso.hom ≫ (Scheme.IdealSheafData.subschemeMap
            ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
              (Φ.affineToricChartι σ))
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)) (Φ.affineToricChartι σ)
            (Scheme.IdealSheafData.le_map_comap _ _) ≫
            ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι ≫
              Φ.algebraicRealizationStructureMap)) :=
          Category.assoc _ _ _
        _ = hiso.hom ≫ ((Scheme.IdealSheafData.subschemeMap
            ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
              (Φ.affineToricChartι σ))
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)) (Φ.affineToricChartι σ)
            (Scheme.IdealSheafData.le_map_comap _ _) ≫
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι) ≫
            Φ.algebraicRealizationStructureMap) :=
          congrArg (hiso.hom ≫ ·) (Category.assoc
            (Scheme.IdealSheafData.subschemeMap
            ((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
              (Φ.affineToricChartι σ))
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)) (Φ.affineToricChartι σ)
            (Scheme.IdealSheafData.le_map_comap _ _))
            (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι
            Φ.algebraicRealizationStructureMap).symm
        _ = hiso.hom ≫ ((((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
              (Φ.affineToricChartι σ)).subschemeι ≫ (Φ.affineToricChartι σ)) ≫
            Φ.algebraicRealizationStructureMap) :=
          congrArg (hiso.hom ≫ ·) (congrArg (· ≫ Φ.algebraicRealizationStructureMap) hpb.w)
        _ = hiso.hom ≫ (((Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).comap
              (Φ.affineToricChartι σ)).subschemeι ≫
            (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap)) :=
          congrArg (hiso.hom ≫ ·) (Category.assoc _ _ _)
    rw [hcomp]
    haveI : MorphismProperty.RespectsIso @AlgebraicGeometry.Smooth :=
      (HasRingHomProperty.eq_affineLocally' (P := @AlgebraicGeometry.Smooth)).symm ▸
        AlgebraicGeometry.affineLocally_respectsIso RingHom.Smooth
          (HasRingHomProperty.isLocal_ringHomProperty (P := @AlgebraicGeometry.Smooth)).respectsIso
    refine (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.Smooth hiso.hom _).2 ?_
    rw [AlgebraicGeometry.prop_subschemeι_comp_iff_of_eq_specIdealSheaf (I := _)
      @AlgebraicGeometry.Smooth _ hcomap,
      Fan.affineToricChartι_comp_algebraicRealizationStructureMap (Φ := Φ) σ, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
    have hφ : (Ideal.Quotient.mk (positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
          (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hle) (Φ.isToricCone τ.2).fg))).comp
        (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.1)) =
        algebraMap ℂ (affineCoordinateRing Φ.lattice σ.1 ⧸
          positiveMonomialIdeal Φ.lattice (Φ.isToricCone σ.2)
            (ToricRay.faceFinset (Φ.isFaceOf_of_le σ.2 τ.2 hle) (Φ.isToricCone τ.2).fg)) := by
      ext c
      exact (Ideal.Quotient.mkₐ ℂ _).commutes c
    rw [hφ]
    exact RingHom.smooth_algebraMap.2
      (positiveMonomialIdeal_isPrime_and_smooth Φ.lattice hΦσ _).2
  · have hcomap := comap_vanishingIdeal_coneClosedSet_of_not_le Φ hle
    rw [hcomap] at hiso
    haveI : IsEmpty ((Φ.affineToricOpenCover.pullback₁
        (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ)).subschemeι).X σ) :=
      ⟨fun x => IsEmpty.false (hiso.hom x)⟩
    exact AlgebraicGeometry.smooth_of_isEmpty _

end HodgeAtoms
