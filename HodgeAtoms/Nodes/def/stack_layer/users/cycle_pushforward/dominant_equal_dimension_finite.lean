module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A dominant `k`-morphism between integral affine schemes locally of finite type (hence of finite
type) over a field `k` of the same topological Krull dimension induces a finite-dimensional
extension of function fields. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.dominant_equal_dimension_finite"]
theorem dominantEqualDimensionFinite {k : Type u} [Field k]
    (A B : Scheme.{u}) [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    [IsAffine A] [IsAffine B]
    (sA : A ⟶ Spec (CommRingCat.of k)) (sB : B ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType sA] [LocallyOfFiniteType sB]
    (g : A ⟶ B) [IsDominant g] (hg : g ≫ sB = sA)
    (hdim : topologicalKrullDim A = topologicalKrullDim B) :
    letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    FiniteDimensional B.functionField A.functionField := by
  let : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  let : A.Over (Spec (CommRingCat.of k)) := ⟨sA⟩
  let : B.Over (Spec (CommRingCat.of k)) := ⟨sB⟩
  have : g.IsOver (Spec (CommRingCat.of k)) := ⟨hg⟩
  have htopA : IsAffineOpen (⊤ : A.Opens) := isAffineOpen_top A
  have htopB : IsAffineOpen (⊤ : B.Opens) := isAffineOpen_top B
  have : Nonempty (⊤ : A.Opens) := ⟨⟨Classical.arbitrary A, trivial⟩⟩
  have : Nonempty (⊤ : B.Opens) := ⟨⟨Classical.arbitrary B, trivial⟩⟩
  let : Algebra k Γ(A, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (A ↘ Spec (.of k)).appLE ⊤ ⊤ le_top).hom.toAlgebra
  let : Algebra k Γ(B, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (B ↘ Spec (.of k)).appLE ⊤ ⊤ le_top).hom.toAlgebra
  have hFT_A : Algebra.FiniteType k Γ(A, ⊤) := by
    have : LocallyOfFiniteType (A ↘ Spec (.of k)) := ‹_›
    have : IsOpenImmersion htopA.fromSpec := htopA.isOpenImmersion_fromSpec
    have hc : LocallyOfFiniteType (htopA.fromSpec ≫ (A ↘ Spec (.of k))) := inferInstance
    have heq : htopA.fromSpec ≫ (A ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Γ(A, ⊤))) := by
      rw [IsAffineOpen.fromSpec_comp_eq_SpecMap (A ↘ Spec (.of k)) htopA,
        RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    rw [heq] at hc
    exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hc)
  have hFT_B : Algebra.FiniteType k Γ(B, ⊤) := by
    have : LocallyOfFiniteType (B ↘ Spec (.of k)) := ‹_›
    have : IsOpenImmersion htopB.fromSpec := htopB.isOpenImmersion_fromSpec
    have hc : LocallyOfFiniteType (htopB.fromSpec ≫ (B ↘ Spec (.of k))) := inferInstance
    have heq : htopB.fromSpec ≫ (B ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Γ(B, ⊤))) := by
      rw [IsAffineOpen.fromSpec_comp_eq_SpecMap (B ↘ Spec (.of k)) htopB,
        RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    rw [heq] at hc
    exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hc)
  have : IsScalarTower k Γ(A, ⊤) A.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k A ⊤)
  have : IsScalarTower k Γ(B, ⊤) B.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k B ⊤)
  have : IsFractionRing Γ(A, ⊤) A.functionField :=
    functionField_isFractionRing_of_isAffineOpen A ⊤ htopA
  have : IsFractionRing Γ(B, ⊤) B.functionField :=
    functionField_isFractionRing_of_isAffineOpen B ⊤ htopB
  have : IsScalarTower k B.functionField A.functionField :=
    .of_algebraMap_eq fun c => (g.functionFieldMap_algebraMap k c).symm
  have hdim_A : topologicalKrullDim A = ringKrullDim Γ(A, ⊤) := by
    have h : IsHomeomorph (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso A.isoSpec)) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso A.isoSpec)).isHomeomorph
    exact h.topologicalKrullDim_eq.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(A, ⊤))
  have hdim_B : topologicalKrullDim B = ringKrullDim Γ(B, ⊤) := by
    have h : IsHomeomorph (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso B.isoSpec)) :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso B.isoSpec)).isHomeomorph
    exact h.topologicalKrullDim_eq.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(B, ⊤))
  have hfg_of_ft : ∀ {S K F : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
      [Field K] [Algebra S K] [Algebra k K] [IsScalarTower k S K] [IsFractionRing S K]
      [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K],
      ∃ T : Finset K, IntermediateField.adjoin F (T : Set K) = ⊤ := by
    intro S K F _ _ hFT _ _ _ _ _ _ _ _ _
    classical
    obtain ⟨T₀, hT₀⟩ := hFT.out
    refine ⟨T₀.image (algebraMap S K), eq_top_iff.mpr fun x _ => ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have hmem : ∀ s : S, algebraMap S K s ∈
        IntermediateField.adjoin F ((T₀.image (algebraMap S K) : Finset K) : Set K) := by
      intro s
      have hs : s ∈ Algebra.adjoin k (T₀ : Set S) := by rw [hT₀]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
      · intro y hy
        exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · intro c
        rw [← IsScalarTower.algebraMap_apply k S K, IsScalarTower.algebraMap_apply k F K]
        exact IntermediateField.algebraMap_mem _ _
      · intro y z _ _ hy hz
        rw [map_add]
        exact add_mem hy hz
      · intro y z _ _ hy hz
        rw [map_mul]
        exact mul_mem hy hz
    exact div_mem (hmem a) (hmem b)
  have hfin_A : Algebra.trdeg k A.functionField < Cardinal.aleph0 := by
    obtain ⟨T, hT⟩ := hfg_of_ft (S := Γ(A, ⊤)) (K := A.functionField) (F := k)
    have : FinTrdeg k A.functionField := ⟨⟨⊤, ⟨T, hT⟩, ⟨fun x =>
      IsIntegral.isAlgebraic
        ⟨Polynomial.X - Polynomial.C ⟨x, trivial⟩, Polynomial.monic_X_sub_C _, by simp⟩⟩⟩⟩
    exact trdeg_lt_aleph0 k A.functionField
  have hfin_B : Algebra.trdeg k B.functionField < Cardinal.aleph0 := by
    obtain ⟨T, hT⟩ := hfg_of_ft (S := Γ(B, ⊤)) (K := B.functionField) (F := k)
    have : FinTrdeg k B.functionField := ⟨⟨⊤, ⟨T, hT⟩, ⟨fun x =>
      IsIntegral.isAlgebraic
        ⟨Polynomial.X - Polynomial.C ⟨x, trivial⟩, Polynomial.monic_X_sub_C _, by simp⟩⟩⟩⟩
    exact trdeg_lt_aleph0 k B.functionField
  have htrdeg_eq : Algebra.trdeg k A.functionField = Algebra.trdeg k B.functionField := by
    have h1 : ringKrullDim Γ(A, ⊤) = (Algebra.trdeg k A.functionField).toNat :=
      TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k Γ(A, ⊤) A.functionField
    have h2 : ringKrullDim Γ(B, ⊤) = (Algebra.trdeg k B.functionField).toNat :=
      TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k Γ(B, ⊤) B.functionField
    have hnat : (Algebra.trdeg k A.functionField).toNat =
        (Algebra.trdeg k B.functionField).toNat := by
      have h3 : (((Algebra.trdeg k A.functionField).toNat : ℕ) : WithBot ℕ∞) =
          (((Algebra.trdeg k B.functionField).toNat : ℕ) : WithBot ℕ∞) := by
        rw [← h1, ← h2, ← hdim_A, ← hdim_B, hdim]
      exact_mod_cast h3
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin_A, ← Cardinal.cast_toNat_of_lt_aleph0 hfin_B, hnat]
  have halg : Algebra.IsAlgebraic B.functionField A.functionField := by
    have hadd : Algebra.trdeg k B.functionField + Algebra.trdeg B.functionField A.functionField =
        Algebra.trdeg k A.functionField :=
      trdeg_add_eq k B.functionField
    rw [htrdeg_eq] at hadd
    have hzero : Algebra.trdeg B.functionField A.functionField = 0 := by
      have hadd' : Algebra.trdeg B.functionField A.functionField + Algebra.trdeg k B.functionField =
          0 + Algebra.trdeg k B.functionField := by
        rw [add_comm, hadd, zero_add]
      exact (Cardinal.add_right_inj_of_lt_aleph0 hfin_B).mp hadd'
    exact trdeg_eq_zero_iff.mp hzero
  obtain ⟨T, hT⟩ := hfg_of_ft (S := Γ(A, ⊤)) (K := A.functionField) (F := B.functionField)
  have : Algebra.IsIntegral B.functionField A.functionField := Algebra.IsAlgebraic.isIntegral
  have : FiniteDimensional B.functionField
      (IntermediateField.adjoin B.functionField (T : Set A.functionField)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

end HodgeAtoms.Stack
