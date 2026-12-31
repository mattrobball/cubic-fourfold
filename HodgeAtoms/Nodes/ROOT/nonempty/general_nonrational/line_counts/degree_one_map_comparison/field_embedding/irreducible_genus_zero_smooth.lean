module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edges_are_bridges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial IntermediateField

namespace HodgeAtoms

/-- An irreducible genus-zero prestable curve over a characteristic-zero field with a smooth
rational point is smooth. -/
@[blueprint "irreducible_genus_zero_prestable_smooth"]
theorem irreducibleGenusZeroPrestableSmooth
    (K : Type) [Field K] [Algebra ℂ K]
    (C : Scheme.{0}) (π : C ⟶ Spec (CommRingCat.of K))
    [PrestableFamily π]
    [IrreducibleSpace C]
    (hGenus : Stack.GenusZero π)
    (s₀ : Spec (CommRingCat.of K) ⟶ C)
    (hs₀ : s₀ ≫ π = 𝟙 (Spec (CommRingCat.of K)))
    (hs₀Smooth : Set.range s₀ ⊆ π.smoothLocus) :
    Smooth π := by
  let _ : C.Over (Spec (CommRingCat.of K)) := ⟨π⟩
  let Kbar := AlgebraicClosure K
  let _ : Algebra ℂ Kbar := RingHom.toAlgebra ((algebraMap K Kbar).comp (algebraMap ℂ K))
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let φ : CommRingCat.of K ⟶ CommRingCat.of Kbar := CommRingCat.ofHom (algebraMap K Kbar)
  let q : Spec (CommRingCat.of Kbar) ⟶ Spec (CommRingCat.of K) := Spec.map φ
  let Cbar : Scheme.{0} := pullback π q
  let p : Cbar ⟶ C := pullback.fst π q
  let πbar : Cbar ⟶ Spec (CommRingCat.of Kbar) := pullback.snd π q
  let _ : Cbar.Over (Spec (CommRingCat.of Kbar)) := ⟨πbar⟩
  have hSurjQ : Surjective q :=
    ⟨fun x => ⟨IsLocalRing.closedPoint Kbar, Subsingleton.elim _ x⟩⟩
  have hFlatQ : Flat q :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  -- Step 1: Smoothness descends along the faithfully flat morphism Spec Kbar → Spec K.
  suffices hSmoothBar : Smooth πbar by
    have _ : Surjective q := hSurjQ
    have _ : Flat q := hFlatQ
    have _ : QuasiCompact q := inferInstance
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (IsPullback.of_hasPullback π q).flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hSmoothBar
  -- Step 2: C is integral and K is integrally closed in C.functionField via the smooth section s₀.
  have _ : GeometricallyReduced π :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  have _ : IsReduced C := by
    have hId : IsPullback (𝟙 C) π π (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
      have : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
        change Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
        exact Spec.map_id _
      rw [this]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exact GeometricallyReduced.geometrically_isReduced
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 C) π hId
  have _ : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have _ : PrestableFamily (C ↘ Spec (CommRingCat.of K)) := ‹PrestableFamily π›
  have _ : IsProper (C ↘ Spec (CommRingCat.of K)) := PrestableFamily.toIsProper
  have _ : LocallyOfFinitePresentation π :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic.locallyOfFinitePresentation
  have _ : SyntomicOfRelativeDimension 1 π :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic
  have _ : PureRelativeDimension 1 π := inferInstance
  let ptK : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hIC : IsIntegrallyClosedIn K C.functionField := by
    let U : C.Opens := π.smoothLocus
    let _ : U.toScheme.Over (Spec (CommRingCat.of K)) := ⟨U.ι ≫ π⟩
    let x₀ : C := s₀ ptK
    have hx₀ : x₀ ∈ U := hs₀Smooth ⟨ptK, rfl⟩
    have _ : Nonempty U.toScheme := ⟨⟨x₀, hx₀⟩⟩
    have _ : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have _ : Smooth (U.toScheme ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (Smooth (U.ι ≫ π))
    have _ : PureRelativeDimension 1 (U.toScheme ↘ Spec (CommRingCat.of K)) :=
      PureRelativeDimension.isOpenImmersion_comp U.ι π
    have _ : SmoothOfRelativeDimension 1 (U.toScheme ↘ Spec (CommRingCat.of K)) :=
      (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).2
        ⟨inferInstance, inferInstance⟩
    have hCdim : topologicalKrullDim C = 1 := by
      have hPure := PureRelativeDimension.isPureDimensional_preimage (d := 1) (f := π) ptK
      have hEq : (π ⁻¹' ({ptK} : Set (Spec (CommRingCat.of K)))) = Set.univ := by
        ext z
        simp [Subsingleton.elim (π z) ptK]
      have hUniv : TauCeti.IsPureDimensional 1 C := by
        rw [hEq] at hPure
        exact (Homeomorph.Set.univ C).isPureDimensional_iff.1 hPure
      have h1 := (TauCeti.isPureDimensional_iff.mp hUniv) Set.univ
        (by rw [irreducibleComponents_eq_singleton]; simp)
      exact (Homeomorph.Set.univ C).isHomeomorph.topologicalKrullDim_eq.symm.trans h1
    have _ : C.IsCurveOver K := Scheme.IsCurveOver.mk hCdim
    have hcoC : Order.coheight x₀ = 1 := Scheme.IsCurveOver.coheight_section_eq_one K hs₀
    let x₀U : U.toScheme := ⟨x₀, hx₀⟩
    have hcoU : Order.coheight x₀U = 1 :=
      (coheight_eq_of_isOpenImmersion U.ι (x := x₀U)).symm.trans hcoC
    have _ : IsDiscreteValuationRing (U.toScheme.presheaf.stalk x₀U) :=
      isDiscreteValuationRing_stalk_of_smooth (X := U.toScheme) K ⟨x₀U, hcoU⟩
    have hIsoStalk : IsIso (U.ι.stalkMap x₀U) :=
      (IsOpenImmersion.iff_isIso_stalkMap.1 (inferInstance : IsOpenImmersion U.ι)).2 x₀U
    have hStalkIso : C.presheaf.stalk x₀ ≅ U.toScheme.presheaf.stalk x₀U :=
      @asIso _ _ _ _ (U.ι.stalkMap x₀U) hIsoStalk
    have _ : IsDiscreteValuationRing (C.presheaf.stalk x₀) :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        hStalkIso.commRingCatIsoToRingEquiv.symm
    exact C.isIntegrallyClosedIn_functionField_of_section hs₀ (x := x₀) rfl
  -- Step 3: C.functionField ⊗[K] Kbar is a domain (CharZero K + IsIntegrallyClosedIn K F).
  have hDomainFF : IsDomain (C.functionField ⊗[K] Kbar) := by
    let F := C.functionField
    have _ : Nontrivial (F ⊗[K] Kbar) :=
      (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K Kbar).injective).nontrivial
    refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
    obtain ⟨M, hM, hmem⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite {x, y} (Set.toFinite _)
    obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.mp hM
    let L : IntermediateField K Kbar := IntermediateField.adjoin K (s : Set Kbar)
    have hFinL : FiniteDimensional K L :=
      IntermediateField.finiteDimensional_adjoin fun a _ =>
        (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
    have hle : Submodule.span K (s : Set Kbar) ≤ L.toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (IntermediateField.subset_adjoin K (s : Set Kbar))
    let ι : F ⊗[K] L →ₐ[K] F ⊗[K] Kbar := Algebra.TensorProduct.map (AlgHom.id K F) L.val
    have hι : Function.Injective ι :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := F) L.val.toLinearMap
        Subtype.val_injective
    have hcomp : ∀ w : F ⊗[K] Submodule.span K (s : Set Kbar),
        ι ((Submodule.inclusion hle).lTensor F w) =
          (Submodule.span K (s : Set Kbar)).subtype.lTensor F w := by
      intro w
      induction w with
      | tmul f m => simp [ι]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hrange : ∀ z ∈ ({x, y} : Set (F ⊗[K] Kbar)), ∃ z₀, ι z₀ = z := by
      intro z hz
      obtain ⟨w, rfl⟩ := hmem hz
      exact ⟨_, hcomp w⟩
    obtain ⟨x₀, rfl⟩ := hrange x (by simp)
    obtain ⟨y₀, rfl⟩ := hrange y (by simp)
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
    let p : K[X] := minpoly K α
    have hpIrr : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) α)
    have hpMonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) α)
    have hpF : Irreducible (p.map (algebraMap K F)) := by
      have hpFne : p.map (algebraMap K F) ≠ 0 :=
        (hpMonic.map (algebraMap K F)).ne_zero
      refine ⟨?_, ?_⟩
      · intro hU
        have hdeg0 : (p.map (algebraMap K F)).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit hU
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective] at hdeg0
        exact hpIrr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2
          (by rw [Polynomial.degree_eq_natDegree hpMonic.ne_zero, hdeg0]; rfl))
      · intro a b hab
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hpFne)
        let u : F := a.leadingCoeff⁻¹
        have hu0 : u ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 ha0)
        let q : F[X] := Polynomial.C u * a
        have hqMonic : q.Monic := by
          rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha0)
        have hqdvd : q ∣ p.map (algebraMap K F) := by
          refine ⟨Polynomial.C a.leadingCoeff * b, ?_⟩
          have h1 : Polynomial.C u * Polynomial.C a.leadingCoeff = (1 : F[X]) := by
            rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha0), map_one]
          calc p.map (algebraMap K F) = a * b := hab
            _ = 1 * (a * b) := (one_mul _).symm
            _ = (Polynomial.C u * Polynomial.C a.leadingCoeff) * (a * b) := by rw [h1]
            _ = (Polynomial.C u * a) * (Polynomial.C a.leadingCoeff * b) := by ring
        have hcoeff : ∀ n, ∃ c : K, algebraMap K F c = q.coeff n := fun n =>
          hIC.isIntegral_iff.1
            (Polynomial.isIntegral_coeff_of_dvd p q hpMonic hqMonic hqdvd n)
        choose c hc using hcoeff
        let q₀ : K[X] := ∑ n ∈ q.support, Polynomial.monomial n (c n)
        have hqmap : q₀.map (algebraMap K F) = q := by
          ext n
          rw [Polynomial.coeff_map]
          have hcoeff_q₀ : q₀.coeff n = if n ∈ q.support then c n else 0 := by
            change (Polynomial.lcoeff K n) (∑ m ∈ q.support, Polynomial.monomial m (c m)) = _
            rw [map_sum]
            simp [Polynomial.coeff_monomial, Finsupp.single_apply]
          rw [hcoeff_q₀]
          split_ifs with hn
          · exact hc n
          · rw [map_zero]
            exact (Polynomial.notMem_support_iff.1 hn).symm
        have hq₀dvd : q₀ ∣ p := by
          rw [← Polynomial.map_dvd_map' (algebraMap K F), hqmap]
          exact hqdvd
        rcases hpIrr.dvd_iff.1 hq₀dvd with h1 | h2
        · left
          have hdeg0 : q₀.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h1
          have hdegq : q.natDegree = 0 := by
            rw [← hqmap, Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective, hdeg0]
          have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqMonic hdegq
          exact isUnit_iff_exists_inv.2 ⟨Polynomial.C u, by rw [mul_comm]; exact hq1⟩
        · right
          have hq₀Monic : q₀.Monic := by
            have := congrArg Polynomial.leadingCoeff hqmap
            rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K F).injective,
              hqMonic.leadingCoeff] at this
            exact (algebraMap K F).injective (this.trans (map_one _).symm)
          have hEq : q₀ = p := Polynomial.eq_of_monic_of_associated hq₀Monic hpMonic h2.symm
          have hEqF : q = p.map (algebraMap K F) := by rw [← hqmap, hEq]
          have hb1 : Polynomial.C a.leadingCoeff * b = 1 := by
            have hmul : q * (Polynomial.C a.leadingCoeff * b) = q * 1 := by
              have h1 : Polynomial.C u * Polynomial.C a.leadingCoeff = (1 : F[X]) := by
                rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha0), map_one]
              calc q * (Polynomial.C a.leadingCoeff * b)
                  = (Polynomial.C u * a) * (Polynomial.C a.leadingCoeff * b) := rfl
                _ = (Polynomial.C u * Polynomial.C a.leadingCoeff) * (a * b) := by ring
                _ = 1 * (a * b) := by rw [h1]
                _ = a * b := one_mul _
                _ = p.map (algebraMap K F) := hab.symm
                _ = q := hEqF.symm
                _ = q * 1 := (mul_one q).symm
            exact mul_left_cancel₀ hqMonic.ne_zero hmul
          exact isUnit_iff_exists_inv.2 ⟨Polynomial.C a.leadingCoeff, by rw [mul_comm]; exact hb1⟩
    have hDomFL : IsDomain (F ⊗[K] L) := by
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) α)
      have htop : K⟮α⟯ = ⊤ := hα
      have hmin : minpoly K pb.gen = p := by
        have hval : (IntermediateField.val K⟮α⟯) pb.gen = α := rfl
        rw [← minpoly.algHom_eq (IntermediateField.val K⟮α⟯) (IntermediateField.val K⟮α⟯).injective pb.gen, hval]
      let eL : AdjoinRoot p ≃ₐ[K] L :=
        (AdjoinRoot.equiv' p pb (by rw [hmin, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
          (by rw [← hmin]; exact minpoly.aeval K pb.gen)).trans
          ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
      let pF : F[X] := p.map (algebraMap K F)
      have _ : Fact (Irreducible pF) := ⟨hpF⟩
      let _ : Field (AdjoinRoot pF) := inferInstance
      let toAR : F ⊗[K] AdjoinRoot p →ₐ[F] AdjoinRoot pF :=
        Algebra.TensorProduct.lift (Algebra.ofId F (AdjoinRoot pF))
          (AdjoinRoot.liftAlgHom p (Algebra.ofId K (AdjoinRoot pF)) (AdjoinRoot.root pF) (by
            change Polynomial.aeval (AdjoinRoot.root pF) p = 0
            rw [← Polynomial.aeval_map_algebraMap F (AdjoinRoot.root pF) p]
            exact (AdjoinRoot.aeval_eq pF).trans (AdjoinRoot.mk_self)))
          (fun _ _ => Commute.all _ _)
      let fromAR : AdjoinRoot pF →ₐ[F] F ⊗[K] AdjoinRoot p :=
        AdjoinRoot.liftAlgHom pF (Algebra.TensorProduct.includeLeft : F →ₐ[F] F ⊗[K] AdjoinRoot p)
          ((1 : F) ⊗ₜ[K] AdjoinRoot.root p) (by
            change Polynomial.aeval ((1 : F) ⊗ₜ[K] AdjoinRoot.root p) pF = 0
            rw [Polynomial.aeval_map_algebraMap]
            have h2 : Polynomial.aeval ((1 : F) ⊗ₜ[K] AdjoinRoot.root p) p =
                (Algebra.TensorProduct.includeRight (R := K) (A := F))
                  (Polynomial.aeval (AdjoinRoot.root p) p) := by
              rw [← Polynomial.aeval_algHom_apply]
              rfl
            rw [h2, AdjoinRoot.aeval_eq p, AdjoinRoot.mk_self, map_zero])
      have hComp : fromAR.comp toAR = AlgHom.id F (F ⊗[K] AdjoinRoot p) := by
        apply Algebra.TensorProduct.ext'
        intro a b
        have hcomp_id : (fromAR.comp toAR).restrictScalars K =
            (AlgHom.id F (F ⊗[K] AdjoinRoot p)).restrictScalars K := by
          apply Algebra.TensorProduct.ext
          · ext r
            simp [toAR, fromAR]
          · apply AdjoinRoot.algHom_ext
            simp [toAR, fromAR]
        exact AlgHom.congr_fun hcomp_id (a ⊗ₜ[K] b)
      have hLeft : Function.LeftInverse fromAR toAR := fun z => AlgHom.congr_fun hComp z
      have hEq1 : F ⊗[K] L ≃ₐ[K] F ⊗[K] AdjoinRoot p :=
        Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[K] F) eL.symm
      have hInj : Function.Injective (toAR.toRingHom.comp hEq1.toRingHom) :=
        hLeft.injective.comp hEq1.injective
      exact hInj.isDomain (toAR.toRingHom.comp hEq1.toRingHom)
    have _ : NoZeroDivisors (F ⊗[K] L) := hDomFL.to_noZeroDivisors
    rw [← map_mul, ← map_zero ι] at hxy
    rcases mul_eq_zero.1 (hι hxy) with h0 | h0
    · left; rw [h0, map_zero]
    · right; rw [h0, map_zero]
  -- Step 4: Cbar is irreducible via affine open cover of C.
  have hIrrBar : IrreducibleSpace Cbar := by
    have hOpenIrr : ∀ (U : C.Opens), IsAffineOpen U → Nonempty U →
        IsIrreducible (p ⁻¹' (U : Set C)) := by
      intro U hU hUne
      have hFrac : IsFractionRing Γ(C, U) C.functionField :=
        functionField_isFractionRing_of_isAffineOpen C U hU
      let _ : Algebra K Γ(C, U) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
      have hw : hU.fromSpec ≫ (C ↘ Spec (CommRingCat.of K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K Γ(C, U))) := by
        rw [IsAffineOpen.fromSpec_comp_eq_SpecMap (hU := hU) (C ↘ Spec (CommRingCat.of K)),
          RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
      have _ : IsScalarTower K Γ(C, U) C.functionField :=
        .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K C U)
      have hInj : Function.Injective (algebraMap Γ(C, U) C.functionField) :=
        IsFractionRing.injective Γ(C, U) C.functionField
      have hDomU : IsDomain (Γ(C, U) ⊗[K] Kbar) := by
        let j : Γ(C, U) ⊗[K] Kbar →ₐ[K] C.functionField ⊗[K] Kbar :=
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom K Γ(C, U) C.functionField) (AlgHom.id K Kbar)
        have hj : Function.Injective j :=
          Module.Flat.rTensor_preserves_injective_linearMap (M := Kbar) _ hInj
        exact hj.isDomain j.toRingHom
      have _ : IrreducibleSpace (Spec (CommRingCat.of (Γ(C, U) ⊗[K] Kbar))) := inferInstance
      let isoA : Spec (CommRingCat.of (Γ(C, U) ⊗[K] Kbar)) ≅ pullback hU.fromSpec p :=
        (pullbackSpecIso K Γ(C, U) Kbar).symm ≪≫ pullback.congrHom hw.symm rfl ≪≫
          (pullbackRightPullbackFstIso π q hU.fromSpec).symm
      let ι : Spec (CommRingCat.of (Γ(C, U) ⊗[K] Kbar)) ⟶ Cbar :=
        isoA.hom ≫ pullback.snd hU.fromSpec p
      have hRange : Set.range ι = p ⁻¹' (U : Set C) := by
        have hIso : Function.Surjective isoA.hom.base :=
          (Scheme.Hom.homeomorph isoA.hom).surjective
        have hEq : Set.range ι = Set.range (pullback.snd hU.fromSpec p).base := by
          change Set.range ((pullback.snd hU.fromSpec p).base ∘ isoA.hom.base) = _
          rw [Set.range_comp, hIso.range_eq, Set.image_univ]
        rw [hEq, Scheme.Pullback.range_snd, hU.range_fromSpec]
      rw [← hRange, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ
        (X := Spec (CommRingCat.of (Γ(C, U) ⊗[K] Kbar)))).image
        ι.base ι.continuous.continuousOn
    have hSurjP : Surjective p :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback π q).flip hSurjQ
    have hNeBar : Nonempty Cbar := ⟨(Scheme.Hom.surjective p (s₀ ptK)).choose⟩
    refine @IrreducibleSpace.mk _ _ ⟨fun O₁ O₂ hO₁ hO₂ hne₁ hne₂ => ?_⟩ hNeBar
    obtain ⟨y₁, _, hy₁⟩ := hne₁
    obtain ⟨y₂, _, hy₂⟩ := hne₂
    obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, _⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p y₁)) isOpen_univ
    obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hx₂, _⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p y₂)) isOpen_univ
    have hne12 : ((U₁ ⊓ U₂ : C.Opens) : Set C).Nonempty := by
      obtain ⟨x, _, hx⟩ :=
        PreirreducibleSpace.isPreirreducible_univ _ _ U₁.isOpen U₂.isOpen
          ⟨p y₁, trivial, hx₁⟩ ⟨p y₂, trivial, hx₂⟩
      exact ⟨x, hx⟩
    obtain ⟨x₃, hx₃⟩ := hne12
    obtain ⟨_, ⟨U₃, hU₃, rfl⟩, hx₃', hsub⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open hx₃ (U₁ ⊓ U₂).isOpen
    have hI₁ := hOpenIrr U₁ hU₁ ⟨⟨p y₁, hx₁⟩⟩
    have hI₂ := hOpenIrr U₂ hU₂ ⟨⟨p y₂, hx₂⟩⟩
    have hI₃ := hOpenIrr U₃ hU₃ ⟨⟨x₃, hx₃'⟩⟩
    obtain ⟨y₃, hy₃⟩ := Scheme.Hom.surjective p x₃
    have hy₃' : y₃ ∈ p ⁻¹' (U₃ : Set C) := by simpa [hy₃] using hx₃'
    have hsub₁ : p ⁻¹' (U₃ : Set C) ⊆ p ⁻¹' (U₁ : Set C) :=
      Set.preimage_mono (hsub.trans Set.inter_subset_left)
    have hsub₂ : p ⁻¹' (U₃ : Set C) ⊆ p ⁻¹' (U₂ : Set C) :=
      Set.preimage_mono (hsub.trans Set.inter_subset_right)
    have hO₁U₃ : (O₁ ∩ (p ⁻¹' (U₃ : Set C))).Nonempty := by
      have := hI₁.2 O₁ (p ⁻¹' (U₃ : Set C)) hO₁ (U₃.isOpen.preimage p.continuous)
        ⟨y₁, hx₁, hy₁⟩ ⟨y₃, hsub₁ hy₃', hy₃'⟩
      rcases this with ⟨z, -, hz₁, hz₃⟩
      exact ⟨z, hz₁, hz₃⟩
    have hO₂U₃ : (O₂ ∩ (p ⁻¹' (U₃ : Set C))).Nonempty := by
      have := hI₂.2 O₂ (p ⁻¹' (U₃ : Set C)) hO₂ (U₃.isOpen.preimage p.continuous)
        ⟨y₂, hx₂, hy₂⟩ ⟨y₃, hsub₂ hy₃', hy₃'⟩
      rcases this with ⟨z, -, hz₂, hz₃⟩
      exact ⟨z, hz₂, hz₃⟩
    rcases hO₁U₃ with ⟨z₁, hz₁O, hz₁U⟩
    rcases hO₂U₃ with ⟨z₂, hz₂O, hz₂U⟩
    obtain ⟨z, -, hzO₁, hzO₂⟩ := hI₃.2 O₁ O₂ hO₁ hO₂ ⟨z₁, hz₁U, hz₁O⟩ ⟨z₂, hz₂U, hz₂O⟩
    exact ⟨z, trivial, hzO₁, hzO₂⟩
  -- Step 5: Cbar is a genus-0 prestable curve over Kbar with 1 irreducible component -> no nodes -> Smooth πbar!
  have _ : PrestableFamily πbar := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π q) inferInstance
  have _ : PrestableFamily (Cbar ↘ Spec (CommRingCat.of Kbar)) := ‹PrestableFamily πbar›
  have _ : IsProper (Cbar ↘ Spec (CommRingCat.of Kbar)) := PrestableFamily.toIsProper
  have hNodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      π Kbar q
  have _ : IsReduced Cbar := hNodal.1
  have _ : ConnectedSpace Cbar := IrreducibleSpace.connectedSpace Cbar
  have hPureBar : TauCeti.IsPureDimensional 1 Cbar :=
    TauCeti.isPureDimensional_iff.2 hNodal.2.1
  have hH1Bar : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Cbar.ringCatSheaf) 1) :=
    hGenus Kbar q
  have hpa : arithmeticGenus Kbar Cbar (pure_dimension_one_bound Cbar hPureBar) = 0 :=
    (arithmetic_genus_formula Kbar Cbar hPureBar).2.2.2 hH1Bar
  have hBridges :=
    genusZeroNodeEdgesAreBridges Kbar Cbar hPureBar hNodal.2.2 hpa
  have hNodeEmpty : IsEmpty
      («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus»
        Kbar Cbar πbar) := by
    refine ⟨fun node => ?_⟩
    let G := dualGraph Kbar Cbar πbar hNodal.2.1 (fun x hx _ A hA => by
      subst hA
      exact hNodal.2.2 x hx)
    have hBr : G.IsBridge node := hBridges node trivial
    obtain ⟨v, w, hvw⟩ := G.exists_isLink_of_mem_edgeSet hBr.mem_edgeSet
    have hvwEq : v = w := by
      apply Subtype.ext
      have hv : (v : Set Cbar) = Set.univ := by
        simpa [irreducibleComponents_eq_singleton] using v.property
      have hw : (w : Set Cbar) = Set.univ := by
        simpa [irreducibleComponents_eq_singleton] using w.property
      exact hv.trans hw.symm
    subst hvwEq
    exact hBr.bridgeComponentOf_ne hvw rfl
  have hSmoothTop : πbar.smoothLocus = ⊤ := by
    apply TopologicalSpace.Opens.ext
    change (πbar.smoothLocus : Set Cbar) = Set.univ
    have hCompl := nodeLocus_complement_eq_smoothLocus Kbar Cbar πbar hNodal.2.1 (by
      intro x hx _ A hA
      subst hA
      exact hNodal.2.2 x hx)
    rw [← hCompl]
    simp [Set.range_eq_empty]
  have _ : LocallyOfFinitePresentation πbar :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic.locallyOfFinitePresentation
  exact (Scheme.Hom.smoothLocus_eq_top_iff (f := πbar)).1 hSmoothTop

end HodgeAtoms
