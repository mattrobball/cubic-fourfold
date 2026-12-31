module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Hironaka.Algebra.Local.Defs
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart
import TauCeti.Geometry.Toric.Algebraic.AffineScheme
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import TauCeti.Geometry.Toric.Algebraic.Boundary
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Hironaka.Scheme.Snc.EtaleParameters
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormulaGeneral
import StacksFrontier.AlgebraicGeometry.Blowup.AffinePointBlowup
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- At any regular point of a toric variety over `Spec ℂ`, the reduced boundary (complement of the
dense torus) satisfies Hironaka's normal-crossings condition: some regular system of parameters of
the local ring contains a generator for every minimal prime over the boundary stalk ideal. -/
@[blueprint "toric_boundary_is_snc_at_regular"]
theorem toricVarietyOver_boundary_isSncAt_of_isRegularLocalRing
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ)))
    (q : X.X.left)
    [IsRegularLocalRing (X.X.left.presheaf.stalk q)] :
    let Z : Closeds X.X.left :=
      ⟨(Set.range X.embedding.left)ᶜ,
        X.embedding_isOpenImmersion.base_open.isOpen_range.isClosed_compl⟩
    ∃ (n : ℕ) (z : Fin n → X.X.left.presheaf.stalk q),
      IsLocalRing.IsRegularSystemOfParameters z ∧
      ∀ P ∈ ((Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z)) q).minimalPrimes,
        ∃ i, P = Ideal.span {z i} := by
  obtain ⟨N, V, aN, aV, aM, i, hi, σ, hσ, Y, j, hj, yq, hjq, φ, hcompat, _horbit, hreg,
    _hφ, _hinv⟩ := toricVarietyOver_exists_toricChartAt X q
  letI : AddCommGroup N := aN
  letI : AddCommGroup V := aV
  letI : Module ℝ V := aM
  have hσreg : TauCeti.Toric.IsRegularCone i σ := hreg inferInstance
  haveI : Finite (TauCeti.Toric.ToricRay σ) :=
    TauCeti.Toric.ToricRay.finite_of_fg hσreg.fg
  haveI : Fintype (TauCeti.Toric.ToricRay σ) := Fintype.ofFinite _
  classical
  obtain ⟨l, b, hb⟩ := hσreg.exists_basis_sum
  -- The regular chart ring `A'` and the ring equivalence from the affine coordinate ring.
  set A' := AddMonoidAlgebra ℂ ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) with hA'
  set eAdd : TauCeti.Toric.dualSemigroup hi σ ≃+
      ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) :=
    TauCeti.Toric.regularDualSemigroupEquiv hi hσ hb with heAdd
  set E : TauCeti.Toric.affineCoordinateRing hi σ ≃+* A' :=
    (MonoidAlgebra.mapDomainRingEquiv ℂ eAdd.toMultiplicative).trans
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
        ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))).symm.toRingEquiv with hE
  set t' : A' := TauCeti.Toric.boundaryMonomial ℂ (TauCeti.Toric.ToricRay σ) (Fin l →₀ ℤ)
    with ht'
  set x' : TauCeti.Toric.ToricRay σ → A' :=
    fun ρ ↦ TauCeti.Toric.boundaryCoordinate ℂ (Fin l →₀ ℤ) ρ with hx'
  -- The chart morphism `ψ : Spec A' ⟶ X`, an open immersion.
  haveI : IsIso (CommRingCat.ofHom E.toRingHom) :=
    ⟨CommRingCat.ofHom E.symm.toRingHom, by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_id]
      congr 1
      apply RingHom.ext
      intro x
      simp, by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_id]
      congr 1
      apply RingHom.ext
      intro x
      simp⟩
  set ψ : Spec (CommRingCat.of A') ⟶ X.X.left :=
    Spec.map (CommRingCat.ofHom E.toRingHom) ≫ φ.inv ≫ j with hψ
  haveI := hj
  haveI : IsOpenImmersion ψ := by
    rw [hψ]
    infer_instance
  set qA : TauCeti.Toric.affineToricScheme hi σ := φ.hom yq with hqA
  set q'' : PrimeSpectrum A' := PrimeSpectrum.comap E.symm.toRingHom qA with hq''
  set p' : Ideal A' := q''.asIdeal with hp'
  have hψq : ψ q'' = q := by
    have h1 : Spec.map (CommRingCat.ofHom E.toRingHom) q'' = qA := by
      apply PrimeSpectrum.ext
      show q''.asIdeal.comap E.toRingHom = qA.asIdeal
      rw [hq'']
      show Ideal.comap E.toRingHom (Ideal.comap E.symm.toRingHom qA.asIdeal) = qA.asIdeal
      rw [Ideal.comap_comap]
      simp [← RingEquiv.toRingHom_trans]
    have h2 : φ.inv qA = yq := by
      rw [hqA]
      simp
    rw [hψ]
    show j (φ.inv (Spec.map (CommRingCat.ofHom E.toRingHom) q'')) = q
    rw [h1, h2]
    exact hjq
  subst hψq
  -- The local ring identification `Λ : (A')_{p'} ≃+* O_{X,q}`.
  set eStalk : (Spec (CommRingCat.of A')).presheaf.stalk q'' ≃+*
      Localization.AtPrime p' :=
    RingEquiv.ofBijective (Spec.stalkIso (CommRingCat.of A') q'').hom.hom
      (CategoryTheory.ConcreteCategory.bijective_of_isIso _) with heStalk
  have hψbij : Function.Bijective (ψ.stalkMap q'').hom := by
    haveI := hj
    haveI h1 : IsIso (ψ.stalkMap q'') :=
      IsOpenImmersion.instIsIsoCommRingCatStalkMap ψ q''
    exact CategoryTheory.ConcreteCategory.bijective_of_isIso _
  set eψ : (X.X.left.presheaf.stalk (ψ q'')) ≃+*
      (Spec (CommRingCat.of A')).presheaf.stalk q'' :=
    RingEquiv.ofBijective (ψ.stalkMap q'').hom hψbij with heψ
  set Λ : Localization.AtPrime p' ≃+* X.X.left.presheaf.stalk (ψ q'') :=
    eStalk.symm.trans eψ.symm with hΛ
  intro Z
  set JO : Ideal (X.X.left.presheaf.stalk (ψ q'')) :=
    (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Z)) (ψ q'') with hJO
  set W' : Closeds (Spec (CommRingCat.of A')) :=
    ⟨⇑ψ ⁻¹' (Z : Set X.X.left), Z.isClosed.preimage ψ.continuous⟩ with hW'
  have hJOmap : JO.map (ψ.stalkMap q'').hom =
      (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal W')) q'' := by
    have h1 := Scheme.IdealSheafData.stalkIdeal_comap
      (Scheme.IdealSheafData.vanishingIdeal Z) ψ q''
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_vanishingIdeal_of_isOpenImmersion ψ Z] at h1
    rw [hJO]
    exact h1.symm
  have hstalkSpec : (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal W')) q'' =
      ((Ideal.span {t'}).map (algebraMap A' (Localization.AtPrime p'))).map
        (Spec.stalkIso (CommRingCat.of A') q'').inv.hom := by
    set eΓ := Scheme.ΓSpecIso (CommRingCat.of A') with heΓ
    set m0 : TauCeti.Toric.dualSemigroup hi σ :=
      eAdd.symm (∑ ρ : TauCeti.Toric.ToricRay σ, (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ))) with hm0
    have hm0eq : eAdd m0 = (∑ ρ : TauCeti.Toric.ToricRay σ, (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ))) := by
      rw [hm0]
      exact eAdd.apply_symm_apply _
    have hm0mem : ∀ ⦃x : V⦄, x ∈ σ → 0 ≤ hi.realCharacter (m0 : N →+ ℤ) x :=
      (TauCeti.Toric.mem_dualSemigroup hi (m0 : N →+ ℤ)).1 m0.2
    have hbotface : (⊥ : PointedCone ℝ V).IsFaceOf σ :=
      ⟨fun x hx ↦ by
         have hx0 : x = 0 := by simpa using hx
         rw [hx0]
         exact zero_mem _, by
        intro x y a hx hy ha hxy
        have hxy0 : a • x + y = 0 := by simpa using hxy
        have hax : a • x ∈ σ := σ.smul_mem ha.le hx
        have hneg : -(a • x) ∈ σ := by
          have h2 : y = -(a • x) := eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
          rw [← h2]
          exact hy
        by_contra hx0
        exact hσ.salient _ hax
          (smul_ne_zero (ne_of_gt ha) (fun h ↦ hx0 (h.symm ▸ zero_mem ⊥))) hneg⟩
    have hface : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter ↑m0)) = ⊥ := by
      have hF : ∀ ρ : TauCeti.Toric.ToricRay σ,
          ρ ∉ hσreg.faceOrderIso hi
            ⟨σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter ↑m0)),
              PointedCone.isFaceOf_inf_ker hm0mem⟩ := by
        intro ρ hρ
        rw [TauCeti.Toric.IsRegularCone.mem_faceOrderIso_iff] at hρ
        have hker : hi.realCharacter ↑m0
            (i (TauCeti.Toric.primitiveGenerator hi hσ ρ)) = 0 := hρ.2
        rw [TauCeti.Toric.realCharacter_apply_primitiveGenerator hi hσ hb, ← heAdd] at hker
        have h1ρ : (eAdd m0).1 ρ = 1 := by
          rw [hm0eq]
          simp [Prod.fst_sum, Finset.sum_apply, Finsupp.single_apply]
        rw [h1ρ] at hker
        norm_num at hker
      have hbot : ∀ ρ : TauCeti.Toric.ToricRay σ,
          ρ ∉ hσreg.faceOrderIso hi ⟨⊥, hbotface⟩ := by
        intro ρ hρ
        rw [TauCeti.Toric.IsRegularCone.mem_faceOrderIso_iff] at hρ
        have h0 : i (TauCeti.Toric.primitiveGenerator hi hσ ρ) = 0 := hρ
        have hprim : TauCeti.Toric.primitiveGenerator hi hσ ρ ≠ 0 := by
          rw [← (hb ρ).eq_primitiveGenerator hi hσ]
          exact Module.Basis.ne_zero b _
        exact hprim (hi.injective (h0.trans (map_zero i).symm))
      have hEq : hσreg.faceOrderIso hi
            ⟨σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter ↑m0)),
              PointedCone.isFaceOf_inf_ker hm0mem⟩ =
          hσreg.faceOrderIso hi ⟨⊥, hbotface⟩ := by
        rw [Set.eq_empty_of_forall_notMem hF, Set.eq_empty_of_forall_notMem hbot]
      have hF2 := (hσreg.faceOrderIso hi).toEquiv.injective hEq
      exact congrArg PointedCone.Face.toPointedCone hF2
    have hEmono : E.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m0) 1) = t' := by
      have hsingle : AddMonoidAlgebra.single (eAdd m0) (1 : ℂ) =
          ∏ ρ : TauCeti.Toric.ToricRay σ, x' ρ := by
        have hind : ∀ s : Finset (TauCeti.Toric.ToricRay σ),
            AddMonoidAlgebra.single (∑ ρ ∈ s, (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ))) (1 : ℂ) =
            ∏ ρ ∈ s, AddMonoidAlgebra.single (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ)) (1 : ℂ) := by
          intro s
          induction s using Finset.induction with
          | empty =>
            simp only [Finset.sum_empty, Finset.prod_empty]
            ext m
            by_cases hm : m = 0 <;> simp [hm, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.one_def]
          | insert a s has ih =>
            rw [Finset.sum_insert has, Finset.prod_insert has, ← ih,
              AddMonoidAlgebra.single_mul_single, mul_one]
        calc AddMonoidAlgebra.single (eAdd m0) (1 : ℂ)
            = AddMonoidAlgebra.single (∑ ρ ∈ Finset.univ, (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ))) (1 : ℂ) := by
              rw [hm0eq]
          _ = ∏ ρ, AddMonoidAlgebra.single (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ)) (1 : ℂ) := hind Finset.univ
          _ = ∏ ρ, x' ρ := by
              apply Finset.prod_congr rfl
              intro ρ _
              simp [hx', TauCeti.Toric.boundaryCoordinate_def]
      calc E.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m0) 1)
          = AddMonoidAlgebra.single (eAdd m0) (1 : ℂ) := by
            rw [hE]
            simp [hE]
        _ = t' := by
            have ht'prod : t' = ∏ ρ : TauCeti.Toric.ToricRay σ, x' ρ := by
              rw [ht', TauCeti.Toric.boundaryMonomial_def]
            rw [ht'prod]
            exact hsingle
    have hW'eq : W' = ⟨PrimeSpectrum.zeroLocus (Ideal.span {t'}),
        PrimeSpectrum.isClosed_zeroLocus _⟩ := by
      have hrangebot : ∀ h : (⊥ : PointedCone ℝ V).IsFaceOf σ,
          Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi h) =
          (PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m0) (1 : ℂ)) :
            Set (PrimeSpectrum (TauCeti.Toric.affineCoordinateRing hi σ))) := by
        intro hbotface
        have hmaps : Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (⊥ : PointedCone ℝ V) σ :=
          fun x hx ↦ by
            have hx0 : x = 0 := by simpa using hx
            rw [hx0]
            simp only [LinearMap.id_apply]
            exact zero_mem σ
        set f := AddMonoidHom.toMultiplicative
          (TauCeti.Toric.dualSemigroupMap hi hi (AddMonoidHom.id N) LinearMap.id
            (fun _ ↦ rfl) hmaps) with hfdef
        have hf : ∀ u, ((Multiplicative.toAdd (f u) :
            TauCeti.Toric.dualSemigroup hi ⊥) : N →+ ℤ) = Multiplicative.toAdd u :=
          fun u ↦ TauCeti.Toric.coe_dualSemigroupMap_id hi hmaps _
        have hring : (TauCeti.Toric.affineCoordinateRingMap hi hi (AddMonoidHom.id N)
            LinearMap.id (fun _ ↦ rfl) hmaps).toRingHom =
            MonoidAlgebra.mapDomainRingHom ℂ f := by
          have halg : TauCeti.Toric.affineCoordinateRingMap hi hi (AddMonoidHom.id N)
              LinearMap.id (fun _ ↦ rfl) hmaps = MonoidAlgebra.mapDomainAlgHom ℂ ℂ f := by
            refine MonoidAlgebra.algHom_ext (fun u ↦ ?_) (Subsingleton.elim _ _)
            obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective u
            simp [f]
          rw [halg]
          ext <;> simp
        letI := (MonoidAlgebra.mapDomainRingHom ℂ f).toAlgebra
        haveI hAw : IsLocalization.Away (MonoidAlgebra.single (Multiplicative.ofAdd m0) (1 : ℂ))
            (TauCeti.Toric.affineCoordinateRing hi ⊥) :=
          TauCeti.MonoidAlgebra.isLocalization_away_mapDomainRingHom ℂ f (by
            intro u v huv
            apply Multiplicative.toAdd.injective
            apply Subtype.ext
            rw [← hf, ← hf, huv]) (Multiplicative.ofAdd m0) (by
            refine IsUnit.of_mul_eq_one (Multiplicative.ofAdd ⟨-↑m0, by
              rw [TauCeti.Toric.dualSemigroup_bot]
              exact AddSubmonoid.mem_top _⟩) ?_
            apply Multiplicative.toAdd.injective
            apply Subtype.ext
            simp [hf]) (by
            intro y
            obtain ⟨n, hn⟩ := PointedCone.FG.exists_nonneg_add_nsmul hσreg.fg
              ((TauCeti.Toric.mem_dualSemigroup hi ↑m0).1 m0.2) (fun x hx hmx ↦ by
                have hxmem : x ∈ σ ⊓ PointedCone.ofSubmodule
                    (LinearMap.ker (hi.realCharacter ↑m0)) := ⟨hx, hmx⟩
                rw [hface] at hxmem
                have hx0 : x = 0 := by simpa using hxmem
                rw [hx0]
                simp)
            refine ⟨n, Multiplicative.ofAdd ⟨((Multiplicative.toAdd y : TauCeti.Toric.dualSemigroup hi ⊥) : N →+ ℤ) + n • ↑m0,
              (TauCeti.Toric.mem_dualSemigroup hi _).2 (fun x hx ↦ by simpa using hn x hx)⟩, ?_⟩
            apply Multiplicative.toAdd.injective
            apply Subtype.ext
            simp [hf])
        rw [TauCeti.Toric.faceAffineToricSchemeMap_eq_affineToricSchemeMap,
          TauCeti.Toric.affineToricSchemeMap_def, hring]
        exact PrimeSpectrum.localization_away_comap_range _ _
      apply SetLike.coe_injective
      ext p
      have hψp : ψ p = j (φ.inv (Spec.map (CommRingCat.ofHom E.toRingHom) p)) := rfl
      have hmemZ : ψ p ∈ (Z : Set X.X.left) ↔ ψ p ∉ Set.range X.embedding.left := Iff.rfl
      simp only [hW', TopologicalSpace.Closeds.coe_mk, Set.mem_preimage]
      show ψ p ∈ (Z : Set X.X.left) ↔ Ideal.span {t'} ≤ p.asIdeal
      rw [Ideal.span_singleton_le_iff_mem]
      rw [hmemZ, hψp, hcompat,
        show φ.hom (φ.inv (Spec.map (CommRingCat.ofHom E.toRingHom) p)) =
          Spec.map (CommRingCat.ofHom E.toRingHom) p from by simp]
      simp only [hrangebot, PrimeSpectrum.mem_basicOpen, not_not,
        show (Spec.map (CommRingCat.ofHom E.toRingHom) p).asIdeal =
          Ideal.comap E.toRingHom p.asIdeal from rfl]
      constructor
      · intro h
        have hmem : MonoidAlgebra.single (Multiplicative.ofAdd m0) (1 : ℂ) ∈
            (Spec.map (CommRingCat.ofHom E.toRingHom) p).asIdeal := by
          by_contra hcon
          exact h hcon
        have h2 : E.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m0) 1) ∈
            p.asIdeal := hmem
        rwa [hEmono] at h2
      · intro h
        have h2 : E.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m0) 1) ∈
            p.asIdeal := by rwa [hEmono]
        intro hcon
        exact hcon h2
    have hpre : (Spec (CommRingCat.of A')).isoSpec.inv ⁻¹'
          PrimeSpectrum.zeroLocus (Ideal.span {t'}) =
        PrimeSpectrum.zeroLocus ((Ideal.span {t'}).map eΓ.inv.hom) := by
      refine Set.ext fun p => ?_
      simp only [Set.mem_preimage, Ideal.map_span, Set.image_singleton]
      show Ideal.span {t'} ≤ ((Spec (CommRingCat.of A')).isoSpec.inv p).asIdeal ↔
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom t'} ≤ p.asIdeal
      rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
      have hp_eq : (isAffineOpen_top (Spec (CommRingCat.of A'))).primeIdealOf
          ⟨(Spec (CommRingCat.of A')).isoSpec.inv p, trivial⟩ = p := by
        have h := Stacks.AlgebraicGeometry.primeIdealOf_fromSpec
          (isAffineOpen_top (Spec (CommRingCat.of A'))) p
        rwa [IsAffineOpen.fromSpec_top] at h
      have htop := Stacks.AlgebraicGeometry.primeIdealOf_top_asIdeal
        ((Spec (CommRingCat.of A')).isoSpec.inv p)
      rw [hp_eq] at htop
      constructor
      · intro ht
        rw [htop]
        exact Ideal.mem_map_of_mem _ ht
      · intro ht
        rw [htop] at ht
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _
          (CategoryTheory.ConcreteCategory.bijective_of_isIso eΓ.inv).2).mp ht
        have hyy : y = t' :=
          (CategoryTheory.ConcreteCategory.bijective_of_isIso eΓ.inv).1 hyx
        rwa [hyy] at hy
    have hradmap : ((Ideal.span {t'}).map eΓ.inv.hom).radical =
        (Ideal.span {t'}).map eΓ.inv.hom := by
      have hradspan : (Ideal.span {t'}).IsRadical := by
        rw [ht']
        exact TauCeti.Toric.isRadical_span_boundaryMonomial
      have hcomp1 : eΓ.hom.hom.comp eΓ.inv.hom = RingHom.id _ := by
        have h := congrArg CommRingCat.Hom.hom eΓ.inv_hom_id
        simpa only [CommRingCat.hom_comp, CommRingCat.hom_id] using h
      have hcomp2 : eΓ.inv.hom.comp eΓ.hom.hom = RingHom.id _ := by
        have h := congrArg CommRingCat.Hom.hom eΓ.hom_inv_id
        simpa only [CommRingCat.hom_comp, CommRingCat.hom_id] using h
      have hrad : ((Ideal.span {t'}).map eΓ.inv.hom).IsRadical := by
        intro x hx
        obtain ⟨n, hxn⟩ := Ideal.mem_radical_iff.mp hx
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eΓ.inv.hom
          (CategoryTheory.ConcreteCategory.bijective_of_isIso eΓ.inv).2).mp hxn
        have hmem : eΓ.hom.hom x ∈ Ideal.span {t'} := by
          apply hradspan
          rw [Ideal.mem_radical_iff]
          refine ⟨n, ?_⟩
          rw [← map_pow, ← hyx]
          have h2 : eΓ.hom.hom (eΓ.inv.hom y) = y := by
            have h3 := congrFun (congrArg DFunLike.coe hcomp1) y
            simpa [RingHom.comp_apply] using h3
          rw [h2]
          exact hy
        have hx2 : x = eΓ.inv.hom (eΓ.hom.hom x) := by
          have h3 := congrFun (congrArg DFunLike.coe hcomp2) x
          simpa [RingHom.comp_apply] using h3.symm
        rw [hx2]
        exact Ideal.mem_map_of_mem _ hmem
      exact hrad.radical
    have hg : ((Spec (CommRingCat.of A')).presheaf.germ ⊤ q'' trivial).hom.comp
        eΓ.inv.hom =
        (Spec.stalkIso (CommRingCat.of A') q'').inv.hom.comp
          (algebraMap A' (Localization.AtPrime p')) := by
      have h := congrArg CommRingCat.Hom.hom
        (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A') q'')
      simp only [CommRingCat.hom_comp] at h
      exact h.symm
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map (Scheme.IdealSheafData.vanishingIdeal W') ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A'))⟩ q'' trivial,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hfs : (⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A'))⟩ :
        (Spec (CommRingCat.of A')).affineOpens).property.fromSpec =
        (Spec (CommRingCat.of A')).isoSpec.inv := IsAffineOpen.fromSpec_top
    rw [hfs, hW'eq]
    show ((PrimeSpectrum.vanishingIdeal ((Spec (CommRingCat.of A')).isoSpec.inv ⁻¹'
        PrimeSpectrum.zeroLocus (Ideal.span {t'}))).map
        ((Spec (CommRingCat.of A')).presheaf.germ ⊤ q'' trivial).hom) = _
    have hvan : PrimeSpectrum.vanishingIdeal ((Spec (CommRingCat.of A')).isoSpec.inv ⁻¹'
          PrimeSpectrum.zeroLocus (Ideal.span {t'})) =
        PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus
          ((Ideal.span {t'}).map eΓ.inv.hom)) :=
      congrArg PrimeSpectrum.vanishingIdeal hpre
    rw [hvan, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hradmap, Ideal.map_map,
      hg, ← Ideal.map_map]
  have hidgen : ∀ {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S),
      e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
    intro R S _ _ e
    apply RingHom.ext
    intro x
    simp
  have hmapcomap : ∀ {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
      (I : Ideal S), I.comap e.toRingHom = I.map e.symm.toRingHom := by
    intro R S _ _ e I
    apply le_antisymm
    · rw [Ideal.comap_le_iff_le_map, Ideal.map_map, hidgen e, Ideal.map_id]
      exact e.bijective
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hidgen e, Ideal.comap_id]
  have hJ : JO = ((Ideal.span {t'}).map
      (algebraMap A' (Localization.AtPrime p'))).map Λ.toRingHom := by
    have hmapcomapΛ : (JO.comap Λ.toRingHom).map Λ.toRingHom = JO := by
      rw [hmapcomap Λ JO, Ideal.map_map, hidgen Λ, Ideal.map_id]
    rw [← hmapcomapΛ]
    congr 1
    have hΛc : Λ.toRingHom = eψ.symm.toRingHom.comp eStalk.symm.toRingHom := rfl
    rw [hΛc, ← Ideal.comap_comap, hmapcomap eψ.symm JO, hmapcomap eStalk.symm,
      RingEquiv.symm_symm, RingEquiv.symm_symm, Ideal.map_map]
    have heψ' : eψ.toRingHom = (ψ.stalkMap q'').hom := rfl
    have heStalk' : eStalk.toRingHom =
        (Spec.stalkIso (CommRingCat.of A') q'').hom.hom := rfl
    rw [heψ', heStalk', ← Ideal.map_map, hJOmap, hstalkSpec, Ideal.map_map]
    have hid : (Spec.stalkIso (CommRingCat.of A') q'').hom.hom.comp
        (Spec.stalkIso (CommRingCat.of A') q'').inv.hom = RingHom.id _ := by
      have h := congrArg CommRingCat.Hom.hom
        (Spec.stalkIso (CommRingCat.of A') q'').inv_hom_id
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id] using h
    rw [hid, Ideal.map_id]
  set S : Type := {ρ : TauCeti.Toric.ToricRay σ // x' ρ ∈ p'} with hS
  set w : S → X.X.left.presheaf.stalk (ψ q'') :=
    fun ρ ↦ Λ (algebraMap A' (Localization.AtPrime p') (x' ρ.1)) with hw
  have hwmem : ∀ ρ : S, w ρ ∈ IsLocalRing.maximalIdeal _ := by
    intro ρ
    show Λ (algebraMap A' (Localization.AtPrime p') (x' ρ.1)) ∈ IsLocalRing.maximalIdeal _
    have hnotunit : ¬ IsUnit (algebraMap A' (Localization.AtPrime p') (x' ρ.1)) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p']
      exact fun h ↦ (Ideal.mem_primeCompl_iff.mp h) ρ.2
    have h1 : algebraMap A' (Localization.AtPrime p') (x' ρ.1) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p') := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact mem_nonunits_iff.mpr hnotunit
    rw [IsLocalRing.mem_maximalIdeal] at h1 ⊢
    rw [mem_nonunits_iff] at h1 ⊢
    intro hu
    apply h1
    have h2 := hu.map Λ.symm.toRingHom
    simpa using h2
  have hindepO : LinearIndependent
      (IsLocalRing.ResidueField (X.X.left.presheaf.stalk (ψ q'')))
      (fun ρ : S ↦ (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q''))).toCotangent
        ⟨w ρ, hwmem ρ⟩) := by
    have hmemLoc : ∀ ρ : S, algebraMap A' (Localization.AtPrime p') (x' ρ.1) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p') := by
      intro ρ
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p']
      exact fun h ↦ (Ideal.mem_primeCompl_iff.mp h) ρ.2
    -- Coordinate derivations on the regular chart ring.
    set Dlin : TauCeti.Toric.ToricRay σ → (A' →ₗ[ℂ] A') := fun ρ0 ↦
      ((AddMonoidAlgebra.basis ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) ℂ).constr ℂ)
        (fun m ↦ AddMonoidAlgebra.single (m.1 - Finsupp.single ρ0 1, m.2) ((m.1 ρ0 : ℂ))) with hDlin
    have hDsingle : ∀ (ρ0 : TauCeti.Toric.ToricRay σ)
        (m : (TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) (r : ℂ),
        Dlin ρ0 (AddMonoidAlgebra.single m r) =
          AddMonoidAlgebra.single (m.1 - Finsupp.single ρ0 1, m.2) (r * (m.1 ρ0 : ℂ)) := by
      intro ρ0 m r
      have hsm : AddMonoidAlgebra.single m r =
          r • AddMonoidAlgebra.basis ((TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) ℂ m := by
        rw [AddMonoidAlgebra.basis_apply]
        ext x
        by_cases hx : x = m <;>
          simp [hx, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
            smul_eq_mul]
      rw [hsm, map_smul]
      simp only [hDlin, Module.Basis.constr_basis]
      exact AddMonoidAlgebra.smul_single r _ _
    have hDmono : ∀ (ρ0 : TauCeti.Toric.ToricRay σ)
        (a b : (TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) (c d : ℂ),
        Dlin ρ0 (AddMonoidAlgebra.single a c * AddMonoidAlgebra.single b d) =
          AddMonoidAlgebra.single a c * Dlin ρ0 (AddMonoidAlgebra.single b d) +
          AddMonoidAlgebra.single b d * Dlin ρ0 (AddMonoidAlgebra.single a c) := by
      intro ρ0 a b c d
      have hexp1 : b.1 ρ0 ≠ 0 → (a.1 + (b.1 - Finsupp.single ρ0 1), a.2 + b.2) =
          ((a.1 + b.1) - Finsupp.single ρ0 1, a.2 + b.2) := by
        intro hb
        apply Prod.ext
        · ext ρ
          by_cases hρ : ρ = ρ0
          · rw [hρ]
            show a.1 ρ0 + (b.1 ρ0 - (Finsupp.single ρ0 1) ρ0) =
              (a.1 ρ0 + b.1 ρ0) - (Finsupp.single ρ0 1) ρ0
            rw [Finsupp.single_eq_same]
            omega
          · show a.1 ρ + (b.1 ρ - (Finsupp.single ρ0 1) ρ) =
              (a.1 ρ + b.1 ρ) - (Finsupp.single ρ0 1) ρ
            rw [Finsupp.single_eq_of_ne hρ]
            simp
        · rfl
      have hexp2 : a.1 ρ0 ≠ 0 → (b.1 + (a.1 - Finsupp.single ρ0 1), b.2 + a.2) =
          ((a.1 + b.1) - Finsupp.single ρ0 1, a.2 + b.2) := by
        intro ha
        apply Prod.ext
        · ext ρ
          by_cases hρ : ρ = ρ0
          · rw [hρ]
            show b.1 ρ0 + (a.1 ρ0 - (Finsupp.single ρ0 1) ρ0) =
              (a.1 ρ0 + b.1 ρ0) - (Finsupp.single ρ0 1) ρ0
            rw [Finsupp.single_eq_same]
            omega
          · show b.1 ρ + (a.1 ρ - (Finsupp.single ρ0 1) ρ) =
              (a.1 ρ + b.1 ρ) - (Finsupp.single ρ0 1) ρ
            rw [Finsupp.single_eq_of_ne hρ]
            simp [add_comm]
        · exact add_comm _ _
      have hexp1' : b.1 ρ0 ≠ 0 → a + (b.1 - Finsupp.single ρ0 1, b.2) =
          ((a.1 + b.1) - Finsupp.single ρ0 1, a.2 + b.2) := by
        intro hb
        apply Prod.ext
        · exact congrArg Prod.fst (hexp1 hb)
        · rfl
      have hexp2' : a.1 ρ0 ≠ 0 → b + (a.1 - Finsupp.single ρ0 1, a.2) =
          ((a.1 + b.1) - Finsupp.single ρ0 1, a.2 + b.2) := by
        intro ha
        apply Prod.ext
        · exact congrArg Prod.fst (hexp2 ha)
        · exact add_comm _ _
      rw [AddMonoidAlgebra.single_mul_single, hDsingle, hDsingle, hDsingle,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp only [Prod.fst_add, Prod.snd_add]
      by_cases ha : a.1 ρ0 = 0 <;> by_cases hb : b.1 ρ0 = 0
      · simp only [ha, hb, Finsupp.add_apply, Nat.cast_zero, add_zero, mul_zero,
          AddMonoidAlgebra.single_zero, add_zero]
      · simp only [ha, Finsupp.add_apply, Nat.cast_zero, zero_add, mul_zero,
          AddMonoidAlgebra.single_zero, add_zero, hexp1' hb]
        congr 1
        ring
      · simp only [hb, Finsupp.add_apply, Nat.cast_zero, add_zero, mul_zero,
          AddMonoidAlgebra.single_zero, zero_add, hexp2' ha]
        congr 1
        ring
      · simp only [hexp1' hb, hexp2' ha, ← AddMonoidAlgebra.single_add]
        congr 1
        simp only [Finsupp.add_apply, Nat.cast_add]
        ring
    have hDleibniz : ∀ (ρ0 : TauCeti.Toric.ToricRay σ) (f g : A'),
        Dlin ρ0 (f * g) = f * Dlin ρ0 g + g * Dlin ρ0 f := by
      intro ρ0 f g
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ =>
        simp only [add_mul, mul_add, map_add, ih₁, ih₂, add_smul, smul_add]
        try ring
      | single m r =>
        induction g using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ =>
          simp only [mul_add, add_mul, map_add, ih₁, ih₂, smul_add, add_smul]
          try ring
        | single m' r' =>
          rw [hDmono ρ0 m m' r r']
    have hDx' : ∀ (ρ0 ρ : TauCeti.Toric.ToricRay σ),
        Dlin ρ0 (x' ρ) = if ρ = ρ0 then 1 else 0 := by
      intro ρ0 ρ
      have h1 : x' ρ = AddMonoidAlgebra.single (Finsupp.single ρ 1, (0 : Fin l →₀ ℤ)) (1 : ℂ) := by
        simp [hx', TauCeti.Toric.boundaryCoordinate_def]
      rw [h1, hDsingle]
      by_cases hρ : ρ = ρ0
      · subst hρ
        simp only [Finsupp.single_eq_same, Nat.cast_one, mul_one, if_pos rfl]
        rw [show (Finsupp.single ρ 1 - Finsupp.single ρ 1, (0 : Fin l →₀ ℤ)) =
            (0 : (TauCeti.Toric.ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) from by simp]
        rw [← AddMonoidAlgebra.one_def]
        simp
      · simp [hρ, Finsupp.single_eq_of_ne hρ]
    have hDmem : ∀ (ρ0 : TauCeti.Toric.ToricRay σ) {f : A'}, f ∈ p' ^ 2 → Dlin ρ0 f ∈ p' := by
      intro ρ0 f hf
      rw [pow_two] at hf
      exact Submodule.mul_induction_on hf (fun a ha b hb ↦ by
        rw [hDleibniz]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
        (fun x y ihx ihy ↦ by
          rw [map_add]
          exact Ideal.add_mem _ ihx ihy)
    rw [linearIndependent_iff']
    intro s g hg ρ0 hρ0
    dsimp only at hg
    have hlift : ∀ ρ : S, ∃ b : X.X.left.presheaf.stalk (ψ q''),
        IsLocalRing.residue _ b = g ρ :=
      fun ρ ↦ IsLocalRing.residue_surjective (g ρ)
    choose b hb using hlift
    have hsmul : ∀ (bb : X.X.left.presheaf.stalk (ψ q''))
        (x : ↥(IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')))),
        (IsLocalRing.maximalIdeal _).toCotangent (bb • x) =
          IsLocalRing.residue _ bb • (IsLocalRing.maximalIdeal _).toCotangent x :=
      fun bb x ↦ LinearMap.map_smulₛₗ (IsLocalRing.toCotangentSpace _) bb x
    have hmemO : (∑ ρ ∈ s, b ρ * w ρ) ∈
        (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')))^2 := by
      have hsum : (∑ ρ ∈ s, g ρ • (IsLocalRing.maximalIdeal _).toCotangent ⟨w ρ, hwmem ρ⟩) =
          (IsLocalRing.maximalIdeal _).toCotangent (∑ ρ ∈ s, b ρ • ⟨w ρ, hwmem ρ⟩) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [hsmul, hb ρ]
      rw [hsum, Ideal.toCotangent_eq_zero] at hg
      have hval : ((∑ ρ ∈ s, b ρ • ⟨w ρ, hwmem ρ⟩ :
          ↥(IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')))) :
            X.X.left.presheaf.stalk (ψ q'')) = ∑ ρ ∈ s, b ρ * w ρ := by
        simp [smul_eq_mul]
      rwa [hval] at hg
    have hwρ : ∀ ρ : S, Λ.symm (w ρ) =
        algebraMap A' (Localization.AtPrime p') (x' ρ.1) := by
      intro ρ
      simp [hw]
    have hmapm : ∀ y ∈ IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')),
        Λ.symm y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p') := by
      intro y hy
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      intro hu
      apply hy
      have h2 := hu.map Λ.toRingHom
      rw [show Λ.toRingHom (Λ.symm y) = y from Λ.apply_symm_apply y] at h2
      exact h2
    have hΛ2 : Λ.symm (∑ ρ ∈ s, b ρ * w ρ) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime p'))^2 := by
      have hle2 : (IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q''))).map
            Λ.symm.toRingHom ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime p') := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        exact hmapm y hy
      have hmem1 : Λ.symm (∑ ρ ∈ s, b ρ * w ρ) ∈
          ((IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')))^2).map
            Λ.symm.toRingHom :=
        Ideal.mem_map_of_mem _ hmemO
      have hle : ((IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')))^2).map
            Λ.symm.toRingHom ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime p'))^2 := by
        rw [pow_two, pow_two, Ideal.map_mul]
        exact Ideal.mul_mono hle2 hle2
      exact hle hmem1
    have hFmem : (∑ ρ ∈ s, Λ.symm (b ρ) * algebraMap A' (Localization.AtPrime p') (x' ρ.1)) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime p'))^2 := by
      have heq : (∑ ρ ∈ s, Λ.symm (b ρ) * algebraMap A' (Localization.AtPrime p') (x' ρ.1)) =
          Λ.symm (∑ ρ ∈ s, b ρ * w ρ) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [map_mul, hwρ]
      rwa [heq]
    choose f hf using (fun ρ ↦ IsLocalization.surj p'.primeCompl (Λ.symm (b ρ)))
    have hprodmem : ∀ t : Finset S, (∏ ρ ∈ t, ((f ρ).2 : A')) ∈ p'.primeCompl := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert ρ t hρt ih =>
        rw [Finset.prod_insert hρt]
        exact (p'.primeCompl).mul_mem (f ρ).2.2 ih
    have hS0 : (∏ ρ ∈ s, ((f ρ).2 : A')) ∈ p'.primeCompl := hprodmem s
    set G' : S → A' := fun ρ ↦ (f ρ).1 * ∏ ρ' ∈ s.erase ρ, ((f ρ').2 : A') with hG'def
    have hG'eq : ∀ ρ ∈ s, algebraMap A' (Localization.AtPrime p') (G' ρ) =
        Λ.symm (b ρ) * algebraMap A' (Localization.AtPrime p') (∏ ρ' ∈ s, ((f ρ').2 : A')) := by
      intro ρ hρ
      have h1 : algebraMap A' (Localization.AtPrime p') (G' ρ) =
          Λ.symm (b ρ) * algebraMap A' (Localization.AtPrime p')
            (((f ρ).2 : A') * ∏ ρ' ∈ s.erase ρ, ((f ρ').2 : A')) := by
        simp only [hG'def]
        rw [map_mul, map_prod, ← hf ρ, mul_assoc, ← map_prod, ← map_mul]
      rw [h1, Finset.mul_prod_erase s (fun ρ ↦ ((f ρ).2 : A')) hρ]
    set B : A' := ∑ ρ ∈ s, G' ρ * x' ρ.1 with hBdef
    have hBmem : B ∈ p' := by
      rw [hBdef]
      exact sum_mem (fun ρ _ ↦ Ideal.mul_mem_left _ _ ρ.2)
    have halgB : algebraMap A' (Localization.AtPrime p') B =
        (∑ ρ ∈ s, Λ.symm (b ρ) * algebraMap A' (Localization.AtPrime p') (x' ρ.1)) *
          algebraMap A' (Localization.AtPrime p') (∏ ρ ∈ s, ((f ρ).2 : A')) := by
      rw [hBdef, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [map_mul, hG'eq ρ hρ]
      ring
    have hmLoc : IsLocalRing.maximalIdeal (Localization.AtPrime p') ≤
        (p').map (algebraMap A' (Localization.AtPrime p')) := by
      intro y hy
      obtain ⟨u, hu⟩ := IsLocalization.surj p'.primeCompl y
      have hnotunit : ¬ IsUnit y :=
        mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal y).mp hy)
      have hunit2 : IsUnit (algebraMap A' (Localization.AtPrime p') (u.2 : A')) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p' _).mpr u.2.2
      obtain ⟨V, hV⟩ := hunit2
      have hy2 : y = (y * algebraMap A' (Localization.AtPrime p') (u.2 : A')) * (V⁻¹).val := by
        rw [← hV]
        simp [mul_assoc]
      have ha : u.1 ∈ p' := by
        by_contra hcon
        have hunit1 : IsUnit (algebraMap A' (Localization.AtPrime p') u.1) :=
          (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p' _).mpr
            (Ideal.mem_primeCompl_iff.mpr hcon)
        apply hnotunit
        rw [hy2, hu]
        exact hunit1.mul (Units.isUnit V⁻¹)
      have hmem1 : y * algebraMap A' (Localization.AtPrime p') (u.2 : A') ∈
          (p').map (algebraMap A' (Localization.AtPrime p')) := by
        rw [hu]
        exact Ideal.mem_map_of_mem _ ha
      rw [hy2]
      exact Ideal.mul_mem_right _ _ hmem1
    have hmemmap : algebraMap A' (Localization.AtPrime p') B ∈
        (p'^2).map (algebraMap A' (Localization.AtPrime p')) := by
      have hmem2 : algebraMap A' (Localization.AtPrime p') B ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime p'))^2 := by
        rw [halgB]
        exact Ideal.mul_mem_right _ _ hFmem
      have hle : (IsLocalRing.maximalIdeal (Localization.AtPrime p'))^2 ≤
          (p'^2).map (algebraMap A' (Localization.AtPrime p')) := by
        rw [pow_two, pow_two, Ideal.map_mul]
        exact Ideal.mul_mono hmLoc hmLoc
      exact hle hmem2
    obtain ⟨t, htC, htB⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p'.primeCompl
        (Localization.AtPrime p') (p'^2) B).mp hmemmap
    have ht : t ∉ p' := Ideal.mem_primeCompl_iff.mp htC
    have hDt : Dlin ρ0.1 (t * B) ∈ p' := hDmem ρ0.1 htB
    rw [hDleibniz] at hDt
    have hterm : ∀ ρ : S, Dlin ρ0.1 (G' ρ * x' ρ.1) =
        G' ρ * (if ρ.1 = ρ0.1 then (1 : A') else 0) + x' ρ.1 * Dlin ρ0.1 (G' ρ) := by
      intro ρ
      rw [hDleibniz ρ0.1 (G' ρ) (x' ρ.1), hDx' ρ0.1 ρ.1]
    have hE : (∑ ρ ∈ s, x' ρ.1 * Dlin ρ0.1 (G' ρ)) ∈ p' :=
      sum_mem (fun ρ _ ↦ Ideal.mul_mem_right _ _ ρ.2)
    have hDB : Dlin ρ0.1 B = G' ρ0 + ∑ ρ ∈ s, x' ρ.1 * Dlin ρ0.1 (G' ρ) := by
      rw [hBdef, map_sum]
      simp only [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      trans (G' ρ0 * (if ρ0.1 = ρ0.1 then (1 : A') else 0))
      · apply Finset.sum_eq_single ρ0
        · intro ρ _ hρne
          have hne : ρ.1 ≠ ρ0.1 := fun h ↦ hρne (Subtype.ext h)
          simp [hne]
        · intro hcon
          exact absurd hρ0 hcon
      · simp
    have htG' : t * G' ρ0 ∈ p' := by
      have htD : t * Dlin ρ0.1 B ∈ p' := by
        have h2 : B * Dlin ρ0.1 t ∈ p' := Ideal.mul_mem_right _ _ hBmem
        have h3 : t * Dlin ρ0.1 B =
            (t * Dlin ρ0.1 B + B * Dlin ρ0.1 t) - B * Dlin ρ0.1 t := by ring
        rw [h3]
        exact Ideal.sub_mem _ hDt h2
      have htE : t * (∑ ρ ∈ s, x' ρ.1 * Dlin ρ0.1 (G' ρ)) ∈ p' :=
        Ideal.mul_mem_left _ _ hE
      have h4 : t * G' ρ0 =
          t * Dlin ρ0.1 B - t * (∑ ρ ∈ s, x' ρ.1 * Dlin ρ0.1 (G' ρ)) := by
        rw [hDB]; ring
      rw [h4]
      exact Ideal.sub_mem _ htD htE
    have hG'ρ0 : G' ρ0 ∈ p' := by
      rcases Ideal.IsPrime.mem_or_mem' htG' with h | h
      · exact absurd h ht
      · exact h
    have hGmem : Λ.symm (b ρ0) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p') := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hunitS0 : IsUnit (algebraMap A' (Localization.AtPrime p')
          (∏ ρ ∈ s, ((f ρ).2 : A'))) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p' _).mpr hS0
      have hprod : IsUnit (Λ.symm (b ρ0) * algebraMap A' (Localization.AtPrime p')
          (∏ ρ ∈ s, ((f ρ).2 : A'))) := hu.mul hunitS0
      rw [← hG'eq ρ0 hρ0] at hprod
      have hnonunit : ¬ IsUnit (algebraMap A' (Localization.AtPrime p') (G' ρ0)) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p']
        exact fun h ↦ (Ideal.mem_primeCompl_iff.mp h) hG'ρ0
      exact hnonunit hprod
    have hbmem : b ρ0 ∈ IsLocalRing.maximalIdeal (X.X.left.presheaf.stalk (ψ q'')) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hGmem ⊢
      intro hu
      apply hGmem
      have h2 := hu.map Λ.symm.toRingHom
      exact h2
    rw [← hb ρ0]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hbmem
  obtain ⟨n, z, hz, σS, _hσS_inj, hzσS⟩ :=
    exists_span_eq_maximalIdeal_of_linearIndependent w hwmem hindepO
  refine ⟨n, z, hz, ?_⟩
  intro P hP
  have ht'prod : t' = ∏ ρ : TauCeti.Toric.ToricRay σ, x' ρ := by
    rw [ht', TauCeti.Toric.boundaryMonomial_def]
  have hspanx' : ∀ ρ : TauCeti.Toric.ToricRay σ, Ideal.span {t'} ≤ Ideal.span {x' ρ} := by
    intro ρ
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨∏ ρ' ∈ Finset.univ.erase ρ, x' ρ', ?_⟩
    rw [ht'prod, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ)]
  have hminA' : ∀ Q ∈ (Ideal.span {t'}).minimalPrimes, ∃ ρ, Q = Ideal.span {x' ρ} := by
    intro Q hQ
    haveI := hQ.isPrime
    have ht'Q : t' ∈ Q := hQ.le (Ideal.mem_span_singleton_self t')
    rw [ht'prod] at ht'Q
    obtain ⟨ρ, -, hρ⟩ := Ideal.IsPrime.prod_mem_iff.mp ht'Q
    refine ⟨ρ, le_antisymm ?_ ?_⟩
    · have hprime : (Ideal.span {x' ρ}).IsPrime := by
        have h := TauCeti.Toric.isPrime_span_boundaryCoordinate_image (R := ℂ)
          (Q := Fin l →₀ ℤ) {ρ}
        rwa [Set.image_singleton] at h
      exact hQ.2 ⟨hprime, hspanx' ρ⟩
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hρ))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hρ)
  have hP0 : P.comap Λ.toRingHom ∈
      ((Ideal.span {t'}).map (algebraMap A' (Localization.AtPrime p'))).minimalPrimes := by
    rw [hJ] at hP
    obtain ⟨⟨hPprime, hPle⟩, hPmin⟩ := hP
    haveI := hPprime
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro htop
        apply hPprime.ne_top
        have hmapΛ : (P.comap Λ.toRingHom).map Λ.toRingHom = P := by
          rw [hmapcomap Λ P, Ideal.map_map, hidgen Λ, Ideal.map_id]
        rw [← hmapΛ, htop, Ideal.map_top]
      · intro x y hxy
        rw [Ideal.mem_comap, map_mul] at hxy
        haveI := hPprime
        exact (Ideal.IsPrime.mem_or_mem' hxy).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
    · have h2 : (((Ideal.span {t'}).map (algebraMap A' (Localization.AtPrime p'))).map
          Λ.toRingHom).comap Λ.toRingHom ≤ P.comap Λ.toRingHom :=
        Ideal.comap_mono hPle
      rwa [Ideal.comap_map_of_bijective Λ.toRingHom Λ.bijective] at h2
    · intro Q hQ hQle
      have h1 : P ≤ Q.map Λ.toRingHom := by
        apply hPmin
        · refine ⟨?_, Ideal.map_mono hQ.2⟩
          have hmapQ : Q.map Λ.toRingHom = Q.comap Λ.symm.toRingHom :=
            (hmapcomap Λ.symm Q).symm
          rw [hmapQ]
          refine ⟨?_, ?_⟩
          · intro htop
            apply hQ.1.ne_top
            calc Q = (Q.map Λ.toRingHom).comap Λ.toRingHom :=
                  (Ideal.comap_map_of_bijective Λ.toRingHom Λ.bijective).symm
              _ = ⊤ := by rw [hmapQ.trans htop, Ideal.comap_top]
          · intro x y hxy
            rw [Ideal.mem_comap, map_mul] at hxy
            haveI := hQ.1
            exact (Ideal.IsPrime.mem_or_mem' hxy).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
        · exact Ideal.map_le_iff_le_comap.mpr hQle
      have h2 : P.comap Λ.toRingHom ≤ (Q.map Λ.toRingHom).comap Λ.toRingHom :=
        Ideal.comap_mono h1
      rwa [Ideal.comap_map_of_bijective Λ.toRingHom Λ.bijective] at h2
  have hP0' : (P.comap Λ.toRingHom).comap (algebraMap A' (Localization.AtPrime p')) ∈
      (Ideal.span {t'}).minimalPrimes := by
    have hminmap := IsLocalization.minimalPrimes_map p'.primeCompl
      (Localization.AtPrime p') (Ideal.span {t'})
    rw [hminmap] at hP0
    exact hP0
  obtain ⟨ρ, hρeq⟩ := hminA' _ hP0'
  have hx'ρ : x' ρ ∈ p' := by
    by_contra hcon
    have hmem : algebraMap A' (Localization.AtPrime p') (x' ρ) ∈ P.comap Λ.toRingHom := by
      have h1 : x' ρ ∈ (P.comap Λ.toRingHom).comap (algebraMap A' (Localization.AtPrime p')) := by
        rw [hρeq]
        exact Ideal.mem_span_singleton_self _
      exact h1
    have hunit : IsUnit (algebraMap A' (Localization.AtPrime p') (x' ρ)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p') p' _).mpr
        (Ideal.mem_primeCompl_iff.mpr hcon)
    have htop : P.comap Λ.toRingHom = ⊤ :=
      (P.comap Λ.toRingHom).eq_top_of_isUnit_mem hmem hunit
    exact hP0.isPrime.ne_top htop
  have hprimeLoc : ((Ideal.span {x' ρ}).map
      (algebraMap A' (Localization.AtPrime p'))).IsPrime := by
    have hspanprime : (Ideal.span {x' ρ}).IsPrime := by
      have h := TauCeti.Toric.isPrime_span_boundaryCoordinate_image (R := ℂ)
        (Q := Fin l →₀ ℤ) {ρ}
      rwa [Set.image_singleton] at h
    haveI := hspanprime
    have hle : Ideal.span {x' ρ} ≤ p' :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx'ρ)
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : algebraMap A' (Localization.AtPrime p') (1 : A') ∈
          (Ideal.span {x' ρ}).map (algebraMap A' (Localization.AtPrime p')) := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨c, hcM, hc⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        p'.primeCompl (Localization.AtPrime p') (Ideal.span {x' ρ}) 1).mp h1
      have hc' : c ∈ Ideal.span {x' ρ} := by simpa using hc
      exact (Ideal.mem_primeCompl_iff.mp hcM) (hle hc')
    · intro a b hab
      obtain ⟨⟨α, s⟩, hα⟩ := IsLocalization.surj p'.primeCompl a
      obtain ⟨⟨β, t⟩, hβ⟩ := IsLocalization.surj p'.primeCompl b
      dsimp only at hα hβ
      have habαβ : α * β ∈ Ideal.span {x' ρ} := by
        have h1 : algebraMap A' (Localization.AtPrime p') (α * β) ∈
            (Ideal.span {x' ρ}).map (algebraMap A' (Localization.AtPrime p')) := by
          have h2 : algebraMap A' (Localization.AtPrime p') (α * β) =
              algebraMap A' (Localization.AtPrime p') s *
                algebraMap A' (Localization.AtPrime p') t * (a * b) := by
            rw [map_mul, ← hα, ← hβ]
            ring
          rw [h2]
          exact Ideal.mul_mem_left _ _ hab
        obtain ⟨c, hcM, hc⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
          p'.primeCompl (Localization.AtPrime p') _ _).mp h1
        have hcspan : c ∉ Ideal.span {x' ρ} := fun hc' ↦
          (Ideal.mem_primeCompl_iff.mp hcM) (hle hc')
        have h3 : (α * β) * c ∈ Ideal.span {x' ρ} := by rwa [mul_comm] at hc
        have hcases := Ideal.IsPrime.mem_or_mem' h3
        refine hcases.elim (fun h ↦ h) (fun h ↦ absurd h hcspan)
      have hcαβ := Ideal.IsPrime.mem_or_mem' habαβ
      refine hcαβ.elim (fun hαmem ↦ ?_) (fun hβmem ↦ ?_)
      · left
        have hαmap : algebraMap A' (Localization.AtPrime p') α ∈
            (Ideal.span {x' ρ}).map (algebraMap A' (Localization.AtPrime p')) :=
          Ideal.mem_map_of_mem _ hαmem
        obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p') s
        have ha2 : a = (u⁻¹).val * algebraMap A' (Localization.AtPrime p') α := by
          rw [← hα, ← hu, mul_comm a (u.val), ← mul_assoc, Units.inv_mul, one_mul]
        rw [ha2]
        exact Ideal.mul_mem_left _ _ hαmap
      · right
        have hβmap : algebraMap A' (Localization.AtPrime p') β ∈
            (Ideal.span {x' ρ}).map (algebraMap A' (Localization.AtPrime p')) :=
          Ideal.mem_map_of_mem _ hβmem
        obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p') t
        have hb2 : b = (u⁻¹).val * algebraMap A' (Localization.AtPrime p') β := by
          rw [← hβ, ← hu, mul_comm b (u.val), ← mul_assoc, Units.inv_mul, one_mul]
        rw [hb2]
        exact Ideal.mul_mem_left _ _ hβmap
  have hPLoc : P.comap Λ.toRingHom =
      (Ideal.span {x' ρ}).map (algebraMap A' (Localization.AtPrime p')) := by
    apply le_antisymm
    · exact hP0.2 ⟨hprimeLoc, Ideal.map_mono (hspanx' ρ)⟩
        (Ideal.map_le_iff_le_comap.mpr (by rw [hρeq]))
    · exact Ideal.map_le_iff_le_comap.mpr (by rw [hρeq])
  have hPeq : P = Ideal.span {w ⟨ρ, hx'ρ⟩} := by
    have hmapΛ : (P.comap Λ.toRingHom).map Λ.toRingHom = P := by
      rw [hmapcomap Λ P, Ideal.map_map, hidgen Λ, Ideal.map_id]
    rw [← hmapΛ, hPLoc, Ideal.map_map]
    simp [hw, Ideal.map_span]
  exact ⟨σS ⟨ρ, hx'ρ⟩, by rw [hPeq, hzσS]⟩

end HodgeAtoms
