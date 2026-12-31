module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import StacksFrontier.RingTheory.NaiveCotangent.ConormalFiniteProjective
import StacksFrontier.RingTheory.Regular.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison.comparison_quasi_isomorphism

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.CommonFiniteProjectiveRoof

universe u

private lemma extension_cotangent_finite_projective
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (P : Algebra.Extension.{u} R S)
    (hP : ∀ x : PrimeSpectrum S,
      ∃ g : P.Ring, algebraMap P.Ring S g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap P.Ring (Localization.Away g)) P.ker = Ideal.ofList rs) :
    Module.Finite S P.Cotangent ∧ Module.Projective S P.Cotangent := by
  have hreg : Stacks.Ideal.IsRegular P.ker := by
    intro p hp
    let q : Ideal S := Ideal.map (algebraMap P.Ring S) p.asIdeal
    have hcomap : q.comap (algebraMap P.Ring S) = p.asIdeal := by
      dsimp [q]
      rw [Ideal.comap_map_of_surjective _ P.algebraMap_surjective]
      exact sup_eq_left.mpr hp
    have hq : q.IsPrime := by
      refine ⟨fun htop => p.isPrime.ne_top ?_, fun {a b} hab => ?_⟩
      · rw [← hcomap, htop, Ideal.comap_top]
      · obtain ⟨a', rfl⟩ := P.algebraMap_surjective a
        obtain ⟨b', rfl⟩ := P.algebraMap_surjective b
        have hmem : a' * b' ∈ p.asIdeal := by
          rw [← hcomap]
          change algebraMap P.Ring S (a' * b') ∈ q
          rwa [map_mul]
        rcases p.isPrime.mem_or_mem hmem with ha | hb
        · exact Or.inl (Ideal.mem_map_of_mem _ ha)
        · exact Or.inr (Ideal.mem_map_of_mem _ hb)
    obtain ⟨g, hg, rs, hrs, hmap⟩ := hP ⟨q, hq⟩
    refine ⟨g, fun hgp => hg (Ideal.mem_map_of_mem _ hgp), rs.length, rs.get, ?_, ?_⟩
    · rwa [List.ofFn_get]
    · rw [hmap, Ideal.ofList]
      congr 1
      ext x
      simp [List.mem_iff_get]
  exact Stacks.Algebra.Extension.cotangent_finite_projective_of_quasiregular P
    hreg.isKoszulRegular.isQuasiregular

private lemma awayRegularToAtPrime
    {A C : Type u} [CommRing A] [CommRing C]
    (f : A →+* C) (I : Ideal A)
    (hIle : ∀ x : PrimeSpectrum C, I ≤ x.asIdeal.comap f)
    (hcover : ∀ x : PrimeSpectrum C,
      ∃ g : A, f g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap A (Localization.Away g)) I = Ideal.ofList rs) :
    ∀ x : PrimeSpectrum C,
      ∃ rs : List (Localization.AtPrime (x.asIdeal.comap f)),
        RingTheory.Sequence.IsRegular (Localization.AtPrime (x.asIdeal.comap f)) rs ∧
        Ideal.map (algebraMap A (Localization.AtPrime (x.asIdeal.comap f))) I =
          Ideal.ofList rs := by
  intro x
  obtain ⟨g, hg, rs, hrs, hI⟩ := hcover x
  let p : Ideal A := x.asIdeal.comap f
  have hp : p.IsPrime := inferInstance
  have hgp : g ∉ p := by simpa [p] using hg
  have hgp' : g ∈ p.primeCompl := by simpa using hgp
  have hpow : Submonoid.powers g ≤ p.primeCompl := Submonoid.powers_le.2 hgp'
  have hdisj : Disjoint (Submonoid.powers g : Set A) (p : Set A) := by
    refine Set.disjoint_left.mpr fun a haM haP => ?_
    have haNotP : a ∉ p := by
      have haPC : a ∈ p.primeCompl := hpow haM
      simpa using haPC
    exact haNotP haP
  let S := Localization.Away g
  let q : Ideal S := Ideal.map (algebraMap A S) p
  have hq : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers g) (Localization.Away g) p hp hdisj
  letI : q.IsPrime := hq
  have hqcomap : q.comap (algebraMap A S) = p :=
    IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers g) (Localization.Away g) hp hdisj
  let T' := Localization.AtPrime q
  have hTprime : IsLocalization.AtPrime T' p := by
    simpa only [hqcomap] using
      (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers g) T' q)
  letI : IsLocalization.AtPrime T' p := hTprime
  let e : Localization.AtPrime p ≃ₐ[A] T' :=
    IsLocalization.algEquiv p.primeCompl _ _
  have hu : IsUnit (algebraMap A (Localization.AtPrime p) g) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (S := Localization.AtPrime p) p g).2 hgp'
  have hu' : IsUnit (algebraMap A T' g) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (S := T') p g).2 hgp'
  let fT : S →+* Localization.AtPrime p :=
    Localization.awayLift (algebraMap A (Localization.AtPrime p)) g hu
  let fT' : S →+* T' := Localization.awayLift (algebraMap A T') g hu'
  have hcomp : (e.toRingEquiv : Localization.AtPrime p →+* T').comp fT = fT' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    simp [fT, fT', e, Localization.awayLift]
  have hseqle : Ideal.ofList rs ≤ q := by
    rw [← hI]
    exact Ideal.map_mono (hIle x)
  have hmem : ∀ r ∈ rs, r ∈ q := fun r hr => hseqle (Ideal.subset_span hr)
  have hregular' : RingTheory.Sequence.IsRegular T' (rs.map (algebraMap S T')) :=
    RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isLocalization_of_mem
      (S := T') (p := q) hrs.toIsWeaklyRegular hmem
  have hfT' : fT' = algebraMap S T' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    simp [fT', Localization.awayLift, ← IsScalarTower.algebraMap_apply A S T']
  have hmap : (e.toRingEquiv : Localization.AtPrime p →+* T').comp fT = algebraMap S T' := by
    rw [hcomp, hfT']
  have hregular : RingTheory.Sequence.IsRegular (Localization.AtPrime p) (rs.map fT) := by
    letI := RingHomInvPair.of_ringEquiv e.toRingEquiv
    letI := RingHomInvPair.symm (↑e.toRingEquiv : Localization.AtPrime p →+* T')
      (e.toRingEquiv.symm : T' →+* Localization.AtPrime p)
    apply (e.toRingEquiv.toSemilinearEquiv.isRegular_congr' (rs.map fT)).mpr
    have hseq : (rs.map fT).map (↑e.toRingEquiv : Localization.AtPrime p →+* T') =
        rs.map (algebraMap S T') := by
      rw [List.map_map]
      exact List.map_congr_left fun r _ => DFunLike.congr_fun hmap r
    rw [hseq]
    exact hregular'
  have hcompA : fT.comp (algebraMap A S) = algebraMap A (Localization.AtPrime p) := by
    ext a
    simp [fT, Localization.awayLift]
  have hideal :
      Ideal.map (algebraMap A (Localization.AtPrime p)) I = Ideal.ofList (rs.map fT) := by
    rw [← Ideal.map_ofList fT rs, ← hI, Ideal.map_map, hcompA]
  exact ⟨rs.map fT, hregular, hideal⟩

private lemma quasiIso_double_baseChange_away_one
    {B' : Type u} [CommRing B']
    {M₁ M₀ N₁ N₀ : Type u}
    [AddCommGroup M₁] [Module B' M₁] [AddCommGroup M₀] [Module B' M₀]
    [AddCommGroup N₁] [Module B' N₁] [AddCommGroup N₀] [Module B' N₀]
    (dM : M₁ →ₗ[B'] M₀) (dN : N₁ →ₗ[B'] N₀)
    (f₁ : M₁ →ₗ[B'] N₁) (f₀ : M₀ →ₗ[B'] N₀)
    (hcomm : dN ∘ₗ f₁ = f₀ ∘ₗ dM)
    (hR : (ComplexShape.up ℤ).Rel (-1) 0)
    (hqi : QuasiIso (HomologicalComplex.mkHomFromDouble hR (by decide)
      (ModuleCat.ofHom f₁ ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom dN) hR).inv)
      (ModuleCat.ofHom f₀ ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom dN) hR (by decide)).inv)
      (by
        rw [HomologicalComplex.double_d _ hR (by decide)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact ModuleCat.hom_ext hcomm)
      (fun _ _ => by
        rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero]))) :
    let S := Localization.Away (1 : B')
    QuasiIso (HomologicalComplex.doubleMap hR (by decide)
      (ModuleCat.ofHom (f₁.baseChange S)) (ModuleCat.ofHom (f₀.baseChange S))
      (by
        refine ModuleCat.hom_ext ?_
        change (dN.baseChange S) ∘ₗ (f₁.baseChange S) = (f₀.baseChange S) ∘ₗ (dM.baseChange S)
        rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hcomm])) := by
  intro S
  let e : B' ≃ₐ[B'] S :=
    IsLocalization.atUnits B' (Submonoid.powers (1 : B')) (by rintro _ ⟨n, rfl⟩; simp)
  let unbase : ∀ (M : Type u) [AddCommGroup M] [Module B' M], (S ⊗[B'] M) ≃ₗ[B'] M :=
    fun M _ _ => (LinearEquiv.rTensor M e.symm.toLinearEquiv).trans (TensorProduct.lid B' M)
  have hunbase_map : ∀ {P Q : Type u} [AddCommGroup P] [Module B' P]
      [AddCommGroup Q] [Module B' Q] (g : P →ₗ[B'] Q) (x : S ⊗[B'] P),
      unbase Q (g.baseChange S x) = g (unbase P x) := by
    intro P Q _ _ _ _ g x
    induction x using TensorProduct.inductionOn with
    | tmul s p =>
      simp [unbase, LinearMap.baseChange_tmul, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  let CM := HomologicalComplex.double (ModuleCat.ofHom dM) hR
  let CN := HomologicalComplex.double (ModuleCat.ofHom dN) hR
  let cB : CM ⟶ CN := HomologicalComplex.mkHomFromDouble hR (by decide)
    (ModuleCat.ofHom f₁ ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom dN) hR).inv)
    (ModuleCat.ofHom f₀ ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom dN) hR (by decide)).inv)
    (by
      rw [HomologicalComplex.double_d _ hR (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact ModuleCat.hom_ext hcomm)
    (fun _ _ => by
      rw [HomologicalComplex.double_d_eq_zero₀ _ hR _ _ (by decide), Limits.comp_zero])
  let CMS := HomologicalComplex.double (ModuleCat.ofHom (dM.baseChange S)) hR
  let CNS := HomologicalComplex.double (ModuleCat.ofHom (dN.baseChange S)) hR
  let cS : CMS ⟶ CNS := HomologicalComplex.doubleMap hR (by decide)
    (ModuleCat.ofHom (f₁.baseChange S)) (ModuleCat.ofHom (f₀.baseChange S))
    (by
      refine ModuleCat.hom_ext ?_
      change (dN.baseChange S) ∘ₗ (f₁.baseChange S) = (f₀.baseChange S) ∘ₗ (dM.baseChange S)
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hcomm])
  let eM1 := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom dM) hR
  let eM0 := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom dM) hR (by decide)
  let eN1 := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom dN) hR
  let eN0 := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom dN) hR (by decide)
  let eMS1 := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (dM.baseChange S)) hR
  let eMS0 := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (dM.baseChange S)) hR (by decide)
  let eNS1 := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (dN.baseChange S)) hR
  let eNS0 := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (dN.baseChange S)) hR (by decide)
  change QuasiIso cB at hqi
  change QuasiIso cS
  rw [quasiIso_iff]
  intro i
  by_cases hi₁ : i = -1
  · subst hi₁
    have hB := (CochainComplex.moduleCat_quasiIsoAt_iff cB (-1)).mp
      ((quasiIso_iff cB).mp hqi (-1))
    rw [CochainComplex.moduleCat_quasiIsoAt_iff]
    constructor
    · intro y hy
      have hy' : dN (unbase N₁ (eNS1.hom y)) = 0 := by
        rw [← hunbase_map dN (eNS1.hom y)]
        have h0 : CNS.d (-1) 0 y = 0 := by simpa using hy
        have h1 : eNS0.hom (CNS.d (-1) 0 y) = 0 := by rw [h0, map_zero]
        have hd : eNS0.hom (CNS.d (-1) 0 y) = (dN.baseChange S) (eNS1.hom y) := by
          change (CNS.d (-1) 0 ≫ eNS0.hom) y = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eNS1, eNS0]
        rw [← hd, h1, map_zero]
      have hy_cyc : CN.d (-1) ((-1 : ℤ) + 1) (eN1.inv (unbase N₁ (eNS1.hom y))) = 0 := by
        have : CN.d (-1) 0 (eN1.inv (unbase N₁ (eNS1.hom y))) = 0 := by
          change (eN1.inv ≫ CN.d (-1) 0) (unbase N₁ (eNS1.hom y)) = 0
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eN1, hy']
        simpa using this
      obtain ⟨x, hx, b, hb⟩ := hB.1 (eN1.inv (unbase N₁ (eNS1.hom y))) hy_cyc
      have hb0 : CN.d ((-1 : ℤ) - 1) (-1) b = 0 := by
        have : Subsingleton (CN.X ((-1 : ℤ) - 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        rw [Subsingleton.elim b 0, map_zero]
      rw [hb0, eq_comm, sub_eq_zero] at hb
      have hx' : dM (eM1.hom x) = 0 := by
        have hx0 : CM.d (-1) 0 x = 0 := by simpa using hx
        have : eM0.hom (CM.d (-1) 0 x) = 0 := by rw [hx0, map_zero]
        have hd : eM0.hom (CM.d (-1) 0 x) = dM (eM1.hom x) := by
          change (CM.d (-1) 0 ≫ eM0.hom) x = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eM1, eM0]
        rwa [← hd]
      have hfx : f₁ (eM1.hom x) = unbase N₁ (eNS1.hom y) := by
        have h1 : eN1.hom (cB.f (-1) x) = eN1.hom (eN1.inv (unbase N₁ (eNS1.hom y))) :=
          congrArg (eN1.hom) hb.symm
        have h2 : eN1.hom (cB.f (-1) x) = f₁ (eM1.hom x) := by
          change (cB.f (-1) ≫ eN1.hom) x = _
          simp [cB, eM1, eN1]
        have h3 : eN1.hom (eN1.inv (unbase N₁ (eNS1.hom y))) = unbase N₁ (eNS1.hom y) := by
          change (eN1.inv ≫ eN1.hom) _ = _; simp
        rw [← h2, h1, h3]
      refine ⟨eMS1.inv ((unbase M₁).symm (eM1.hom x)), ?_, 0, ?_⟩
      · have h0 : CMS.d (-1) 0 (eMS1.inv ((unbase M₁).symm (eM1.hom x))) = 0 := by
          change (eMS1.inv ≫ CMS.d (-1) 0) _ = 0
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp only [eMS1, Category.assoc, Iso.inv_hom_id_assoc]
          have hdm : (dM.baseChange S) ((unbase M₁).symm (eM1.hom x)) = 0 := by
            apply (unbase M₀).injective
            rw [hunbase_map, LinearEquiv.apply_symm_apply, hx', map_zero]
          change eMS0.inv ((dM.baseChange S) ((unbase M₁).symm (eM1.hom x))) = 0
          rw [hdm, map_zero]
        simpa using h0
      · rw [map_zero, eq_comm, sub_eq_zero]
        apply (ModuleCat.mono_iff_injective eNS1.hom).mp inferInstance
        apply (unbase N₁).injective
        have h1 : eNS1.hom (cS.f (-1) (eMS1.inv ((unbase M₁).symm (eM1.hom x)))) =
            (f₁.baseChange S) ((unbase M₁).symm (eM1.hom x)) := by
          change (eMS1.inv ≫ cS.f (-1) ≫ eNS1.hom) _ = _
          simp [cS, eMS1, eNS1]
        rw [h1, hunbase_map, LinearEquiv.apply_symm_apply, hfx]
    · intro x hx b hb
      have hb0 : CNS.d ((-1 : ℤ) - 1) (-1) b = 0 := by
        have : Subsingleton (CNS.X ((-1 : ℤ) - 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        rw [Subsingleton.elim b 0, map_zero]
      rw [hb0] at hb
      have hx' : CM.d (-1) ((-1 : ℤ) + 1) (eM1.inv (unbase M₁ (eMS1.hom x))) = 0 := by
        have hdm : dM (unbase M₁ (eMS1.hom x)) = 0 := by
          rw [← hunbase_map dM (eMS1.hom x)]
          have h0 : CMS.d (-1) 0 x = 0 := by simpa using hx
          have h1 : eMS0.hom (CMS.d (-1) 0 x) = 0 := by rw [h0, map_zero]
          have hd : eMS0.hom (CMS.d (-1) 0 x) = (dM.baseChange S) (eMS1.hom x) := by
            change (CMS.d (-1) 0 ≫ eMS0.hom) x = _
            rw [HomologicalComplex.double_d _ hR (by decide)]
            simp [eMS1, eMS0]
          rw [← hd, h1, map_zero]
        have h0 : CM.d (-1) 0 (eM1.inv (unbase M₁ (eMS1.hom x))) = 0 := by
          change (eM1.inv ≫ CM.d (-1) 0) _ = 0
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eM1, hdm]
        simpa using h0
      have hfx : cB.f (-1) (eM1.inv (unbase M₁ (eMS1.hom x))) = CN.d ((-1 : ℤ) - 1) (-1) 0 := by
        rw [map_zero]
        change (eM1.inv ≫ cB.f (-1)) (unbase M₁ (eMS1.hom x)) = 0
        have h1 : eM1.inv ≫ cB.f (-1) = ModuleCat.ofHom f₁ ≫ eN1.inv := by
          simp [cB, eM1, eN1]
        rw [h1]
        change eN1.inv (f₁ (unbase M₁ (eMS1.hom x))) = 0
        have h2 : f₁ (unbase M₁ (eMS1.hom x)) = 0 := by
          rw [← hunbase_map f₁ (eMS1.hom x)]
          have h3 : (f₁.baseChange S) (eMS1.hom x) = eNS1.hom (cS.f (-1) x) := by
            change _ = (cS.f (-1) ≫ eNS1.hom) x
            simp [cS, eMS1, eNS1]
          rw [h3, ← hb, map_zero, map_zero]
        rw [h2, map_zero]
      obtain ⟨a, ha⟩ := hB.2 (eM1.inv (unbase M₁ (eMS1.hom x))) hx' 0 hfx.symm
      have ha0 : CM.d ((-1 : ℤ) - 1) (-1) a = 0 := by
        have : Subsingleton (CM.X ((-1 : ℤ) - 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        rw [Subsingleton.elim a 0, map_zero]
      rw [ha0] at ha
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply (ModuleCat.mono_iff_injective eMS1.hom).mp inferInstance
      apply (unbase M₁).injective
      have h1 : eM1.hom (eM1.inv (unbase M₁ (eMS1.hom x))) = 0 := by
        rw [← ha, map_zero]
      have h2 : eM1.hom (eM1.inv (unbase M₁ (eMS1.hom x))) = unbase M₁ (eMS1.hom x) := by
        change (eM1.inv ≫ eM1.hom) _ = _; simp
      rw [← h2, h1, map_zero, map_zero]
  by_cases hi₀ : i = 0
  · subst hi₀
    have hB := (CochainComplex.moduleCat_quasiIsoAt_iff cB 0).mp
      ((quasiIso_iff cB).mp hqi 0)
    rw [CochainComplex.moduleCat_quasiIsoAt_iff]
    have hidx : (0 : ℤ) - 1 = -1 := by norm_num
    constructor
    · intro y _
      have hy_cyc : CN.d 0 ((0 : ℤ) + 1) (eN0.inv (unbase N₀ (eNS0.hom y))) = 0 := by
        have : Subsingleton (CN.X ((0 : ℤ) + 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        exact Subsingleton.elim _ _
      obtain ⟨x, _, b, hb⟩ := hB.1 (eN0.inv (unbase N₀ (eNS0.hom y))) hy_cyc
      let b' : CN.X (-1) := hidx ▸ b
      have hb' : CN.d (-1) 0 b' = eN0.inv (unbase N₀ (eNS0.hom y)) - cB.f 0 x := by
        simpa [b', hidx] using hb
      let b₁ : N₁ := eN1.hom b'
      have hbd : dN b₁ = unbase N₀ (eNS0.hom y) - f₀ (eM0.hom x) := by
        have h1 := congrArg eN0.hom hb'
        have hL : eN0.hom (CN.d (-1) 0 b') = dN b₁ := by
          change (CN.d (-1) 0 ≫ eN0.hom) _ = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eN1, eN0, b₁]
        have hR1 : eN0.hom (eN0.inv (unbase N₀ (eNS0.hom y))) = unbase N₀ (eNS0.hom y) := by
          change (eN0.inv ≫ eN0.hom) _ = _; simp
        have hR2 : eN0.hom (cB.f 0 x) = f₀ (eM0.hom x) := by
          change (cB.f 0 ≫ eN0.hom) x = _
          simp [cB, eM0, eN0]
        rw [hL, map_sub, hR1, hR2] at h1
        exact h1
      refine ⟨eMS0.inv ((unbase M₀).symm (eM0.hom x)), ?_,
        hidx.symm ▸ (eNS1.inv ((unbase N₁).symm b₁)), ?_⟩
      · have : Subsingleton (CMS.X ((0 : ℤ) + 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        exact Subsingleton.elim _ _
      · have hgoal : CNS.d (-1) 0 (eNS1.inv ((unbase N₁).symm b₁)) =
            y - cS.f 0 (eMS0.inv ((unbase M₀).symm (eM0.hom x))) := by
          apply (ModuleCat.mono_iff_injective eNS0.hom).mp inferInstance
          apply (unbase N₀).injective
          have hL : eNS0.hom (CNS.d (-1) 0 (eNS1.inv ((unbase N₁).symm b₁))) =
              (dN.baseChange S) ((unbase N₁).symm b₁) := by
            change (eNS1.inv ≫ CNS.d (-1) 0 ≫ eNS0.hom) _ = _
            rw [HomologicalComplex.double_d _ hR (by decide)]
            simp [eNS1, eNS0]
          have hR2 : eNS0.hom (cS.f 0 (eMS0.inv ((unbase M₀).symm (eM0.hom x)))) =
              (f₀.baseChange S) ((unbase M₀).symm (eM0.hom x)) := by
            change (eMS0.inv ≫ cS.f 0 ≫ eNS0.hom) _ = _
            simp [cS, eMS0, eNS0]
          rw [hL, map_sub, hR2, map_sub, hunbase_map, hunbase_map,
            LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hbd]
        simpa [hidx] using hgoal
    · intro x _ b hb
      let b' : CNS.X (-1) := hidx ▸ b
      have hb' : CNS.d (-1) 0 b' = cS.f 0 x := by
        simpa [b', hidx] using hb
      let b₁ : S ⊗[B'] N₁ := eNS1.hom b'
      have hbd : dN (unbase N₁ b₁) = f₀ (unbase M₀ (eMS0.hom x)) := by
        have h1 := congrArg (fun z => unbase N₀ (eNS0.hom z)) hb'
        have hL : eNS0.hom (CNS.d (-1) 0 b') = (dN.baseChange S) b₁ := by
          change (CNS.d (-1) 0 ≫ eNS0.hom) _ = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eNS1, eNS0, b₁]
        have hR2 : eNS0.hom (cS.f 0 x) = (f₀.baseChange S) (eMS0.hom x) := by
          change (cS.f 0 ≫ eNS0.hom) x = _
          simp [cS, eMS0, eNS0]
        rw [hL, hR2, hunbase_map, hunbase_map] at h1
        exact h1
      have hx_cyc : CM.d 0 ((0 : ℤ) + 1) (eM0.inv (unbase M₀ (eMS0.hom x))) = 0 := by
        have : Subsingleton (CM.X ((0 : ℤ) + 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (HomologicalComplex.isZero_double_X _ hR _ (by omega) (by omega))
        exact Subsingleton.elim _ _
      have hfx : CN.d ((0 : ℤ) - 1) 0 (hidx.symm ▸ (eN1.inv (unbase N₁ b₁))) =
          cB.f 0 (eM0.inv (unbase M₀ (eMS0.hom x))) := by
        have hgoal : CN.d (-1) 0 (eN1.inv (unbase N₁ b₁)) =
            cB.f 0 (eM0.inv (unbase M₀ (eMS0.hom x))) := by
          apply (ModuleCat.mono_iff_injective eN0.hom).mp inferInstance
          have hL : eN0.hom (cB.f 0 (eM0.inv (unbase M₀ (eMS0.hom x)))) =
              f₀ (unbase M₀ (eMS0.hom x)) := by
            change (eM0.inv ≫ cB.f 0 ≫ eN0.hom) _ = _
            simp [cB, eM0, eN0]
          have hR2 : eN0.hom (CN.d (-1) 0 (eN1.inv (unbase N₁ b₁))) = dN (unbase N₁ b₁) := by
            change (eN1.inv ≫ CN.d (-1) 0 ≫ eN0.hom) _ = _
            rw [HomologicalComplex.double_d _ hR (by decide)]
            simp [eN1, eN0]
          rw [hL, hR2, hbd]
        simpa [hidx] using hgoal
      obtain ⟨a, ha⟩ := hB.2 (eM0.inv (unbase M₀ (eMS0.hom x))) hx_cyc
        (hidx.symm ▸ (eN1.inv (unbase N₁ b₁))) hfx
      let a' : CM.X (-1) := hidx ▸ a
      have ha' : CM.d (-1) 0 a' = eM0.inv (unbase M₀ (eMS0.hom x)) := by
        simpa [a', hidx] using ha
      let a₁ : M₁ := eM1.hom a'
      have had : dM a₁ = unbase M₀ (eMS0.hom x) := by
        have h1 := congrArg eM0.hom ha'
        have hL : eM0.hom (CM.d (-1) 0 a') = dM a₁ := by
          change (CM.d (-1) 0 ≫ eM0.hom) _ = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eM1, eM0, a₁]
        have hR2 : eM0.hom (eM0.inv (unbase M₀ (eMS0.hom x))) = unbase M₀ (eMS0.hom x) := by
          change (eM0.inv ≫ eM0.hom) _ = _; simp
        rw [hL, hR2] at h1
        exact h1
      refine ⟨hidx.symm ▸ (eMS1.inv ((unbase M₁).symm a₁)), ?_⟩
      have hgoal : CMS.d (-1) 0 (eMS1.inv ((unbase M₁).symm a₁)) = x := by
        apply (ModuleCat.mono_iff_injective eMS0.hom).mp inferInstance
        apply (unbase M₀).injective
        have hL : eMS0.hom (CMS.d (-1) 0 (eMS1.inv ((unbase M₁).symm a₁))) =
            (dM.baseChange S) ((unbase M₁).symm a₁) := by
          change (eMS1.inv ≫ CMS.d (-1) 0 ≫ eMS0.hom) _ = _
          rw [HomologicalComplex.double_d _ hR (by decide)]
          simp [eMS1, eMS0]
        rw [hL, hunbase_map, LinearEquiv.apply_symm_apply, had]
      simpa [hidx] using hgoal
  · rw [CochainComplex.moduleCat_quasiIsoAt_iff]
    have : Subsingleton (CMS.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (HomologicalComplex.isZero_double_X _ hR i hi₁ hi₀)
    have : Subsingleton (CNS.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (HomologicalComplex.isZero_double_X _ hR i hi₁ hi₀)
    exact ⟨fun y _ => ⟨0, by simp, 0, Subsingleton.elim _ _⟩,
      fun x _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

private theorem localFiniteProjectiveComparisonData
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ g : P.Ring, algebraMap P.Ring B g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap P.Ring (Localization.Away g)) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ g : Q.Ring, algebraMap Q.Ring B' g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap Q.Ring (Localization.Away g)) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    ∀ x : PrimeSpectrum B',
      ∃ f : B', f ∉ x.asIdeal ∧
        let hS : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
        let Cₚ : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom ((P.cotangentComplex.baseChange B').baseChange
              (Localization.Away f))) hS
        let Cq : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom (Q.cotangentComplex.baseChange (Localization.Away f))) hS
        let cφ : Cₚ ⟶ Cq :=
          HomologicalComplex.doubleMap hS (by decide)
            (ModuleCat.ofHom (((Algebra.Extension.Cotangent.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (ModuleCat.ofHom (((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (by
              refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
              induction x using TensorProduct.inductionOn with
              | tmul b y =>
                induction y using TensorProduct.inductionOn with
                | tmul b' z =>
                  simp [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
                    Algebra.Extension.CotangentSpace.map_cotangentComplex]
                | add y z hy hz =>
                  simp only [map_add, TensorProduct.tmul_add, hy, hz]
              | add x y hx hy => simp_all [map_add])
        (∀ i : ℤ, Module.Finite (Localization.Away f) (Cₚ.X i) ∧
          Module.Projective (Localization.Away f) (Cₚ.X i)) ∧
        (∀ i : ℤ, Module.Finite (Localization.Away f) (Cq.X i) ∧
          Module.Projective (Localization.Away f) (Cq.X i)) ∧
        (∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (Cₚ.X i)) ∧
        (∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (Cq.X i)) ∧
        QuasiIso cφ := by
  intro x
  refine ⟨1, x.isPrime.one_notMem, ?_⟩
  let S := Localization.Away (1 : B')
  let hS : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  obtain ⟨hPfin, hPproj⟩ := extension_cotangent_finite_projective P hP
  obtain ⟨hQfin, hQproj⟩ := extension_cotangent_finite_projective Q hQ
  haveI : Module.Finite B P.Cotangent := hPfin
  haveI : Module.Projective B P.Cotangent := hPproj
  haveI : Module.Finite B' Q.Cotangent := hQfin
  haveI : Module.Projective B' Q.Cotangent := hQproj
  haveI : Module.Finite P.Ring Ω[P.Ring⁄R] := inferInstance
  haveI : Module.Projective P.Ring Ω[P.Ring⁄R] := inferInstance
  haveI : Module.Finite Q.Ring Ω[Q.Ring⁄R] := inferInstance
  haveI : Module.Projective Q.Ring Ω[Q.Ring⁄R] := inferInstance
  haveI : Module.Finite B P.CotangentSpace :=
    inferInstanceAs (Module.Finite B (B ⊗[P.Ring] Ω[P.Ring⁄R]))
  haveI : Module.Projective B P.CotangentSpace :=
    inferInstanceAs (Module.Projective B (B ⊗[P.Ring] Ω[P.Ring⁄R]))
  haveI : Module.Finite B' Q.CotangentSpace :=
    inferInstanceAs (Module.Finite B' (B' ⊗[Q.Ring] Ω[Q.Ring⁄R]))
  haveI : Module.Projective B' Q.CotangentSpace :=
    inferInstanceAs (Module.Projective B' (B' ⊗[Q.Ring] Ω[Q.Ring⁄R]))
  have hfin_proj_double : ∀ {M₁ M₀ : Type u} [AddCommGroup M₁] [Module S M₁]
      [AddCommGroup M₀] [Module S M₀]
      [Module.Finite S M₁] [Module.Projective S M₁]
      [Module.Finite S M₀] [Module.Projective S M₀]
      (d : M₁ →ₗ[S] M₀) (i : ℤ),
      Module.Finite S ((HomologicalComplex.double (ModuleCat.ofHom d) hS).X i) ∧
        Module.Projective S ((HomologicalComplex.double (ModuleCat.ofHom d) hS).X i) := by
    intro M₁ M₀ _ _ _ _ _ _ _ _ d i
    by_cases h1 : i = -1
    · subst h1
      let e := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom d) hS
      exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Projective.of_equiv e.symm.toLinearEquiv⟩
    by_cases h0 : i = 0
    · subst h0
      let e := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom d) hS (by decide)
      exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Projective.of_equiv e.symm.toLinearEquiv⟩
    · have : Subsingleton ((HomologicalComplex.double (ModuleCat.ofHom d) hS).X i) :=
        ModuleCat.isZero_iff_subsingleton.mp (HomologicalComplex.isZero_double_X _ hS i h1 h0)
      exact ⟨inferInstance, inferInstance⟩
  refine ⟨fun i => hfin_proj_double _ i, fun i => hfin_proj_double _ i,
    fun i h1 h0 => HomologicalComplex.isZero_double_X _ hS i h1 h0,
    fun i h1 h0 => HomologicalComplex.isZero_double_X _ hS i h1 h0,
    ?_⟩
  have hqiB := HodgeAtoms.RelativeAffineCotangentComparison.comparisonQuasiIsomorphism
    R B B' P Q
    (awayRegularToAtPrime (algebraMap P.Ring B) P.ker
      (fun x a ha => by
        change algebraMap P.Ring B a ∈ x.asIdeal
        rw [RingHom.mem_ker.mp ha]
        exact x.asIdeal.zero_mem) hP)
    (awayRegularToAtPrime (algebraMap Q.Ring B') Q.ker
      (fun x a ha => by
        change algebraMap Q.Ring B' a ∈ x.asIdeal
        rw [RingHom.mem_ker.mp ha]
        exact x.asIdeal.zero_mem) hQ) φ
  exact quasiIso_double_baseChange_away_one
    (P.cotangentComplex.baseChange B') Q.cotangentComplex
    ((Algebra.Extension.Cotangent.map φ).liftBaseChange B')
    ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B')
    (by
      apply LinearMap.ext
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul b y =>
        simp [LinearMap.liftBaseChange_tmul, LinearMap.baseChange_tmul,
          Algebra.Extension.CotangentSpace.map_cotangentComplex]
      | add x y hx hy => simp [map_add, hx, hy])
    hS hqiB

private theorem twoTermFiniteProjectiveRoof
    {R : Type u} [CommRing R]
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) (f : A ⟶ B)
    (hA : ∀ i : ℤ, Module.Finite R (A.X i) ∧ Module.Projective R (A.X i))
    (hB : ∀ i : ℤ, Module.Finite R (B.X i) ∧ Module.Projective R (B.X i))
    (hAout : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (A.X i))
    (hBout : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (B.X i))
    (hf : QuasiIso f) :
    ∃ (T : CochainComplex (ModuleCat.{u} R) ℤ) (p : T ⟶ A) (q : T ⟶ B),
      (∀ i : ℤ, Module.Finite R (T.X i) ∧ Module.Projective R (T.X i)) ∧
      (∀ i : ℤ, i ≠ -1 → i ≠ 0 → T.X i = ModuleCat.of R PUnit) ∧
      (∀ i : ℤ, Function.Surjective (p.f i).hom) ∧
      (∀ i : ℤ, Function.Surjective (q.f i).hom) ∧
      Nonempty (∀ i : ℤ, T.HasHomology i) ∧
      Nonempty (∀ i : ℤ, A.HasHomology i) ∧
      Nonempty (∀ i : ℤ, B.HasHomology i) ∧
      (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hA' : ∀ i : ℤ, A.HasHomology i],
        QuasiIso p) ∧
      (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hB' : ∀ i : ℤ, B.HasHomology i],
        QuasiIso q) ∧
      Nonempty (Homotopy (p ≫ f) q) := by
  haveI : Module.Finite R (A.X 0) := (hA 0).1
  haveI : Module.Projective R (A.X 0) := (hA 0).2
  haveI : Module.Finite R (A.X (-1)) := (hA (-1)).1
  haveI : Module.Projective R (A.X (-1)) := (hA (-1)).2
  haveI : Module.Finite R (B.X 0) := (hB 0).1
  haveI : Module.Projective R (B.X 0) := (hB 0).2
  haveI : Module.Finite R (B.X (-1)) := (hB (-1)).1
  haveI : Module.Projective R (B.X (-1)) := (hB (-1)).2
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hne : (-1 : ℤ) ≠ 0 := by decide
  let dT : ModuleCat.of R (A.X (-1) × B.X (-1)) ⟶ ModuleCat.of R (A.X 0 × B.X (-1)) :=
    ModuleCat.ofHom (LinearMap.prodMap (A.d (-1) 0).hom LinearMap.id)
  let T : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := fun k =>
        if k = -1 then ModuleCat.of R (A.X (-1) × B.X (-1))
        else if k = 0 then ModuleCat.of R (A.X 0 × B.X (-1))
        else ModuleCat.of R PUnit
      d := fun i j =>
        if hij : i = -1 ∧ j = 0 then
          eqToHom (by simp [hij.1]) ≫ dT ≫ eqToHom (by simp [hij.2, hne.symm])
        else 0
      d_comp_d' := fun i j k _ _ => by
        by_cases h1 : i = -1 ∧ j = 0
        · have h2 : ¬(j = -1 ∧ k = 0) := by omega
          simp [h1, h2]
        · simp [h1]
      shape := fun i j hij => by
        have hnot : ¬(i = -1 ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          exact hij hRel
        simp [hnot] }
  let eT₁ : T.X (-1) ≅ ModuleCat.of R (A.X (-1) × B.X (-1)) := eqToIso (by simp [T])
  let eT₀ : T.X 0 ≅ ModuleCat.of R (A.X 0 × B.X (-1)) := eqToIso (by simp [T, hne.symm])
  have hTd : T.d (-1) 0 = eT₁.hom ≫ dT ≫ eT₀.inv := by
    simp [T, eT₁, eT₀]
  have hTout : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → T.X i = ModuleCat.of R PUnit := fun i h1 h0 => by
    simp [T, h1, h0]
  have hTsub : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Subsingleton (T.X i) := fun i h1 h0 => by
    rw [hTout i h1 h0]
    infer_instance
  have hT : ∀ i : ℤ, Module.Finite R (T.X i) ∧ Module.Projective R (T.X i) := by
    intro i
    by_cases h1 : i = -1
    · subst h1
      exact ⟨Module.Finite.equiv eT₁.symm.toLinearEquiv,
        Module.Projective.of_equiv eT₁.symm.toLinearEquiv⟩
    by_cases h0 : i = 0
    · subst h0
      exact ⟨Module.Finite.equiv eT₀.symm.toLinearEquiv,
        Module.Projective.of_equiv eT₀.symm.toLinearEquiv⟩
    · have : Subsingleton (T.X i) := hTsub i h1 h0
      exact ⟨inferInstance, inferInstance⟩
  let p : T ⟶ A :=
    { f := fun j =>
        if h1 : j = -1 then
          eqToHom (by rw [h1]) ≫ eT₁.hom ≫
            ModuleCat.ofHom (LinearMap.fst R (A.X (-1)) (B.X (-1))) ≫ eqToHom (by rw [h1])
        else if h0 : j = 0 then
          eqToHom (by rw [h0]) ≫ eT₀.hom ≫
            ModuleCat.ofHom (LinearMap.fst R (A.X 0) (B.X (-1))) ≫ eqToHom (by rw [h0])
        else 0
      comm' := fun i j hij => by
        have hji : i + 1 = j := hij
        by_cases hi1 : i = -1
        · subst hi1
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [↓reduceDIte, hne.symm, eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [hTd]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          congr 1
        · by_cases hj1 : j = -1
          · have : Subsingleton (T.X i) := hTsub i hi1 (by omega)
            exact ModuleCat.hom_ext (LinearMap.ext fun x => by
              rw [Subsingleton.elim x 0]; simp)
          · by_cases hj0 : j = 0
            · exact (hi1 (by omega)).elim
            · have : Subsingleton (A.X j) := ModuleCat.isZero_iff_subsingleton.mp (hAout j hj1 hj0)
              exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  let q : T ⟶ B :=
    { f := fun j =>
        if h1 : j = -1 then
          eqToHom (by rw [h1]) ≫ eT₁.hom ≫
            ModuleCat.ofHom ((f.f (-1)).hom.coprod LinearMap.id) ≫ eqToHom (by rw [h1])
        else if h0 : j = 0 then
          eqToHom (by rw [h0]) ≫ eT₀.hom ≫
            ModuleCat.ofHom ((f.f 0).hom.coprod (B.d (-1) 0).hom) ≫ eqToHom (by rw [h0])
        else 0
      comm' := fun i j hij => by
        have hji : i + 1 = j := hij
        by_cases hi1 : i = -1
        · subst hi1
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [↓reduceDIte, hne.symm, eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [hTd]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          congr 1
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨x, u⟩
          simp [dT, HomologicalComplex.Hom.comm_apply]
        · by_cases hj1 : j = -1
          · have : Subsingleton (T.X i) := hTsub i hi1 (by omega)
            exact ModuleCat.hom_ext (LinearMap.ext fun x => by
              rw [Subsingleton.elim x 0]; simp)
          · by_cases hj0 : j = 0
            · exact (hi1 (by omega)).elim
            · have : Subsingleton (B.X j) := ModuleCat.isZero_iff_subsingleton.mp (hBout j hj1 hj0)
              exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  let s : A ⟶ T :=
    { f := fun j =>
        if h1 : j = -1 then
          eqToHom (by rw [h1]) ≫ ModuleCat.ofHom (LinearMap.inl R (A.X (-1)) (B.X (-1))) ≫
            eT₁.inv ≫ eqToHom (by rw [h1])
        else if h0 : j = 0 then
          eqToHom (by rw [h0]) ≫ ModuleCat.ofHom (LinearMap.inl R (A.X 0) (B.X (-1))) ≫
            eT₀.inv ≫ eqToHom (by rw [h0])
        else 0
      comm' := fun i j hij => by
        have hji : i + 1 = j := hij
        by_cases hi1 : i = -1
        · subst hi1
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [↓reduceDIte, hne.symm, eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [hTd]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          apply (cancel_mono eT₀.hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          simp [dT]
        · by_cases hj1 : j = -1
          · have : Subsingleton (A.X i) := ModuleCat.isZero_iff_subsingleton.mp (hAout i hi1 (by omega))
            exact ModuleCat.hom_ext (LinearMap.ext fun x => by
              rw [Subsingleton.elim x 0]; simp)
          · by_cases hj0 : j = 0
            · exact (hi1 (by omega)).elim
            · have : Subsingleton (T.X j) := hTsub j hj1 hj0
              exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hp1 : eT₁.inv ≫ p.f (-1) = ModuleCat.ofHom (LinearMap.fst R (A.X (-1)) (B.X (-1))) := by
    simp [p]
  have hp0 : eT₀.inv ≫ p.f 0 = ModuleCat.ofHom (LinearMap.fst R (A.X 0) (B.X (-1))) := by
    simp [p, hne.symm]
  have hq1 : eT₁.inv ≫ q.f (-1) = ModuleCat.ofHom ((f.f (-1)).hom.coprod LinearMap.id) := by
    simp [q]
  have hq0 : eT₀.inv ≫ q.f 0 = ModuleCat.ofHom ((f.f 0).hom.coprod (B.d (-1) 0).hom) := by
    simp [q, hne.symm]
  have hs1 : s.f (-1) = ModuleCat.ofHom (LinearMap.inl R (A.X (-1)) (B.X (-1))) ≫ eT₁.inv := by
    simp [s]
  have hs0 : s.f 0 = ModuleCat.ofHom (LinearMap.inl R (A.X 0) (B.X (-1))) ≫ eT₀.inv := by
    simp [s, hne.symm]
  have hsp : s ≫ p = 𝟙 A := by
    apply HomologicalComplex.hom_ext
    intro j
    by_cases h1 : j = -1
    · subst h1
      change s.f (-1) ≫ p.f (-1) = 𝟙 (A.X (-1))
      rw [hs1, Category.assoc, hp1]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x; simp
    by_cases h0 : j = 0
    · subst h0
      change s.f 0 ≫ p.f 0 = 𝟙 (A.X 0)
      rw [hs0, Category.assoc, hp0]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x; simp
    · have : Subsingleton (A.X j) := ModuleCat.isZero_iff_subsingleton.mp (hAout j h1 h0)
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have hHp : Homotopy (p ≫ s) (𝟙 T) :=
    { hom := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            -(eqToHom (by rw [hi]) ≫ eT₀.hom ≫
              ModuleCat.ofHom (LinearMap.inr R (A.X (-1)) (B.X (-1)) ∘ₗ
                LinearMap.snd R (A.X 0) (B.X (-1))) ≫
              eT₁.inv ≫ eqToHom (by rw [hj]))
          else 0
        else 0
      zero := fun i j hij => by
        split_ifs with hi hj
        · exfalso; apply hij; simp [hi, hj]
        · rfl
        · rfl
      comm := fun i => by
        by_cases h1 : i = -1
        · subst h1
          rw [dNext_eq _ hRel, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
            ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
            show (-1 : ℤ) ≠ 0 by decide, Limits.comp_zero, add_zero]
          rw [hTd]
          apply (cancel_epi eT₁.inv).mp
          apply (cancel_mono eT₁.hom).mp
          rw [hs1]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero]
          rw [← Category.assoc eT₁.inv (p.f (-1)), hp1]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨x, u⟩
          simp [dT]
        by_cases h0 : i = 0
        · subst h0
          rw [prevD_eq _ hRel, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
            ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
            show (1 : ℤ) ≠ 0 by decide, Limits.comp_zero, zero_add]
          rw [hTd]
          apply (cancel_epi eT₀.inv).mp
          apply (cancel_mono eT₀.hom).mp
          rw [hs0]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero]
          rw [← Category.assoc eT₀.inv (p.f 0), hp0]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨y, u⟩
          simp [dT]
        · have : Subsingleton (T.X i) := hTsub i h1 h0
          exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hpQI : QuasiIso p := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨⟨HomologicalComplex.homologyMap s i,
      by rw [← HomologicalComplex.homologyMap_comp, hHp.homologyMap_eq i,
        HomologicalComplex.homologyMap_id],
      by rw [← HomologicalComplex.homologyMap_comp, hsp, HomologicalComplex.homologyMap_id]⟩⟩
  have hH : Homotopy (p ≫ f) q :=
    { hom := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            -(eqToHom (by rw [hi]) ≫ eT₀.hom ≫
              ModuleCat.ofHom (LinearMap.snd R (A.X 0) (B.X (-1))) ≫
              eqToHom (by rw [hj]))
          else 0
        else 0
      zero := fun i j hij => by
        split_ifs with hi hj
        · exfalso; apply hij; simp [hi, hj]
        · rfl
        · rfl
      comm := fun i => by
        by_cases h1 : i = -1
        · subst h1
          rw [dNext_eq _ hRel, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
          simp only [HomologicalComplex.comp_f, ↓reduceDIte,
            eqToHom_refl, Category.id_comp, Category.comp_id,
            show (-1 : ℤ) ≠ 0 by decide, Limits.comp_zero, add_zero]
          rw [hTd]
          apply (cancel_epi eT₁.inv).mp
          simp only [Preadditive.comp_add, Preadditive.comp_neg, Category.assoc,
            Iso.inv_hom_id_assoc]
          rw [hq1, ← Category.assoc eT₁.inv (p.f (-1)), hp1]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨x, u⟩
          simp [dT]
        by_cases h0 : i = 0
        · subst h0
          rw [prevD_eq _ hRel, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
          simp only [HomologicalComplex.comp_f, ↓reduceDIte,
            eqToHom_refl, Category.id_comp, Category.comp_id,
            show (1 : ℤ) ≠ 0 by decide, Limits.comp_zero, zero_add]
          apply (cancel_epi eT₀.inv).mp
          simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.neg_comp,
            Category.assoc, Iso.inv_hom_id_assoc]
          rw [hq0, ← Category.assoc eT₀.inv (p.f 0), hp0]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨y, u⟩
          simp
        · have : Subsingleton (B.X i) := ModuleCat.isZero_iff_subsingleton.mp (hBout i h1 h0)
          exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hpfQI : QuasiIso (p ≫ f) := quasiIso_comp p f
  have hqQI : QuasiIso q := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap, ← hH.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap (p ≫ f) i).mp (inferInstance : QuasiIsoAt (p ≫ f) i)
  have hpsur : ∀ i : ℤ, Function.Surjective (p.f i).hom := by
    intro i
    by_cases h1 : i = -1
    · subst h1
      intro x
      refine ⟨eT₁.inv (x, (0 : B.X (-1))), ?_⟩
      change (eT₁.inv ≫ p.f (-1)) (x, (0 : B.X (-1))) = x
      rw [hp1]; simp
    by_cases h0 : i = 0
    · subst h0
      intro y
      refine ⟨eT₀.inv (y, (0 : B.X (-1))), ?_⟩
      change (eT₀.inv ≫ p.f 0) (y, (0 : B.X (-1))) = y
      rw [hp0]; simp
    · intro y
      have : Subsingleton (A.X i) := ModuleCat.isZero_iff_subsingleton.mp (hAout i h1 h0)
      exact ⟨0, Subsingleton.elim _ _⟩
  have hqsur : ∀ i : ℤ, Function.Surjective (q.f i).hom := by
    intro i
    by_cases h1 : i = -1
    · subst h1
      intro u
      refine ⟨eT₁.inv ((0 : A.X (-1)), u), ?_⟩
      change (eT₁.inv ≫ q.f (-1)) ((0 : A.X (-1)), u) = u
      rw [hq1]; simp
    by_cases h0 : i = 0
    · subst h0
      intro z
      have hq0_qi := (CochainComplex.moduleCat_quasiIsoAt_iff f 0).mp
        ((quasiIso_iff f).mp hf 0)
      have hz_cyc : (B.d 0 (0 + 1)).hom z = 0 := by
        have : Subsingleton (B.X (0 + 1)) := ModuleCat.isZero_iff_subsingleton.mp (hBout (0 + 1) (by omega) (by omega))
        exact Subsingleton.elim _ _
      obtain ⟨y, _, u, hu⟩ := hq0_qi.1 z hz_cyc
      have hidx : (0 : ℤ) - 1 = -1 := by norm_num
      let u' : B.X (-1) := hidx ▸ u
      have hu' : (B.d (-1) 0).hom u' = z - (f.f 0).hom y := by
        simpa [u', hidx] using hu
      refine ⟨eT₀.inv (y, u'), ?_⟩
      change (eT₀.inv ≫ q.f 0) (y, u') = z
      rw [hq0]
      simp [hu']
    · intro z
      have : Subsingleton (B.X i) := ModuleCat.isZero_iff_subsingleton.mp (hBout i h1 h0)
      exact ⟨0, Subsingleton.elim _ _⟩
  exact ⟨T, p, q, hT, hTout, hpsur, hqsur,
    ⟨fun _ => inferInstance⟩, ⟨fun _ => inferInstance⟩, ⟨fun _ => inferInstance⟩,
    hpQI, hqQI, ⟨hH⟩⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.relative_affine_cotangent_comparison.common_finite_projective_roof"]
theorem commonFiniteProjectiveRoof
    (R B B' : Type u) [CommRing R] [CommRing B] [CommRing B']
    [Algebra R B] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [Algebra.Etale B B']
    (P : Algebra.Extension.{u} R B) (Q : Algebra.Extension.{u} R B')
    [Algebra.Smooth R P.Ring] [Algebra.Smooth R Q.Ring]
    (hP : ∀ x : PrimeSpectrum B,
      ∃ g : P.Ring, algebraMap P.Ring B g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap P.Ring (Localization.Away g)) P.ker = Ideal.ofList rs)
    (hQ : ∀ x : PrimeSpectrum B',
      ∃ g : Q.Ring, algebraMap Q.Ring B' g ∉ x.asIdeal ∧
        ∃ rs : List (Localization.Away g),
          RingTheory.Sequence.IsRegular (Localization.Away g) rs ∧
          Ideal.map (algebraMap Q.Ring (Localization.Away g)) Q.ker = Ideal.ofList rs)
    (φ : P.Hom Q) :
    ∀ x : PrimeSpectrum B',
      ∃ f : B', f ∉ x.asIdeal ∧
        let hR : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
        let Cₚ : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom ((P.cotangentComplex.baseChange B').baseChange
              (Localization.Away f))) hR
        let Cq : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ :=
          HomologicalComplex.double
            (ModuleCat.ofHom (Q.cotangentComplex.baseChange (Localization.Away f))) hR
        let cφ : Cₚ ⟶ Cq :=
          HomologicalComplex.doubleMap hR (by decide)
            (ModuleCat.ofHom (((Algebra.Extension.Cotangent.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (ModuleCat.ofHom (((Algebra.Extension.CotangentSpace.map φ).liftBaseChange B').baseChange
              (Localization.Away f)))
            (by
              refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
              induction x using TensorProduct.inductionOn with
              | tmul b y =>
                induction y using TensorProduct.inductionOn with
                | tmul b' z =>
                  simp [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
                    Algebra.Extension.CotangentSpace.map_cotangentComplex]
                | add y z hy hz =>
                  simp only [map_add, TensorProduct.tmul_add, hy, hz]
              | add x y hx hy => simp_all [map_add])
        ∃ (T : CochainComplex (ModuleCat.{u} (Localization.Away f)) ℤ)
          (p : T ⟶ Cₚ) (q : T ⟶ Cq),
          (∀ i : ℤ, Module.Finite (Localization.Away f) (T.X i) ∧
            Module.Projective (Localization.Away f) (T.X i)) ∧
          (∀ i : ℤ, i ≠ -1 → i ≠ 0 → T.X i = ModuleCat.of (Localization.Away f) PUnit) ∧
          (∀ i : ℤ, Function.Surjective (p.f i).hom) ∧
          (∀ i : ℤ, Function.Surjective (q.f i).hom) ∧
          Nonempty (∀ i : ℤ, T.HasHomology i) ∧
          Nonempty (∀ i : ℤ, Cₚ.HasHomology i) ∧
          Nonempty (∀ i : ℤ, Cq.HasHomology i) ∧
          (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hCₚ : ∀ i : ℤ, Cₚ.HasHomology i],
            QuasiIso p) ∧
          (∀ [hT : ∀ i : ℤ, T.HasHomology i] [hCq : ∀ i : ℤ, Cq.HasHomology i],
            QuasiIso q) ∧
          Nonempty (Homotopy (p ≫ cφ) q) := by
  classical
  intro x
  obtain ⟨f, hfx, hdata⟩ :=
    localFiniteProjectiveComparisonData R B B' P Q hP hQ φ x
  refine ⟨f, hfx, ?_⟩
  dsimp only at hdata ⊢
  rcases hdata with ⟨hCp, hCq, hCpout, hCqout, hqi⟩
  exact twoTermFiniteProjectiveRoof _ _ _ hCp hCq hCpout hCqout hqi

end HodgeAtoms.CommonFiniteProjectiveRoof
