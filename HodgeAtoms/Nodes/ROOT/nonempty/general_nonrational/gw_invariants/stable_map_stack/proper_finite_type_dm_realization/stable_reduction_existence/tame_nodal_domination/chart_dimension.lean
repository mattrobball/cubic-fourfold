module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamificationLocus.EtaleLocus
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep
import StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction
import StacksFrontier.RingTheory.Catenary.Formal
import StacksFrontier.RingTheory.Catenary.Localization
import StacksFrontier.RingTheory.TranscendenceDegree.FractionRing
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CodimensionOneObstruction.PrimeIdealOfTop

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- At every point of a locally Noetherian scheme carrying a simple normal crossings divisor,
the stalk of the structure sheaf is a regular local ring. -/
theorem regularStalk_of_isSncDivisor {X : Scheme.{u}} [IsLocallyNoetherian X] {S : Set X}
    (hsnc : Scheme.IsSncDivisor S) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨F, hF, -⟩ := hsnc
  obtain ⟨n, z, ⟨hspan, hdim⟩, -⟩ := hF.2 x
  have : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  refine ⟨le_antisymm ?_ ?_⟩
  · have h1 : ((Ideal.span (Set.range z)).spanFinrank : ℕ∞) ≤ (Set.range z).encard :=
      Submodule.spanFinrank_span_le_encard _
    have h2 : (Set.range z).encard ≤ n := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans_eq (by simp)
    have hle : (Ideal.span (Set.range z)).spanFinrank ≤ n := by exact_mod_cast h1.trans h2
    rw [← hspan, ← hdim]
    exact_mod_cast hle
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank _
      ((inferInstance : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).IsMaximal).ne_top)

/-- At a closed point of the special fibre of a model of a smooth relative curve over the
fraction field of a characteristic-zero DVR whose total space has regular stalks, the stalk
has Krull dimension two. -/
theorem ringKrullDim_stalk_eq_two {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK)
    (hmreg : ∀ y : M.total, IsRegularLocalRing (M.total.presheaf.stalk y))
    (x : M.total) (hxc : IsClosed ({x} : Set M.total))
    (hx : M.toBase x = IsLocalRing.closedPoint R) :
    ringKrullDim (M.total.presheaf.stalk x) = 2 := by
  classical
  have : Flat M.toBase := M.flat
  have : LocallyOfFinitePresentation M.toBase := M.locallyOfFinitePresentation
  have : LocallyOfFiniteType M.toBase := inferInstance
  have : IsLocallyNoetherian (Spec (.of R)) :=
    AlgebraicGeometry.isLocallyNoetherian_Spec.mpr (inferInstance : IsNoetherianRing R)
  have : IsLocallyNoetherian M.total := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Stacks.AlgebraicGeometry.IsNormal M.total :=
    Stacks.AlgebraicGeometry.isNormal_of_etale_of_isRegularLocalRing_stalk (𝟙 M.total) hmreg
  -- Find an integral open neighbourhood of `x`, then shrink to an affine open `V`.
  obtain ⟨W, hxW, hWint⟩ :=
    Stacks.AlgebraicGeometry.GoodNeighbourhood.exists_isIntegral_opens_of_isNormal M.total x
  obtain ⟨V, hVaff, hxV, hVW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxW
  have hVW' : V ≤ W := hVW
  let V' : W.toScheme.Opens := W.ι ⁻¹ᵁ V
  have hV'ne : Nonempty V' := ⟨⟨⟨x, hxW⟩, hxV⟩⟩
  have : IsDomain Γ(W.toScheme, V') := IsIntegral.component_integral V'
  have hV'iso : IsIso (W.ι.app V) :=
    W.ι.isIso_app V (by simpa [Scheme.Opens.opensRange_ι] using hVW')
  have : IsDomain Γ(M.total, V) :=
    (asIso (W.ι.app V)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  set S : Type u := Γ(M.total, V)
  let φHom : CommRingCat.of R ⟶ Γ(M.total, V) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V (by simp)
  let : Algebra R S := φHom.hom.toAlgebra
  -- Finite type and flatness of `R → S`.
  have hFT_app : (M.toBase.appLE ⊤ V (by simp)).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE M.toBase (isAffineOpen_top _) hVaff (by simp)
  have hFT_φ : φHom.hom.FiniteType :=
    hFT_app.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
  have : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp hFT_φ
  have hFlat_app : (M.toBase.appLE ⊤ V (by simp)).hom.Flat :=
    Flat.flat_appLE M.toBase (isAffineOpen_top _) hVaff (by simp)
  have hFlat_φ : φHom.hom.Flat :=
    (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp hFlat_app
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hFlat_φ
  -- Injectivity of `R → S`.
  have hinj : Function.Injective (algebraMap R S) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have hmem : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr0
    have hmemS : algebraMap R S r ∈ nonZeroDivisors S :=
      Module.Flat.algebraMap_mem_nonZeroDivisors (A := S) hmem
    rw [hr] at hmemS
    exact zero_notMem_nonZeroDivisors hmemS
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  -- `R` is universally catenary.
  have : IsDedekindDomain R := inferInstance
  have : IsRegularRing R := inferInstance
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  have hcat : Stacks.IsUniversallyCatenary R :=
    Stacks.Ring.isUniversallyCatenary_iff_isUniversallyCatenary.mp
      (Stacks.isUniversallyCatenary_of_isRegularLocalRing R)
  -- Prime ideals `p` in `R` and `q` in `S`, with `q` lying over `p`.
  set p : Ideal R := IsLocalRing.maximalIdeal R
  set q : Ideal S := (hVaff.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : p.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have : q.IsMaximal := hVaff.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hxc
  have hcomap : ∀ (z : M.total) (hz : z ∈ V),
      ((hVaff.primeIdealOf ⟨z, hz⟩).asIdeal).comap (algebraMap R S) = (M.toBase z).asIdeal := by
    intro z hz
    have h1 := AlgebraicGeometry.IsAffineOpen.comap_primeIdealOf_appLE (f := M.toBase)
      ⊤ (isAffineOpen_top _) V hVaff (by simp) hz
    have h2 := Stacks.AlgebraicGeometry.primeIdealOf_top_spec (.of R) (M.toBase z)
    have h3 : PrimeSpectrum.comap φHom.hom (hVaff.primeIdealOf ⟨z, hz⟩) = M.toBase z := by
      dsimp [φHom]
      rw [h1, h2]
      apply PrimeSpectrum.ext
      change Ideal.comap (Scheme.ΓSpecIso (.of R)).inv.hom
        (Ideal.comap (Scheme.ΓSpecIso (.of R)).hom.hom (M.toBase z).asIdeal) = (M.toBase z).asIdeal
      rw [Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.inv_hom_id]
      exact Ideal.comap_id _
    exact congrArg PrimeSpectrum.asIdeal h3
  have hq_over : q.comap (algebraMap R S) = p := by
    rw [hcomap x hxV, hx]
    rfl
  have : q.LiesOver p := ⟨hq_over.symm⟩
  -- Dimension formula: `q.height + trdeg_{κ(p)} κ(q) = p.height + trdeg_R S`.
  have hdimf := Stacks.height_add_trdeg_residue_eq hinj hcat p q
  -- (1) `p.height = 1`.
  have hp_height : p.height = 1 := by
    have h1 : (p.height : WithBot ℕ∞) = ringKrullDim R :=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one R] at h1
    exact WithBot.coe_injective h1
  -- (2) `trdeg_{κ(p)} κ(q) = 0`, because `κ(q)` is finite-type over the field `κ(p)`.
  have htrdeg_res :
      letI := Stacks.Ideal.ResidueField.algebraOfLiesOver p q
      Algebra.trdeg p.ResidueField q.ResidueField = 0 := by
    let := Stacks.Ideal.ResidueField.algebraOfLiesOver p q
    have hsurj : Function.Surjective (algebraMap S q.ResidueField) := by
      rw [IsScalarTower.algebraMap_eq S (S ⧸ q) q.ResidueField]
      have hloc : Function.Surjective (algebraMap (S ⧸ q) q.ResidueField) :=
        IsFractionRing.surjective_iff_isField.mpr (Ideal.Quotient.field q).toIsField
      exact hloc.comp Ideal.Quotient.mk_surjective
    have hRqFT : (algebraMap R q.ResidueField).FiniteType := by
      rw [IsScalarTower.algebraMap_eq R S q.ResidueField]
      exact (RingHom.FiniteType.of_surjective _ hsurj).comp
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    have hResFT : (algebraMap p.ResidueField q.ResidueField).FiniteType := by
      apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap R p.ResidueField)
      have hcomp : (algebraMap p.ResidueField q.ResidueField).comp (algebraMap R p.ResidueField) =
          algebraMap R q.ResidueField := by
        ext r
        exact Ideal.ResidueField.map_algebraMap p q (algebraMap R S) (Ideal.over_def q p) r
      rwa [hcomp]
    have hResFin : (algebraMap p.ResidueField q.ResidueField).Finite :=
      RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hResFT
    have : Module.Finite p.ResidueField q.ResidueField :=
      RingHom.finite_algebraMap.mp hResFin
    exact trdeg_eq_zero
  -- (3) `trdeg_R S = 1`, computed at the generic point `η` of `V`.
  have htrdeg_RS : Cardinal.toNat (Algebra.trdeg R S) = 1 := by
    let ηSpec : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
    let η : M.total := hVaff.fromSpec ηSpec
    have hηV : η ∈ V := hVaff.fromSpec_mem ηSpec
    have hη_prime : hVaff.primeIdealOf ⟨η, hηV⟩ = ηSpec :=
      hVaff.primeIdealOf_fromSpec ηSpec hηV
    have hη_base : M.toBase η = genericPoint (Spec (.of R)) := by
      apply PrimeSpectrum.ext
      have h1 := hcomap η hηV
      rw [hη_prime] at h1
      have hker : (⊥ : Ideal S).comap (algebraMap R S) = ⊥ := by
        ext r
        simp only [Ideal.mem_comap, Ideal.mem_bot, map_eq_zero_iff _ hinj]
      rw [← h1, hker]
      exact congrArg PrimeSpectrum.asIdeal
        (AlgebraicGeometry.genericPoint_eq_bot_of_affine (.of R)).symm
    have hη_range : η ∈ Set.range M.genericι := by
      rw [TauCeti.Model.range_genericι_eq_preimage_genericPoint M]
      exact hη_base
    obtain ⟨ξ, hξ⟩ := hη_range
    -- `M.total.presheaf.stalk η` is a fraction field of `S`.
    let : Algebra S (M.total.presheaf.stalk η) :=
      (M.total.presheaf.germ V η hηV).hom.toAlgebra
    have hloc_η : IsLocalization.AtPrime (M.total.presheaf.stalk η) (⊥ : Ideal S) := by
      have hloc := hVaff.isLocalization_stalk ⟨η, hηV⟩
      rw [hη_prime] at hloc
      exact hloc
    have hfrac_η : IsFractionRing S (M.total.presheaf.stalk η) := by
      change IsLocalization (nonZeroDivisors S) (M.total.presheaf.stalk η)
      convert hloc_η
      ext s
      simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    have hfield_η : IsField (M.total.presheaf.stalk η) :=
      (IsFractionRing.isDomain_iff_isField (R := S) (K := M.total.presheaf.stalk η)).mp
        inferInstance
    -- Transport across the stalk isomorphism `M.genericι.stalkMap ξ`.
    have : IsOpenImmersion M.genericι := M.isOpenImmersion_genericι
    let eStalk : M.total.presheaf.stalk η ≃+* C.presheaf.stalk ξ :=
      ((asIso (M.genericι.stalkMap ξ)).symm.trans
        (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ))).symm.commRingCatIsoToRingEquiv
    have hfield_ξ : IsField (C.presheaf.stalk ξ) :=
      eStalk.symm.toMulEquiv.isField hfield_η
    have hdim_ξ : ringKrullDim (C.presheaf.stalk ξ) = 0 :=
      ringKrullDim_eq_zero_of_isField hfield_ξ
    -- Apply smoothness of `toK : C ⟶ Spec K` at `ξ`.
    have : CharZero R := algebraRat.charZero R
    have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
    have : PerfectField K := PerfectField.ofCharZero
    have hsmooth_dim :=
      AlgebraicGeometry.Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
        toK 1 ξ
    rw [hdim_ξ, zero_add] at hsmooth_dim
    -- Let `L := ResidueField (C.presheaf.stalk ξ)` with its `K`-algebra structure from `toK`.
    let : Algebra K (C.presheaf.stalk ξ) := toK.stalkAlgebra ξ
    set L : Type u := IsLocalRing.ResidueField (C.presheaf.stalk ξ)
    have htrdeg_KL_enat : Cardinal.toENat (Algebra.trdeg K L) = 1 := by
      exact WithBot.coe_injective (by simpa using hsmooth_dim)
    have htrdeg_KL : Algebra.trdeg K L = 1 :=
      Cardinal.toENat_eq_one.mp htrdeg_KL_enat
    -- `IsLocalRing.residue` on the field `C.presheaf.stalk ξ` is an isomorphism.
    have hres_bij : Function.Bijective (IsLocalRing.residue (C.presheaf.stalk ξ)) := by
      refine ⟨?_, Ideal.Quotient.mk_surjective⟩
      rw [RingHom.injective_iff_ker_eq_bot]
      have hker : RingHom.ker (IsLocalRing.residue (C.presheaf.stalk ξ)) =
          IsLocalRing.maximalIdeal (C.presheaf.stalk ξ) :=
        Ideal.mk_ker
      rw [hker]
      let : Field (C.presheaf.stalk ξ) := hfield_ξ.toField
      exact IsLocalRing.maximalIdeal_eq_bot
    let eRes : C.presheaf.stalk ξ ≃+* L := RingEquiv.ofBijective _ hres_bij
    let eSL : M.total.presheaf.stalk η ≃+* L := eStalk.trans eRes
    let : Algebra S L := (eSL.toRingHom.comp (algebraMap S (M.total.presheaf.stalk η))).toAlgebra
    let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
    have : IsFractionRing S L :=
      IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S)
        (AlgEquiv.ofCommutes eSL fun _ => rfl)
    -- Compatibility of `R → S → L` and `R → K → L` via `M.genericι ≫ M.toBase = toK ≫ Spec(R → K)`.
    have hcompat_RL : (algebraMap S L).comp (algebraMap R S) = algebraMap R L := by
      have hgen_base : M.genericι ≫ M.toBase =
          toK ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := M.genericι_toBase
      have hstalk_eq :
          (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V (by simp) ≫
            M.total.presheaf.germ V η hηV ≫
            (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom ≫
            M.genericι.stalkMap ξ =
          CommRingCat.ofHom (algebraMap R K) ≫ (Scheme.ΓSpecIso (.of K)).inv ≫
            toK.appTop ≫ C.presheaf.germ ⊤ ξ trivial := by
        have hstep1 : M.toBase.appLE ⊤ V (by simp) ≫ M.total.presheaf.germ V η hηV =
            M.toBase.appTop ≫ M.total.presheaf.germ ⊤ η trivial := by
          change (M.toBase.app ⊤ ≫ M.total.presheaf.map (homOfLE (by simp)).op) ≫
            M.total.presheaf.germ V η hηV = _
          rw [Category.assoc, TopCat.Presheaf.germ_res]
          rfl
        have hstep2 : M.total.presheaf.germ ⊤ η trivial ≫
            (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom ≫ M.genericι.stalkMap ξ =
            M.genericι.appTop ≫ C.presheaf.germ ⊤ ξ trivial := by
          have hg : M.total.presheaf.germ ⊤ η trivial ≫
              (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom =
              M.total.presheaf.germ ⊤ (M.genericι ξ) trivial :=
            TopCat.Presheaf.germ_stalkSpecializes M.total.presheaf (U := ⊤) trivial
              (Inseparable.of_eq hξ).specializes
          rw [← Category.assoc, hg]
          exact M.genericι.germ_stalkMap ⊤ ξ trivial
        have hstep3 : M.toBase.appTop ≫ M.genericι.appTop =
            (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop ≫ toK.appTop := by
          rw [← Scheme.Hom.comp_appTop, hgen_base, Scheme.Hom.comp_appTop]
        calc (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V (by simp) ≫
              M.total.presheaf.germ V η hηV ≫
              (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom ≫ M.genericι.stalkMap ξ
            = (Scheme.ΓSpecIso (.of R)).inv ≫
              (M.toBase.appLE ⊤ V (by simp) ≫ M.total.presheaf.germ V η hηV) ≫
              (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom ≫
              M.genericι.stalkMap ξ := by simp only [Category.assoc]
          _ = (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫
              (M.total.presheaf.germ ⊤ η trivial ≫
              (M.total.presheaf.stalkCongr (Inseparable.of_eq hξ)).symm.hom ≫
              M.genericι.stalkMap ξ) := by rw [hstep1]; simp only [Category.assoc]
          _ = (Scheme.ΓSpecIso (.of R)).inv ≫ (M.toBase.appTop ≫ M.genericι.appTop) ≫
              C.presheaf.germ ⊤ ξ trivial := by rw [hstep2]; simp only [Category.assoc]
          _ = ((Scheme.ΓSpecIso (.of R)).inv ≫
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop) ≫
              toK.appTop ≫ C.presheaf.germ ⊤ ξ trivial := by rw [hstep3]; simp only [Category.assoc]
          _ = CommRingCat.ofHom (algebraMap R K) ≫ (Scheme.ΓSpecIso (.of K)).inv ≫
              toK.appTop ≫ C.presheaf.germ ⊤ ξ trivial := by
                rw [← Scheme.ΓSpecIso_inv_naturality]; simp only [Category.assoc]
      ext r
      have hr := ConcreteCategory.congr_hom hstalk_eq r
      exact congrArg (IsLocalRing.residue (C.presheaf.stalk ξ)) hr
    have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' hcompat_RL.symm
    have htrdeg_eq : Algebra.trdeg K L = Algebra.trdeg R S :=
      Stacks.Algebra.trdeg_eq_of_isFractionRing (A := R) (B := S) (K := K) (L := L)
    rw [← htrdeg_eq, htrdeg_KL, map_one]
  -- Combine into `ringKrullDim (M.total.presheaf.stalk x) = 2`.
  rw [htrdeg_res, map_zero, Nat.cast_zero, add_zero, hp_height, htrdeg_RS,
    Nat.cast_one] at hdimf
  have hq_height : q.height = 2 := by
    simpa [one_add_one_eq_two] using hdimf
  let : Algebra S (M.total.presheaf.stalk x) :=
    (M.total.presheaf.germ V x hxV).hom.toAlgebra
  have : IsLocalization.AtPrime (M.total.presheaf.stalk x) q :=
    hVaff.isLocalization_stalk ⟨x, hxV⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (M.total.presheaf.stalk x), hq_height]
  rfl

end HodgeAtoms.Stack
