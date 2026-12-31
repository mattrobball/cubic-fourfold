module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import Mathlib.LinearAlgebra.Dimension.Domain

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- Over the generic point of an integral base, a finite flat restriction of a dominant morphism
of integral schemes has rank the degree of the function field extension. -/
@[blueprint "finite_flat_generic_point_rank"]
theorem finite_flat_generic_point_rank {C : Type u} [CommRing C]
    (A B : Over (Spec (CommRingCat.of C)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    (g : A ⟶ B) [IsDominant g.left]
    (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism C g.left = some e)
    (V : B.left.Opens) (hηV : genericPoint B.left ∈ V)
    (hfinite : IsFinite (g.left ∣_ V))
    (hflat : Flat (g.left ∣_ V)) :
    (g.left ∣_ V).finrank ⟨genericPoint B.left, hηV⟩ = e := by
  classical
  have hηA : g.left.base (genericPoint A.left) = genericPoint B.left :=
    Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant _
  have hpre : genericPoint A.left ∈ g.left ⁻¹ᵁ V := by
    rw [Scheme.Hom.mem_preimage]
    rwa [hηA]
  haveI : Nonempty (↑V) := ⟨⟨genericPoint B.left, hηV⟩⟩
  haveI : Nonempty (↑(g.left ⁻¹ᵁ V)) := ⟨⟨genericPoint A.left, hpre⟩⟩
  haveI : AlgebraicGeometry.IsIntegral (↑V) := isIntegral_of_isOpenImmersion V.ι
  haveI : AlgebraicGeometry.IsIntegral (↑(g.left ⁻¹ᵁ V)) :=
    isIntegral_of_isOpenImmersion (g.left ⁻¹ᵁ V).ι
  have hdenseV : Dense (V : Set B.left) := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro x
    exact closure_mono (Set.singleton_subset_iff.mpr hηV)
      (specializes_iff_mem_closure.mp (genericPoint_specializes x))
  have hdense : Dense (g.left ⁻¹ᵁ V : Set A.left) := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro x
    exact closure_mono (Set.singleton_subset_iff.mpr hpre)
      (specializes_iff_mem_closure.mp (genericPoint_specializes x))
  haveI : IsDominant V.ι := Opens.isDominant_ι hdenseV
  haveI : IsDominant (g.left ⁻¹ᵁ V).ι := Opens.isDominant_ι hdense
  haveI : IsDominant ((g.left ∣_ V) ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  haveI : IsDominant (g.left ∣_ V) :=
    IsDominant.of_comp_of_isOpenImmersion (g.left ∣_ V) V.ι
  haveI : IsFinite (g.left ∣_ V) := hfinite
  haveI : Flat (g.left ∣_ V) := hflat
  -- unpack `he`
  letI algTau : Algebra B.left.functionField A.left.functionField :=
    (g.left.functionFieldAlgHom C).toRingHom.toAlgebra
  have he' : Module.finrank B.left.functionField A.left.functionField = e := by
    by_cases h : Module.Finite B.left.functionField A.left.functionField
    · simp only [finiteFunctionFieldExtensionAlongMorphism, if_pos h] at he
      exact Option.some.inj he
    · simp only [finiteFunctionFieldExtensionAlongMorphism, if_neg h] at he
      exact absurd he (by simp)
  -- the two function-field maps agree
  have hmap : (g.left.functionFieldAlgHom C).toRingHom =
      Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left := by
    obtain ⟨U, hUaff, hηU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (⊤ : B.left.Opens))
        (x := genericPoint B.left) trivial
    haveI : Nonempty U := ⟨⟨genericPoint B.left, hηU⟩⟩
    haveI : IsFractionRing Γ(B.left, U) B.left.functionField :=
      functionField_isFractionRing_of_isAffineOpen B.left U hUaff
    have hxpre : g.left.base (genericPoint A.left) ∈ U := by
      rw [hηA]; exact hηU
    apply @IsFractionRing.ringHom_ext Γ(B.left, U) _ B.left.functionField _
      A.left.functionField _ _ _
    intro a
    have h1 : (g.left.functionFieldAlgHom C).toRingHom
        (algebraMap Γ(B.left, U) B.left.functionField a) =
        A.left.germToFunctionField (g.left ⁻¹ᵁ U) (g.left.app U a) := by
      have h := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.germToFunctionField_functionFieldMap g.left U))) a
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      have halg : (algebraMap Γ(B.left, U) B.left.functionField) a =
          (B.left.germToFunctionField U).hom a := rfl
      rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Scheme.Hom.functionFieldAlgHom_apply]
      exact h
    have h2 : Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left
        (algebraMap Γ(B.left, U) B.left.functionField a) =
        A.left.germToFunctionField (g.left ⁻¹ᵁ U) (g.left.app U a) := by
      have h := Stacks.Chow.stalkMap_germ_transport g.left (genericPoint A.left) U hηA hηU a
      have h' := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.germ_stalkMap g.left U (genericPoint A.left) hxpre))) a
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h'
      rw [show Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left
          (algebraMap Γ(B.left, U) B.left.functionField a) =
          (hηA ▸ g.left.stalkMap (genericPoint A.left)).hom
            (B.left.presheaf.germ U (genericPoint B.left) hηU a) from rfl]
      rw [h]
      exact h'
    rw [h1, h2]

  -- generic point of a nonempty open of an integral scheme
  have hgenOpens : ∀ {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (U : X.Opens) [AlgebraicGeometry.IsIntegral (↑U)]
      (hx : genericPoint X ∈ U),
      genericPoint (↑U) = ⟨genericPoint X, hx⟩ := by
    intro X _ U _ hxU
    apply IsGenericPoint.eq (genericPoint_spec (↑U))
    apply Set.eq_univ_of_forall
    intro y
    refine specializes_iff_mem_closure.mp (specializes_iff_forall_open.mpr ?_)
    intro V hVopen hyV
    have hspec : genericPoint X ⤳ y.val := genericPoint_specializes y.val
    have hmem := (specializes_iff_forall_open.mp hspec) (U.ι ''ᵁ ⟨V, hVopen⟩)
      (U.ι.isOpenEmbedding.isOpenMap V hVopen) ⟨y, hyV, rfl⟩
    obtain ⟨z, hzV, hz⟩ := hmem
    have hz' : z.val = genericPoint X := hz
    have hzz : z = ⟨genericPoint X, hxU⟩ := Subtype.ext hz'
    rwa [hzz] at hzV
  -- affine chart W ≤ V through the generic point
  obtain ⟨W, hWaff, hηW, hWV⟩ :=
    exists_isAffineOpen_mem_and_subset (U := V) (x := genericPoint B.left) hηV
  set W₀ : V.toScheme.Opens := V.ι ⁻¹ᵁ W with hW₀def
  have hηW₀ : (⟨genericPoint B.left, hηV⟩ : ↥V.toScheme) ∈ W₀ := hηW
  have hW₀aff : IsAffineOpen W₀ := by
    rw [hW₀def]
    exact hWaff.preimage_of_isOpenImmersion V.ι (by simpa using hWV)
  haveI : IsAffine (↑W₀) := hW₀aff
  haveI : Nonempty ↥W₀.toScheme := ⟨⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩⟩
  haveI : AlgebraicGeometry.IsIntegral (↑W₀) := isIntegral_of_isOpenImmersion W₀.ι
  have hgenV : genericPoint (↑V) = ⟨genericPoint B.left, hηV⟩ := hgenOpens V hηV
  have hηW₀' : genericPoint (↑V) ∈ W₀ := hgenV.symm ▸ hηW₀
  have hgenW₀ : genericPoint (↑W₀) = ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ := by
    rw [hgenOpens W₀ hηW₀']
    apply Subtype.ext
    exact hgenV

  -- pullback points above the generic points
  have e1val : ((g.left ∣_ V) ⟨genericPoint A.left, hpre⟩).val =
      genericPoint B.left :=
    (morphismRestrict_base_coe g.left V _).trans hηA
  have e1 : (g.left ∣_ V) ⟨genericPoint A.left, hpre⟩ =
      (⟨genericPoint B.left, hηV⟩ : ↥V.toScheme) :=
    Subtype.ext e1val
  have e2 : W₀.ι ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ =
      (⟨genericPoint B.left, hηV⟩ : ↥V.toScheme) := rfl
  have hcompat : (g.left ∣_ V) ⟨genericPoint A.left, hpre⟩ =
      W₀.ι ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ := e1.trans e2.symm
  obtain ⟨z₁, hz₁fst, hz₁snd⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := g.left ∣_ V) (g := W₀.ι)
    (⟨genericPoint A.left, hpre⟩ : ↥(g.left ⁻¹ᵁ V))
    (⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ : ↥W₀) hcompat
  -- affine chart of ↑W₀ given by its own sections
  set gc := W₀.toScheme.isoSpec.inv with hgcdef
  set y := W₀.toScheme.isoSpec.hom ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ with hydef
  have hy : gc y = ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ := by
    have h := congrFun (congrArg (fun f : W₀.toScheme ⟶ W₀.toScheme =>
        (f.base : W₀.toScheme → W₀.toScheme)) W₀.toScheme.isoSpec.hom_inv_id)
      (⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ : ↥W₀.toScheme)
    rw [hgcdef, hydef]
    show W₀.toScheme.isoSpec.inv.base (W₀.toScheme.isoSpec.hom.base
      (⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ : ↥W₀.toScheme)) =
      (⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ : ↥W₀.toScheme)
    simp only [Scheme.Hom.comp_base] at h
    exact h
  have hcompat₂ : (pullback.snd (g.left ∣_ V) W₀.ι) z₁ = gc y := by
    rw [hz₁snd]; exact hy.symm
  obtain ⟨z₂, hz₂fst, hz₂snd⟩ := Scheme.Pullback.exists_preimage_pullback z₁ y hcompat₂
  haveI : IsAffine (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc) :=
    isAffine_of_isAffineHom (pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc)
  -- finrank reduction to the affine chart
  have step1 : (g.left ∣_ V).finrank ⟨genericPoint B.left, hηV⟩ =
      (pullback.snd (g.left ∣_ V) W₀.ι).finrank ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ :=
    (Scheme.Hom.finrank_pullback_snd (g.left ∣_ V) W₀.ι
      ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩).symm
  have step2 : (pullback.snd (g.left ∣_ V) W₀.ι).finrank ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩ =
      (pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc).finrank y :=
    ((Scheme.Hom.finrank_pullback_snd _ _ y).trans (congrArg _ hy)).symm
  -- the chart ring map
  set F₂ := pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc with hF₂def
  set φ' : Γ(↑W₀, ⊤) ⟶ Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    (Scheme.ΓSpecIso Γ(↑W₀, ⊤)).inv ≫ F₂.appTop with hφ'def
  have hspecmap : Spec.map φ' =
      (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv ≫ F₂ := by
    rw [hφ'def]
    simp only [Spec.map_comp]
    rw [← Scheme.isoSpec_inv_naturality]
    congr 1
    simp [Scheme.isoSpec_Spec]
  haveI : IsFinite (Spec.map φ') := by
    rw [hspecmap]; infer_instance
  haveI : Flat (Spec.map φ') := by
    rw [hspecmap]; infer_instance
  have hφ'fin : φ'.hom.Finite := (IsFinite.SpecMap_iff φ').mp inferInstance
  have hφ'flat : φ'.hom.Flat := (Flat.SpecMap_iff).mp inferInstance
  have step3 : F₂.finrank y = φ'.hom.finrank y := by
    have h := congrFun (Scheme.Hom.finrank_SpecMap_eq_finrank hφ'fin hφ'flat) y
    rw [hspecmap] at h
    rwa [Scheme.Hom.finrank_comp_left_of_isIso] at h
  rw [step1, step2, step3]

  -- y is the zero prime
  haveI : IsDomain Γ(↑W₀, ⊤) := inferInstance
  have hybot : y.asIdeal = ⊥ := by
    have hgen : y = genericPoint (Spec Γ(↑W₀, ⊤)) := by
      rw [hydef, ← hgenW₀]
      exact Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant W₀.toScheme.isoSpec.hom
    rw [hgen, genericPoint_eq_bot_of_affine]
    rfl
  -- localized module transport setup
  haveI : IsIso gc := by rw [hgcdef]; infer_instance
  haveI : Nonempty ↥(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}) := ⟨z₂⟩
  haveI : AlgebraicGeometry.IsIntegral (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}) :=
    isIntegral_of_isOpenImmersion
      (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫
        pullback.fst (g.left ∣_ V) W₀.ι ≫ (g.left ⁻¹ᵁ V).ι)
  haveI : IsDomain Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    inferInstanceAs (IsDomain Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))
  have hsub : (⊥ : Ideal Γ(↑W₀, ⊤)).primeCompl = nonZeroDivisors Γ(↑W₀, ⊤) := by
    ext x
    simp [Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  haveI : IsFractionRing Γ(↑W₀, ⊤) (Localization.AtPrime (⊥ : Ideal Γ(↑W₀, ⊤))) := by
    show IsLocalization (nonZeroDivisors Γ(↑W₀, ⊤)) (Localization.AtPrime (⊥ : Ideal Γ(↑W₀, ⊤)))
    rw [← hsub]
    infer_instance

  -- φ' is injective: its Spec map is dominant between integral affines
  haveI : IsDominant (Spec.map φ') := by
    rw [hspecmap]; infer_instance
  have hcomap : Ideal.comap φ'.hom (⊥ : Ideal Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) =
      (⊥ : Ideal Γ(↑W₀, ⊤)) := by
    have h1 : (Spec.map φ') (genericPoint (Spec Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))) =
        (⊥ : PrimeSpectrum Γ(↑W₀, ⊤)) := by
      rw [Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant]
      exact genericPoint_eq_bot_of_affine _
    have h2 := congrArg PrimeSpectrum.asIdeal h1
    rw [genericPoint_eq_bot_of_affine] at h2
    exact h2
  have hφ'inj : Function.Injective φ'.hom :=
    (RingHom.injective_iff_ker_eq_bot φ'.hom).mpr hcomap
  -- localized maps
  set locφ' := IsFractionRing.lift (K := FractionRing ↥Γ(↑W₀, ⊤))
    (g := (algebraMap ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))).comp φ'.hom)
    ((IsFractionRing.injective _ _).comp hφ'inj) with hlocdef

  letI algφ' : Algebra ↥Γ(↑W₀, ⊤) ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    φ'.hom.toAlgebra
  haveI : Module.Finite ↥Γ(↑W₀, ⊤) ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    hφ'fin
  haveI : Algebra.IsIntegral ↥Γ(↑W₀, ⊤) ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    Algebra.IsIntegral.of_finite _ _
  haveI : y.asIdeal.IsPrime := y.isPrime
  have hgoal : φ'.hom.finrank y =
      Module.finrank ↥Γ(↑W₀, ⊤) ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) := by
    have hsub' : y.asIdeal.primeCompl = nonZeroDivisors ↥Γ(↑W₀, ⊤) := by
      ext x
      simp [hybot, mem_nonZeroDivisors_iff_ne_zero]
    have h1 : φ'.hom.finrank y =
        Module.finrank (Localization.AtPrime y.asIdeal)
          (LocalizedModule y.asIdeal.primeCompl
            ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) := by
      change Module.finrank (Localization.AtPrime y.asIdeal)
          (LocalizedModule y.asIdeal.primeCompl
            ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) = _
      rfl
    rw [h1]
    rw [IsLocalization.finrank_eq (Localization.AtPrime y.asIdeal)
      y.asIdeal.primeCompl (le_of_eq hsub')]
    exact IsLocalizedModule.finrank_eq y.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap _ _) (le_of_eq hsub')
  rw [hgoal]
  have htower : Module.finrank ↥Γ(↑W₀, ⊤) ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) *
        Module.finrank ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
          (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) =
      Module.finrank ↥Γ(↑W₀, ⊤)
        (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) :=
    Algebra.IsAlgebraic.finrank_mul_finrank _ _ _
  have hSs1 : Module.finrank ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) = 1 := by
    rw [IsLocalizedModule.finrank_eq (nonZeroDivisors _)
      (Algebra.linearMap _ (FractionRing _)) le_rfl]
    exact Module.finrank_self _
  rw [hSs1, mul_one] at htower
  rw [htower]
  letI : Algebra (FractionRing ↥Γ(↑W₀, ⊤))
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) :=
    locφ'.toAlgebra
  haveI : IsScalarTower ↥Γ(↑W₀, ⊤) (FractionRing ↥Γ(↑W₀, ⊤))
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply ↥Γ(↑W₀, ⊤)
        ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
        (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))]
      show (algebraMap ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
            (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))) (φ'.hom x) =
          locφ' ((algebraMap ↥Γ(↑W₀, ⊤) (FractionRing ↥Γ(↑W₀, ⊤))) x)
      rw [hlocdef, IsFractionRing.lift_algebraMap]
      rfl
  rw [← IsLocalization.finrank_eq (FractionRing ↥Γ(↑W₀, ⊤)) (nonZeroDivisors ↥Γ(↑W₀, ⊤)) le_rfl]

  -- chart isomorphisms and fraction-field identifications
  haveI : Nonempty W := ⟨⟨genericPoint B.left, hηW⟩⟩
  have himageR : (W₀.ι ≫ V.ι) ''ᵁ ⊤ = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, -, hy⟩ := hx
      rw [← hy]
      exact y.property
    · intro hx
      exact ⟨⟨⟨x, hWV hx⟩, hx⟩, trivial, rfl⟩
  set isoR : Γ(B.left, W) ≃+* ↥Γ(↑W₀, ⊤) :=
    ((eqToIso (congrArg (fun U => Γ(B.left, U)) himageR)).symm.trans
      ((W₀.ι ≫ V.ι).appIso ⊤)).commRingCatIsoToRingEquiv with hnombreRdef
  haveI : IsFractionRing Γ(B.left, W) B.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen B.left W hWaff
  set eR : B.left.functionField ≃+* FractionRing ↥Γ(↑W₀, ⊤) :=
    (IsLocalization.algEquiv (nonZeroDivisors Γ(B.left, W)) B.left.functionField
      (FractionRing Γ(B.left, W))).toRingEquiv.trans
      (IsFractionRing.ringEquivOfRingEquiv isoR) with heRdef

  set ιS : Spec Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) ⟶ A.left :=
    (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv ≫
      pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫
      pullback.fst (g.left ∣_ V) W₀.ι ≫ (g.left ⁻¹ᵁ V).ι with hιSdef
  have hιSimage : IsAffineOpen (ιS ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion ιS
  have hηAimage : genericPoint A.left ∈ ιS ''ᵁ ⊤ := by
    refine ⟨(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.hom z₂, trivial, ?_⟩
    simp [hιSdef, hz₂fst, hz₁fst]
  haveI : Nonempty (ιS ''ᵁ ⊤) := ⟨⟨genericPoint A.left, hηAimage⟩⟩
  set isoS : Γ(A.left, ιS ''ᵁ ⊤) ≃+* ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    ((ιS.appIso ⊤).trans (Scheme.ΓSpecIso _)).commRingCatIsoToRingEquiv with hisoSdef
  haveI : IsFractionRing Γ(A.left, ιS ''ᵁ ⊤) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left _ hιSimage
  set eS' : A.left.functionField ≃+* FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤) :=
    (IsLocalization.algEquiv (nonZeroDivisors Γ(A.left, ιS ''ᵁ ⊤)) A.left.functionField
      (FractionRing Γ(A.left, ιS ''ᵁ ⊤))).toRingEquiv.trans
      (IsFractionRing.ringEquivOfRingEquiv isoS) with heS'def

  have hle : ιS ''ᵁ ⊤ ≤ g.left ⁻¹ᵁ W := by
    intro x hx
    obtain ⟨z, -, hz⟩ := hx
    rw [← hz, Scheme.Hom.mem_preimage]
    have h1 : g.left.base (ιS.base z) =
        ((pullback.snd (g.left ∣_ V) W₀.ι)
          (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc
            ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z))).val.val := by
      have e1 := congrFun (congrArg (fun f : (g.left ⁻¹ᵁ V).toScheme ⟶ B.left => ⇑f.base)
        (morphismRestrict_ι g.left V))
        ((pullback.fst (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z)))
      have e2 := congrFun (congrArg (fun f : pullback (g.left ∣_ V) W₀.ι ⟶ V.toScheme => ⇑f.base)
        (Limits.pullback.condition (f := g.left ∣_ V) (g := W₀.ι))) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z))
      simp only [Scheme.Hom.comp_base, TopologicalSpace.comp_apply] at e1 e2
      calc g.left.base (ιS.base z)
          = g.left ((g.left ⁻¹ᵁ V).ι ((pullback.fst (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z)))) := rfl
        _ = ((g.left ∣_ V) ≫ V.ι) ((pullback.fst (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z))) := e1.symm
        _ = (((g.left ∣_ V) ((pullback.fst (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z))))).val := rfl
        _ = (W₀.ι ((pullback.snd (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z)))).val :=
            congrArg Subtype.val e2
        _ = (((pullback.snd (g.left ∣_ V) W₀.ι) ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc)
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z)))).val.val := rfl
    exact h1.symm ▸ ((pullback.snd (g.left ∣_ V) W₀.ι)
      (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc
        ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.inv z))).property
  have hdomgerm : ∀ a : Γ(B.left, W), Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left
      (algebraMap Γ(B.left, W) B.left.functionField a) =
      A.left.germToFunctionField (g.left ⁻¹ᵁ W) (g.left.app W a) := by
    intro a
    have hxpre : g.left.base (genericPoint A.left) ∈ W := by
      rw [hηA]; exact hηW
    have h := Stacks.Chow.stalkMap_germ_transport g.left (genericPoint A.left) W hηA hηW a
    have h' := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.germ_stalkMap g.left W (genericPoint A.left) hxpre))) a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h'
    rw [show Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left
        (algebraMap Γ(B.left, W) B.left.functionField a) =
        (hηA ▸ g.left.stalkMap (genericPoint A.left)).hom
          (B.left.presheaf.germ W (genericPoint B.left) hηW a) from rfl]
    rw [h]
    exact h'

  have hcompat : locφ'.comp eR.toRingHom =
      eS'.toRingHom.comp (Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left) := by
    apply @IsFractionRing.ringHom_ext Γ(B.left, W) _ B.left.functionField _ _ _ _ _ _
    intro a
    have e1 : eR (algebraMap Γ(B.left, W) B.left.functionField a) =
        algebraMap ↥Γ(↑W₀, ⊤) (FractionRing ↥Γ(↑W₀, ⊤)) (isoR a) := by
      simp [heRdef, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    have hL : locφ' (eR (algebraMap Γ(B.left, W) B.left.functionField a)) =
        algebraMap ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
          (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))
          (φ'.hom (isoR a)) := by
      rw [e1, hlocdef, IsFractionRing.lift_algebraMap]
      rfl
    have hR : eS' (Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left
        (algebraMap Γ(B.left, W) B.left.functionField a)) =
        algebraMap ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
          (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))
          (φ'.hom (isoR a)) := by
      rw [hdomgerm a]
      have hgerm : A.left.germToFunctionField (g.left ⁻¹ᵁ W) (g.left.app W a) =
          A.left.germToFunctionField (ιS ''ᵁ ⊤)
            (A.left.presheaf.map (homOfLE hle).op (g.left.app W a)) := by
        simp [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rw [hgerm]
      have e2 : eS' (A.left.germToFunctionField (ιS ''ᵁ ⊤)
            (A.left.presheaf.map (homOfLE hle).op (g.left.app W a))) =
          algebraMap ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)
            (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))
            (isoS (A.left.presheaf.map (homOfLE hle).op (g.left.app W a))) := by
        show eS' (algebraMap Γ(A.left, ιS ''ᵁ ⊤) A.left.functionField
            (A.left.presheaf.map (homOfLE hle).op (g.left.app W a))) = _
        simp [heS'def, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rw [e2]
      have hΓinv : (Scheme.ΓSpecIso Γ(↑W₀, ⊤)).inv =
          (W₀.toScheme.isoSpec.inv).appTop := by
        simp only [Scheme.isoSpec, CategoryTheory.asIso_inv, Scheme.Hom.inv_appTop,
          Scheme.toSpecΓ_appTop,
          CategoryTheory.IsIso.eq_inv_of_hom_inv_id (Scheme.ΓSpecIso Γ(↑W₀, ⊤)).hom_inv_id]
      haveI : IsDominant W₀.ι := by
        apply Opens.isDominant_ι
        rw [dense_iff_closure_eq]
        apply Set.eq_univ_of_forall
        intro x
        exact closure_mono (Set.singleton_subset_iff.mpr hηW₀')
          (specializes_iff_mem_closure.mp (hgenV.symm ▸ genericPoint_specializes x))
      haveI : IsDominant (pullback.snd (g.left ∣_ V) W₀.ι) := by
        refine ⟨Dense.mono (Set.singleton_subset_iff.mpr
          ⟨z₁, by rw [hz₁snd, hgenW₀]⟩) (dense_iff_closure_eq.mpr (genericPoint_spec _))⟩
      have hygen : y = genericPoint (Spec Γ(↑W₀, ⊤)) := by
        rw [hydef, ← hgenW₀]
        exact Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant _
      haveI : IsDominant F₂ := by
        refine ⟨Dense.mono (Set.singleton_subset_iff.mpr
          ⟨z₂, by rw [hz₂snd, hygen]⟩) (dense_iff_closure_eq.mpr (genericPoint_spec _))⟩
      haveI : IsDominant ιS := by
        refine ⟨Dense.mono (Set.singleton_subset_iff.mpr
          ⟨(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc).isoSpec.hom z₂, by
            simp [hιSdef, hz₂fst, hz₁fst]⟩)
          (dense_iff_closure_eq.mpr (genericPoint_spec _))⟩
      rw [(IsFractionRing.injective _ _).eq_iff]
      apply (germ_injective_of_isIntegral (X := pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc)
        (U := ⊤) (genericPoint _) (TopologicalSpace.Opens.mem_top _))
      have hΓhomLE : (Scheme.ΓSpecIso Γ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}), ⊤)).hom =
          ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ).appLE ⊤ ⊤ (le_of_eq (Scheme.Hom.preimage_top _).symm) := by
        simp only [Scheme.Hom.appLE, ← Scheme.toSpecΓ_appTop,
          show (homOfLE (le_of_eq (Scheme.Hom.preimage_top _).symm)).op = 𝟙 _ from Subsingleton.elim _ _]
        simp
      have hgL : (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u})).presheaf.germ ⊤
            (genericPoint _) (TopologicalSpace.Opens.mem_top _)).hom
          (isoS ((A.left.presheaf.map (homOfLE hle).op).hom ((g.left.app W).hom a))) =
          (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ ιS ≫ g.left).stalkMap (genericPoint _)).hom
            ((B.left.presheaf.germ W (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ ιS ≫ g.left) (genericPoint _))
              ((Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ ιS ≫ g.left)).symm ▸ hηW)).hom a) := by
        simp only [hisoSdef, ← RingEquiv.coe_toRingHom,
          CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.trans_hom,
          Scheme.Hom.appIso_hom, CommRingCat.hom_comp, RingHom.comp_apply]
        rw [← Scheme.toSpecΓ_appTop]
        show (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u})).presheaf.germ ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ⁻¹ᵁ ⊤) (genericPoint _)
            ((Scheme.Hom.mem_preimage _).mpr (TopologicalSpace.Opens.mem_top _))).hom
          (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ.app ⊤).hom _) = _
        erw [← Scheme.Hom.germ_stalkMap_apply, TopCat.Presheaf.germ_res_apply',
          ← Scheme.Hom.germ_stalkMap_apply, TopCat.Presheaf.germ_res_apply',
          ← Scheme.Hom.germ_stalkMap_apply]
        erw [← ConcreteCategory.comp_apply, ← Scheme.Hom.stalkMap_comp,
          ← ConcreteCategory.comp_apply, ← Scheme.Hom.stalkMap_comp]
        simp only [ConcreteCategory.comp_apply, Scheme.Hom.comp_apply]
        rfl
      have hΓinvLE : (Scheme.ΓSpecIso Γ(↑W₀, ⊤)).inv =
          (W₀.toScheme.isoSpec.inv).appLE ⊤ ⊤ (le_of_eq (Scheme.Hom.preimage_top _).symm) := by
        simp only [Scheme.Hom.appLE, hΓinv,
          show (homOfLE (le_of_eq (Scheme.Hom.preimage_top _).symm)).op = 𝟙 _ from Subsingleton.elim _ _]
        rw [Scheme.Hom.appTop]
        exact (CategoryTheory.Category.comp_id _).symm
      have hF₂LE : F₂.appTop = F₂.appLE ⊤ ⊤ (le_of_eq (Scheme.Hom.preimage_top _).symm) := by
        simp only [Scheme.Hom.appLE, Scheme.Hom.appTop,
          show (homOfLE (le_of_eq (Scheme.Hom.preimage_top _).symm)).op = 𝟙 _ from Subsingleton.elim _ _]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
      have hgR : (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u})).presheaf.germ ⊤
            (genericPoint _) (TopologicalSpace.Opens.mem_top _)).hom (φ'.hom (isoR a)) =
          ((F₂ ≫ gc ≫ W₀.ι ≫ V.ι).stalkMap (genericPoint _)).hom
            ((B.left.presheaf.germ W ((F₂ ≫ gc ≫ W₀.ι ≫ V.ι) (genericPoint _))
              ((Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant (F₂ ≫ gc ≫ W₀.ι ≫ V.ι)).symm ▸ hηW)).hom a) := by
        simp only [hφ'def, hnombreRdef, ← RingEquiv.coe_toRingHom,
          CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.trans_hom,
          Scheme.Hom.appIso_hom, CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hΓinvLE, hF₂LE]
        simp only [Scheme.Hom.appLE,
          show (homOfLE (le_of_eq (Scheme.Hom.preimage_top _).symm)).op = 𝟙 _ from Subsingleton.elim _ _,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
        show (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u})).presheaf.germ (F₂ ⁻¹ᵁ ⊤) (genericPoint _)
            (TopologicalSpace.Opens.mem_top (F₂ (genericPoint _)))).hom _ = _
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
        erw [← Scheme.Hom.germ_stalkMap_apply F₂]
        erw [show (Spec Γ(↑W₀, ⊤)).presheaf.germ ⊤ (F₂ (genericPoint _)) (TopologicalSpace.Opens.mem_top _) =
            (Spec Γ(↑W₀, ⊤)).presheaf.germ ((W₀.toScheme.isoSpec.inv) ⁻¹ᵁ ⊤) (F₂ (genericPoint _)) (TopologicalSpace.Opens.mem_top _) from rfl,
          ← Scheme.Hom.germ_stalkMap_apply (W₀.toScheme.isoSpec.inv), TopCat.Presheaf.germ_res_apply']
        erw [← Scheme.Hom.germ_stalkMap_apply (W₀.ι ≫ V.ι)]
        simp only [CategoryTheory.Iso.symm_hom, CategoryTheory.eqToIso.inv]
        erw [← CategoryTheory.eqToHom_map B.left.presheaf, TopCat.Presheaf.germ_res_apply']
        erw [← hgcdef, ← ConcreteCategory.comp_apply, ← Scheme.Hom.stalkMap_comp,
          ← ConcreteCategory.comp_apply, ← Scheme.Hom.stalkMap_comp]
        rfl
        exact congrArg Opposite.op himageR.symm
      have hz₂snd' : (pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc) z₂ = y := by
        simpa [hF₂def] using hz₂snd
      have hp : V.ι ((g.left ∣_ V) ((pullback.fst (g.left ∣_ V) W₀.ι)
          ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc) z₂))) =
          V.ι (W₀.ι (gc ((pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc) z₂))) := by
        rw [hz₂fst, hz₁fst, hz₂snd', hy]
        show V.ι ((g.left ∣_ V) ⟨genericPoint A.left, hpre⟩) = V.ι (W₀.ι ⟨⟨genericPoint B.left, hηV⟩, hηW₀⟩)
        erw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
        simp only [Function.comp_apply]
        show (Over.Hom.left g) (genericPoint A.left) = genericPoint B.left
        exact hηA
      haveI : IsOpenImmersion (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc) := inferInstance
      haveI : IsOpenImmersion (pullback.fst (g.left ∣_ V) W₀.ι) := inferInstance
      haveI : IrreducibleSpace (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}) := inferInstance
      have hgen3 : (pullback.fst (g.left ∣_ V) W₀.ι) z₁ = genericPoint _ := by
        rw [hz₁fst]
        apply (g.left ⁻¹ᵁ V).ι.isOpenEmbedding.injective
        rw [genericPoint_eq_of_isOpenImmersion]
        rfl
      have hgen3' := hz₁fst.symm.trans hgen3
      haveI : IsDominant ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc) ≫
          (pullback.fst (g.left ∣_ V) W₀.ι)) := by
        refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨z₂, ?_⟩)
          (dense_iff_closure_eq.mpr (genericPoint_spec _))⟩
        rw [Scheme.Hom.comp_apply, hz₂fst, hz₁fst]
        exact hz₁fst.symm.trans hgen3
      have hgen2 : (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc) (genericPoint _) = z₁ := by
        apply (pullback.fst (g.left ∣_ V) W₀.ι).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant, ← hgen3, hz₁fst]
      have hp'' : (TopCat.Hom.hom V.ι.base) ((TopCat.Hom.hom (g.left ∣_ V).base)
          ((TopCat.Hom.hom (pullback.fst (g.left ∣_ V) W₀.ι).base)
          ((TopCat.Hom.hom (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc).base) (genericPoint _)))) =
          (TopCat.Hom.hom V.ι.base) ((TopCat.Hom.hom W₀.ι.base) ((TopCat.Hom.hom gc.base)
          ((TopCat.Hom.hom (pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc).base) (genericPoint _)))) := by
        simp only [hgen2, hz₁fst, hgen3', Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant, genericPoint_eq_of_isOpenImmersion]
      rw [hgL, hgR]
      have hmorph : ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ ιS ≫ g.left) = (F₂ ≫ gc ≫ W₀.ι ≫ V.ι) := by
        simp only [hιSdef, hF₂def, ← morphismRestrict_ι, Scheme.isoSpec,
          CategoryTheory.Category.assoc, CategoryTheory.Iso.hom_inv_id, CategoryTheory.Category.id_comp]
        rw [← CategoryTheory.Category.assoc,
          show ((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ (CategoryTheory.asIso (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ).inv) = 𝟙 _ from (CategoryTheory.asIso (pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ).hom_inv_id,
          CategoryTheory.Category.id_comp]
        calc pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ pullback.fst (g.left ∣_ V) W₀.ι ≫ (g.left ∣_ V) ≫ V.ι = (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ pullback.fst (g.left ∣_ V) W₀.ι ≫ (g.left ∣_ V)) ≫ V.ι :=
            (CategoryTheory.Category.assoc _ _ _).symm
          _ = (pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ pullback.snd (g.left ∣_ V) W₀.ι ≫ W₀.ι) ≫ V.ι := by rw [Limits.pullback.condition]
          _ = ((pullback.fst (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ pullback.snd (g.left ∣_ V) W₀.ι) ≫ W₀.ι) ≫ V.ι := by rw [← CategoryTheory.Category.assoc]
          _ = (pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ gc ≫ W₀.ι) ≫ V.ι := by simp only [Limits.pullback.condition, CategoryTheory.Category.assoc]
          _ = pullback.snd (pullback.snd (g.left ∣_ V) W₀.ι) gc ≫ gc ≫ W₀.ι ≫ V.ι := by
            simp only [CategoryTheory.Category.assoc]
      have hpoint : (((pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc : Scheme.{u}).toSpecΓ ≫ ιS ≫ g.left) (genericPoint _)) =
          ((F₂ ≫ gc ≫ W₀.ι ≫ V.ι) (genericPoint _)) := by
        simp only [Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion,
          Stacks.AlgebraicGeometry.map_genericPoint_of_isDominant]
      simp only [Scheme.Hom.stalkMap_congr_hom _ _ hmorph, CommRingCat.hom_comp, RingHom.comp_apply]
      congr 1
      simp only [TopCat.Presheaf.stalkCongr_hom, ← RingHom.comp_apply, ← CommRingCat.hom_comp]
      erw [TopCat.Presheaf.germ_stalkSpecializes]
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    exact hL.trans hR.symm
  letI algBF : Algebra B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤)) :=
    eR.toRingHom.toAlgebra
  letI algBA : Algebra B.left.functionField A.left.functionField :=
    (Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left).toAlgebra
  letI algBFSs : Algebra B.left.functionField
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) :=
    (locφ'.comp eR.toRingHom).toAlgebra
  haveI : IsScalarTower B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤))
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) :=
    IsScalarTower.of_algebraMap_eq fun b => rfl
  have hcommR : ∀ b : B.left.functionField,
      eR (algebraMap B.left.functionField B.left.functionField b) =
        algebraMap B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤)) b := by
    intro b
    rfl
  haveI : Module.Free B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤)) :=
    Module.Free.of_equiv (AlgEquiv.ofCommutes eR hcommR).toLinearEquiv
  have h1fr : Module.finrank B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤)) = 1 := by
    rw [← (AlgEquiv.ofCommutes eR hcommR).toLinearEquiv.finrank_eq]
    exact Module.finrank_self _
  have htow2 : Module.finrank B.left.functionField
        (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) =
      Module.finrank (FractionRing ↥Γ(↑W₀, ⊤))
        (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) := by
    have h := Module.finrank_mul_finrank B.left.functionField (FractionRing ↥Γ(↑W₀, ⊤))
      (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤))
    rw [h1fr, one_mul] at h
    exact h.symm
  have hΦcomm : ∀ b : B.left.functionField,
      eS'.symm (algebraMap B.left.functionField
        (FractionRing ↥Γ(pullback (pullback.snd (g.left ∣_ V) W₀.ι) gc, ⊤)) b) =
        algebraMap B.left.functionField A.left.functionField b := by
    intro b
    have hcompb := congrFun (congrArg DFunLike.coe hcompat) b
    simp only [RingHom.comp_apply, RingHom.coe_coe] at hcompb
    show eS'.symm (locφ' (eR b)) = Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left b
    calc eS'.symm (locφ' (eR b)) =
        eS'.symm (eS' (Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left b)) :=
        congrArg eS'.symm hcompb
      _ = Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left b := RingEquiv.symm_apply_apply _ _
  have hmod : (Stacks.AlgebraicGeometry.dominantFunctionFieldMap g.left).toAlgebra.toModule = algTau.toModule :=
    congrArg (fun i : Algebra B.left.functionField A.left.functionField =>
      @Algebra.toModule _ _ _ _ i)
      (Algebra.algebra_ext _ _ fun b => by
        simp only [RingHom.algebraMap_toAlgebra]
        exact (congrFun (congrArg DFunLike.coe hmap) b).symm)
  rw [← htow2, (AlgEquiv.ofCommutes eS'.symm hΦcomm).toLinearEquiv.finrank_eq, hmod]
  exact he'


end HodgeAtoms
