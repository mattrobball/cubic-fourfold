module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Localization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.localization_exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.RegularLocalRing.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If `i : Z ⟶ X` is a closed immersion with complementary open `j : U ⟶ X` over `ℂ`, and every
point of `Z` has height `< n`, then `ChowGroup.restrict ℂ j` is injective on `CH_n(X)` and on
`ℚ ⊗[ℤ] CH_n(X)`. -/
lemma open_restrict_injective_of_dim_lt
    {X U Z : Scheme.{0}}
    [X.Over (Spec (CommRingCat.of ℂ))] [U.Over (Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of ℂ))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U] [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (CommRingCat.of ℂ))]
    (hij : Set.range i = (Set.range j)ᶜ) (n : ℕ)
    (hdim : topologicalKrullDim Z < (n : WithBot ℕ∞)) :
    Function.Injective (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := (n : ℤ))) ∧
      Function.Injective
        (LinearMap.lTensor ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := (n : ℤ))).toIntLinearMap) := by
  have hZ0 : ∀ z : ChowGroup Z (n : ℤ), z = 0 := by
    intro z
    obtain ⟨α, rfl⟩ := cycleClass_surjective z
    have hα0 : α = 0 := by
      apply Subtype.ext
      ext x
      by_contra hne
      have hx : x ∈ pointsOfDimension Z (n : ℤ) := mem_cyclesOfDimension_iff.mp α.2 hne
      rw [mem_pointsOfDimension] at hx
      obtain ⟨d, hd, hdn⟩ := hx
      have hdn' : d = n := Int.ofNat.inj hdn
      subst hdn'
      have hle : (Order.height x : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
        rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
        exact Order.height_le_krullDim x
      rw [hd] at hle
      exact not_lt_of_ge hle hdim
    rw [hα0, map_zero]
  have hExact := (HodgeAtoms.Chow.ChowGroup.exact_pushforward_restrict ℂ i j hij (n := (n : ℤ))).1
  have hInjInt : Function.Injective (TauCeti.AlgebraicGeometry.Chow.ChowGroup.restrict ℂ j (n := (n : ℤ))) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz⟩ := (hExact x).mp hx
    rw [hZ0 z, map_zero] at hz
    exact hz.symm
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  refine ⟨hInjInt, Module.Flat.lTensor_preserves_injective_linearMap _ hInjInt⟩

lemma hChartTrivP5_unitIso (r : Fin 6) :
    let P5_std := (standardProjectiveO1 5).1.left
    let O1 := (standardProjectiveO1 5).2.obj
    let Ur := ProjectiveSpace.U 5 ℂ r
    let gP : Γ(O1, Ur) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
        (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl
    let gP_res : Γ(O1, Ur.ι ''ᵁ ⊤) :=
      O1.presheaf.map (eqToHom (Scheme.Opens.ι_image_top Ur)).op gP
    IsIso (unitToMod ((Scheme.Modules.restrictFunctor Ur.ι).obj O1) gP_res) := by
  intro P5_std O1 Ur gP gP_res
  let cP := Proj.twistingSheaf.chartIso 1 (MvPolynomial.X r)
    (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl
  have hUr_le : ∀ (V : Ur.toScheme.Opens), Ur.ι ''ᵁ V ≤ Ur := fun _ _ ⟨y, _, hy⟩ => hy ▸ y.2
  have hTopUr : Ur.ι ''ᵁ ⊤ = Ur := Scheme.Opens.ι_image_top Ur
  let χUr := unitToMod ((Scheme.Modules.restrictFunctor Ur.ι).obj O1) gP_res
  have hAppIso : ∀ V : (Ur.toScheme.Opens)ᵒᵖ, IsIso (χUr.val.app V) := by
    intro V
    let hV : Ur.ι ''ᵁ V.unop ⟶ Ur := homOfLE (hUr_le V.unop)
    have hEqV : ∀ a : Γ(Ur.toScheme, V.unop),
        (χUr.val.app V a : O1.val.obj (op (Ur.ι ''ᵁ V.unop))) =
          cP.hom.val.app (op (Over.mk hV)) ((Ur.ι.appIso V.unop).inv a) := by
      intro a
      let b : P5_std.ringCatSheaf.obj.obj (op (Ur.ι ''ᵁ V.unop)) := (Ur.ι.appIso V.unop).inv a
      let sV : O1.val.obj (op (Ur.ι ''ᵁ V.unop)) :=
        O1.presheaf.map (homOfLE (hUr_le V.unop) ≫ eqToHom hTopUr.symm).op gP_res
      have h := unitToMod_val_app ((Scheme.Modules.restrictFunctor Ur.ι).obj O1) gP_res V.unop a
      change ((unitToMod ((Scheme.Modules.restrictFunctor Ur.ι).obj O1) gP_res).val.app V a :
          O1.val.obj (op (Ur.ι ''ᵁ V.unop))) =
        cP.hom.val.app (op (Over.mk hV)) ((Ur.ι.appIso V.unop).inv a)
      rw [h]
      change b • sV = cP.hom.val.app (op (Over.mk hV)) b
      apply Subtype.ext; funext x
      have hCI := Proj.twistingSheaf.chartIso_hom_app_apply_apply 1 (MvPolynomial.X r)
        (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl (Over.mk hV) b x
      dsimp only [cP]
      rw [hCI]
      change (b.val x).val * gP.val ⟨x.1, hUr_le V.unop x.2⟩ = _
      congr 1; dsimp only [gP]
      exact (Proj.twistingSheaf.chartGenerator_apply 1 (MvPolynomial.X r)
        (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl ⟨x.1, hUr_le V.unop x.2⟩).trans
        (Proj.twistingSheaf.chartGenerator_apply 1 (MvPolynomial.X r)
          (MvPolynomial.isHomogeneous_X ℂ r) (Over.mk hV).left hV.le x).symm
    let invV : ((Scheme.Modules.restrictFunctor Ur.ι).obj O1).val.obj V ⟶
        (SheafOfModules.unit Ur.toScheme.ringCatSheaf).val.obj V :=
      ModuleCat.ofHom (R := Ur.toScheme.ringCatSheaf.obj.obj V)
        (X := ((Scheme.Modules.restrictFunctor Ur.ι).obj O1).val.obj V)
        (Y := (SheafOfModules.unit Ur.toScheme.ringCatSheaf).val.obj V)
        { toFun := fun s => (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s)
          map_add' := fun s₁ s₂ => by
            let x₁ : O1.val.obj (op (Ur.ι ''ᵁ V.unop)) := s₁
            let x₂ : O1.val.obj (op (Ur.ι ''ᵁ V.unop)) := s₂
            change (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (x₁ + x₂)) =
              (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) x₁) +
              (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) x₂)
            erw [(cP.inv.val.app (op (Over.mk hV))).hom.map_add, map_add]
          map_smul' := fun u s => by
            let u' : Γ(Ur.toScheme, V.unop) := u
            let b : P5_std.ringCatSheaf.obj.obj (op (Ur.ι ''ᵁ V.unop)) := (Ur.ι.appIso V.unop).inv u'
            let s' : O1.val.obj (op (Ur.ι ''ᵁ V.unop)) := s
            change (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (b • s')) =
              u' * (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) s')
            erw [(cP.inv.val.app (op (Over.mk hV))).hom.map_smul b s']
            let b' : Γ(P5_std, Ur.ι ''ᵁ V.unop) := b
            let r' : Γ(P5_std, Ur.ι ''ᵁ V.unop) :=
              cP.inv.val.app (op (Over.mk hV)) s'
            change (Ur.ι.appIso V.unop).hom (b' * r') = u' * (Ur.ι.appIso V.unop).hom r'
            erw [map_mul]
            rw [show (Ur.ι.appIso V.unop).hom b' = u' from Iso.inv_hom_id_apply (Ur.ι.appIso V.unop) u'] }
    refine ⟨⟨invV, ?_, ?_⟩⟩
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro (a : Γ(Ur.toScheme, V.unop))
      change (Ur.ι.appIso V.unop).hom (cP.inv.val.app (op (Over.mk hV)) (χUr.val.app V a)) = a
      rw [hEqV a]
      have hHI := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun f => f.val.app (op (Over.mk hV))) cP.hom_inv_id)) ((Ur.ι.appIso V.unop).inv a)
      erw [hHI]
      exact Iso.inv_hom_id_apply (Ur.ι.appIso V.unop) a
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro (s : O1.val.obj (op (Ur.ι ''ᵁ V.unop)))
      let r' : P5_std.ringCatSheaf.obj.obj (op (Ur.ι ''ᵁ V.unop)) :=
        cP.inv.val.app (op (Over.mk hV)) s
      change χUr.val.app V ((Ur.ι.appIso V.unop).hom r') = s
      rw [hEqV, Iso.hom_inv_id_apply (Ur.ι.appIso V.unop) r']
      have hIH := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun f => f.val.app (op (Over.mk hV))) cP.inv_hom_id)) s
      exact hIH
  refine ⟨⟨⟨{ app := fun V => @inv _ _ _ _ (χUr.val.app V) (hAppIso V)
              naturality := fun {V₁ V₂} f => by
                have := hAppIso V₁; have := hAppIso V₂
                have hNat := χUr.val.naturality f
                symm; rw [IsIso.inv_comp_eq, ← Category.assoc]
                have h2 := congrArg (fun g => g ≫
                  (ModuleCat.restrictScalars (Ur.toScheme.ringCatSheaf.obj.map f).hom).map
                    (inv (χUr.val.app V₂))) hNat
                dsimp at h2
                rw [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.comp_id] at h2
                exact h2 }⟩,
    by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; exact @IsIso.hom_inv_id _ _ _ _ (χUr.val.app V) (hAppIso V),
    by apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; exact @IsIso.inv_hom_id _ _ _ _ (χUr.val.app V) (hAppIso V)⟩⟩

/-- Commutative algebra core: in a 2-dimensional Noetherian local domain `(A, 𝔪)` whose maximal
ideal is generated by two elements `{a, b}`, `Ideal.span {a}` is the unique height-1 prime
containing `a`, its localization at `(a)` has `Ring.ord a = 1`, and the quotient `B = A ⧸ (a)` is
a 1-dimensional local domain with maximal ideal `(b̄)` and `Ring.ord b̄ = 1`. -/
lemma two_dim_local_domain_reg_pair
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (hdim : ringKrullDim A = 2) {a b : A}
    (hgen : Ideal.span ({a, b} : Set A) = IsLocalRing.maximalIdeal A) :
    let B := A ⧸ Ideal.span ({a} : Set A)
    let π : A →+* B := Ideal.Quotient.mk (Ideal.span ({a} : Set A))
    a ≠ 0 ∧
      (Ideal.span ({a} : Set A)).IsPrime ∧
      (∀ P : PrimeSpectrum A, Order.height P = 1 → a ∈ P.asIdeal → P.asIdeal = Ideal.span ({a} : Set A)) ∧
      ∃ (_ : IsLocalRing B),
        IsLocalRing.maximalIdeal B = Ideal.span ({π b} : Set B) ∧
        Ring.ord B (π b) = 1 := by
  intro B π
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    have hmax : IsLocalRing.maximalIdeal A = Ideal.span ({b} : Set A) := by
      rw [← hgen]
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro x (rfl | rfl)
        · exact zero_mem _
        · exact Ideal.subset_span rfl
      · rintro x rfl; exact Ideal.subset_span (Or.inr rfl)
    have hneTop : (IsLocalRing.maximalIdeal A : Ideal A) ≠ ⊤ :=
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    have hht1 : (IsLocalRing.maximalIdeal A).height ≤ 1 := by
      have h1 := Ideal.height_le_spanRank_toENat (IsLocalRing.maximalIdeal A) hneTop
      refine h1.trans ?_
      rw [hmax]
      have hsr : Submodule.spanRank (Ideal.span ({b} : Set A)) ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({b} : Set A)
      exact (OrderHomClass.mono Cardinal.toENat hsr).trans (by simp)
    have hdimLe : ringKrullDim A ≤ 1 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact WithBot.coe_le_coe.mpr hht1
    rw [hdim] at hdimLe
    norm_num at hdimLe
  -- Show `B = A ⧸ (a)` is a 1-dimensional local ring with principal maximal ideal `(π b)`!
  have hSurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hNeTop : Ideal.span ({a} : Set A) ≠ ⊤ := by
    intro htop
    have ha_mem : a ∈ IsLocalRing.maximalIdeal A := by
      rw [← hgen]; exact Ideal.subset_span (Set.mem_insert a _)
    have hle : Ideal.span ({a} : Set A) ≤ IsLocalRing.maximalIdeal A :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hNeTop
  have hLocB : IsLocalRing B := IsLocalRing.of_surjective' π hSurj
  have hMaxB : IsLocalRing.maximalIdeal B = Ideal.span ({π b} : Set B) := by
    have hmap := IsLocalRing.map_maximalIdeal_of_surjective π hSurj
    rw [← hmap, ← hgen, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have hπa : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hπa]
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl)
      · exact zero_mem _
      · exact Ideal.subset_span rfl
    · rintro x rfl; exact Ideal.subset_span (Or.inr rfl)
  -- `π b` is not nilpotent because otherwise `maximalIdeal A` is the unique prime over `(a)`,
  -- forcing `height (maximalIdeal A) = height (span {a}) ≤ 1`, contradicting `ringKrullDim A = 2`!
  have hNotNilp : ¬ IsNilpotent (π b) := by
    intro ⟨k, hk⟩
    have hbk : b ^ k ∈ Ideal.span ({a} : Set A) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact hk
    have hMin : IsLocalRing.maximalIdeal A ∈ (Ideal.span ({a} : Set A)).minimalPrimes := by
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime,
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            (by rw [← hgen]; exact Ideal.subset_span (Set.mem_insert a _)))⟩,
        fun P hP hPle => ?_⟩
      have haP : a ∈ P := hP.2 (Ideal.subset_span rfl)
      have hbP : b ∈ P := hP.1.mem_of_pow_mem k (hP.2 hbk)
      rw [← hgen, Ideal.span_le]
      rintro x (rfl | rfl) <;> assumption
    have hhtEq : (Ideal.span ({a} : Set A)).height = (IsLocalRing.maximalIdeal A).height := by
      rw [Ideal.height_eq_inf_minimalPrimes]
      apply le_antisymm
      · exact iInf₂_le (IsLocalRing.maximalIdeal A) hMin
      · refine le_iInf fun P => le_iInf fun hP => ?_
        have hPeq : P = IsLocalRing.maximalIdeal A := by
          apply le_antisymm
          · exact IsLocalRing.le_maximalIdeal hP.1.1.ne_top
          · have haP : a ∈ P := hP.1.2 (Ideal.subset_span rfl)
            have hbP : b ∈ P := hP.1.1.mem_of_pow_mem k (hP.1.2 hbk)
            rw [← hgen, Ideal.span_le]
            rintro x (rfl | rfl) <;> assumption
        rw [hPeq]
    have hht1 : (IsLocalRing.maximalIdeal A).height ≤ 1 := by
      rw [← hhtEq]
      refine (Ideal.height_le_spanRank_toENat _ hNeTop).trans ?_
      have hsr : Submodule.spanRank (Ideal.span ({a} : Set A)) ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({a} : Set A)
      exact (OrderHomClass.mono Cardinal.toENat hsr).trans (by simp)
    have hdimLe : ringKrullDim A ≤ 1 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact WithBot.coe_le_coe.mpr hht1
    rw [hdim] at hdimLe
    norm_num at hdimLe
  -- Any Noetherian local ring `(B, (t))` with `t` non-nilpotent is an integral domain (a DVR)!
  have hDomB : IsDomain B := by
    have hIntZero : (⨅ n : ℕ, Ideal.span ({π b} : Set B) ^ n) = ⊥ := by
      rw [← hMaxB]
      exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal B).ne_top
    have hNoZD : ∀ x y : B, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
      intro x y hx hy hxy
      -- Write `x = u * (π b)^r` and `y = v * (π b)^s` with `u, v ∉ maximalIdeal B` (hence units)!
      have hFact : ∀ z : B, z ≠ 0 → ∃ (n : ℕ) (u : B), IsUnit u ∧ z = u * (π b) ^ n := by
        intro z hz
        have hEx : ∃ n : ℕ, z ∉ Ideal.span ({π b} : Set B) ^ n := by
          by_contra hall
          push Not at hall
          have hmem : z ∈ ⨅ n : ℕ, Ideal.span ({π b} : Set B) ^ n := Ideal.mem_iInf.mpr hall
          rw [hIntZero, Ideal.mem_bot] at hmem
          exact hz hmem
        let m := Nat.find hEx
        have hm_not : z ∉ Ideal.span ({π b} : Set B) ^ m := Nat.find_spec hEx
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, pow_zero, Ideal.one_eq_top] at hm_not
          exact hm_not trivial
        have hm_prev : z ∈ Ideal.span ({π b} : Set B) ^ (m - 1) :=
          of_not_not (Nat.find_min hEx (by omega))
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm_prev
        obtain ⟨u, hu⟩ := hm_prev
        refine ⟨m - 1, u, ?_, by rw [hu, mul_comm]⟩
        rw [← IsLocalRing.notMem_maximalIdeal, hMaxB, Ideal.mem_span_singleton]
        rintro ⟨v, rfl⟩
        apply hm_not
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hu]
        refine ⟨v, ?_⟩
        have hsucc : (m - 1) + 1 = m := by omega
        have hmPow : (π b) ^ m = (π b) ^ (m - 1) * π b :=
          calc (π b) ^ m = (π b) ^ ((m - 1) + 1) := by rw [hsucc]
            _ = (π b) ^ (m - 1) * π b := pow_succ _ _
        rw [hmPow]; ring
      obtain ⟨r, u, hu, rfl⟩ := hFact x hx
      obtain ⟨s, v, hv, rfl⟩ := hFact y hy
      have h1 : (u * v) * (π b) ^ (r + s) = 0 := by
        calc (u * v) * (π b) ^ (r + s) = (u * (π b) ^ r) * (v * (π b) ^ s) := by rw [pow_add]; ring
          _ = 0 := hxy
      have huv : IsUnit (u * v) := hu.mul hv
      obtain ⟨w, hw⟩ := huv.exists_left_inv
      have hpow0 : (π b) ^ (r + s) = 0 := by
        calc (π b) ^ (r + s) = w * ((u * v) * (π b) ^ (r + s)) := by rw [← mul_assoc, hw, one_mul]
          _ = w * 0 := by rw [h1]
          _ = 0 := mul_zero w
      exact hNotNilp ⟨r + s, hpow0⟩
    have : NoZeroDivisors B := ⟨fun {x y} hxy => by
      by_contra h
      push Not at h
      exact hNoZD x y h.1 h.2 hxy⟩
    exact NoZeroDivisors.to_isDomain B
  have hPrimeA : (Ideal.span ({a} : Set A)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hDomB
  have hUniq : ∀ P : PrimeSpectrum A, Order.height P = 1 → a ∈ P.asIdeal →
      P.asIdeal = Ideal.span ({a} : Set A) := by
    intro P hht haP
    have hle : Ideal.span ({a} : Set A) ≤ P.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haP)
    by_contra hne
    let Pa : PrimeSpectrum A := ⟨Ideal.span ({a} : Set A), hPrimeA⟩
    have hlt1 : (⊥ : PrimeSpectrum A) < Pa := by
      show (⊥ : PrimeSpectrum A).asIdeal < Pa.asIdeal
      change ⊥ < Ideal.span ({a} : Set A)
      exact bot_lt_iff_ne_bot.mpr (by simp [ha0])
    have hlt2 : Pa < P := lt_of_le_of_ne hle (fun h => hne (congrArg PrimeSpectrum.asIdeal h.symm))
    have h2le : (2 : ℕ∞) ≤ Order.height P := by
      let s : LTSeries (PrimeSpectrum A) :=
        { length := 2
          toFun := ![⊥, Pa, P]
          step := fun i => by fin_cases i <;> assumption }
      exact Order.length_le_height (p := s) le_rfl
    rw [hht] at h2le
    norm_num at h2le
  have hOrdB : Ring.ord B (π b) = 1 := by
    rw [Ring.ord, ← hMaxB, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
    exact (IsLocalRing.maximalIdeal.isMaximal B).out
  exact ⟨ha0, hPrimeA, hUniq, ⟨hLocB, hMaxB, hOrdB⟩⟩

end HodgeAtoms.IncidenceChowClass

end
