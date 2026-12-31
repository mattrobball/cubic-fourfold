module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.untwisted_section_action_direct
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The untwisted hypersurface sequence `0 → 𝒪_P(-3) → 𝒪_P → i_* 𝒪_X → 0` of a cubic
hypersurface `X` in `P = Proj ℂ[x₀,…,x₅]`: the first map is multiplication by the defining
section `F` (into `𝒪_P(0)`, identified with `𝒪_P`), the second is the comorphism
`i♯ : 𝒪_P → i_* 𝒪_X` of the closed immersion. It is short exact. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.untwisted_sequence"]
theorem cubicHypersurfaceUntwistedSequence (F : R) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3) :
    let P : Scheme := Proj 𝒜
    let X : Scheme := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let μ₀ : Proj.twistingSheaf 𝒜 (0 - 3) ⟶ SheafOfModules.unit P.ringCatSheaf :=
      HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ 0 ≫
        (Proj.unitIsoTwistingSheafZero 𝒜).inv
    let iSharp : SheafOfModules.unit P.ringCatSheaf ⟶
        (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    ∃ hcomp : μ₀ ≫ iSharp = 0, (ShortComplex.mk μ₀ iSharp hcomp).ShortExact := by
  intro P X i μ₀ iSharp
  have hpiece : (fun d : ℤ => if 0 ≤ d then 𝒜 d.toNat else ⊥) = 𝒜ℤ := by
    funext d
    ext g
    split_ifs with hd
    · constructor
      · intro hg
        exact Int.toNat_of_nonneg hd ▸ standardHomogeneous_mem_integer d.toNat g hg
      · intro hg m hm
        have h := hg hm
        rw [Finsupp.weight_apply] at h ⊢
        simp only [Pi.one_apply, nsmul_one] at h ⊢
        have h' : ((m.sum fun _ c => c : ℕ) : ℤ) = d := by exact_mod_cast h
        exact Nat.cast_injective (h'.trans (Int.toNat_of_nonneg hd).symm)
    · simp only [Submodule.mem_bot]
      constructor
      · rintro rfl
        exact Submodule.zero_mem _
      · intro hg
        ext m
        change g.coeff m = 0
        by_contra hm
        have h := hg hm
        rw [Finsupp.weight_apply] at h
        simp only [Pi.one_apply, nsmul_one] at h
        have hnonneg : (0 : ℤ) ≤ m.sum (fun _ c => (c : ℤ)) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        omega
  have hshift : rMinusThreeGradedModule =
      ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).piece := by
    funext p
    rw [rMinusThreeGradedModule_apply,
      TauCeti.InternalGrading.shift_piece,
      TauCeti.InternalGrading.ofDecomposition_piece, ← hpiece]
  letI : DirectSum.Decomposition rMinusThreeGradedModule :=
    (hshift.symm ▸
      ((TauCeti.InternalGrading.ofDecomposition 𝒜ℤ).shift (-3)).isInternal).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ rMinusThreeGradedModule :=
    ⟨fun {i j a b} ha hb => by
      change a * b ∈ rMinusThreeGradedModule (i + j)
      rw [hshift] at hb ⊢
      rw [TauCeti.InternalGrading.shift_piece,
        TauCeti.InternalGrading.ofDecomposition_piece] at hb ⊢
      rw [add_assoc]
      exact SetLike.mul_mem_graded ha hb⟩
  let A := R ⧸ Ideal.span {F}
  let grading := quotientAlgebraIntegerGrading F hF hhom
  letI : DirectSum.Decomposition grading :=
    (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ grading :=
    quotientAlgebraIntegerGrading_gradedSMul F hF hhom
  let μ := multiplicationByCubicGradedModuleMap F hhom
  let hμ : LinearMap.IsHomogeneous μ.1 rMinusThreeGradedModule 𝒜ℤ 0 :=
    LinearMap.isHomogeneous_def.mpr fun n m hm => by
      have hm' := LinearMap.isHomogeneous_def.mp μ.2 n m hm
      rw [add_zero] at hm' ⊢
      split_ifs at hm' with hn
      · exact Int.toNat_of_nonneg hn ▸ standardHomogeneous_mem_integer n.toNat (μ.1 m) hm'
      · rw [Submodule.mem_bot] at hm'
        rw [hm']
        exact Submodule.zero_mem _
  let q : R →ₗ[R] A := Algebra.linearMap R A
  let hψ : LinearMap.IsHomogeneous q 𝒜ℤ grading 0 :=
    quotientAlgebraQuotientMap_isHomogeneous F hF hhom
  let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
  let μTilde := gradedModuleInducedSheafMorphism rMinusThreeGradedModule 𝒜ℤ μ.1 hμ
  let qTilde := gradedModuleInducedSheafMorphism 𝒜ℤ grading q hψ
  -- The sheafified graded sequence is short exact.
  have hsheaf : ∃ hcomp : μTilde ≫ qTilde = 0,
      (ShortComplex.mk μTilde qTilde hcomp).ShortExact := by
    let I : Ideal R := Ideal.span ({F} : Set R)
    let Q : ℤ → Submodule ℂ A := TauCeti.GradedAlgebra.quotientPiece 𝒜ℤ I
    have hQ : grading = Q := by
      funext n
      change quotientAlgebraIntegerGrading F hF hhom n =
        TauCeti.GradedAlgebra.quotientPiece 𝒜ℤ I n
      rw [← hpiece]
      simp only [quotientAlgebraIntegerGrading_apply, TauCeti.GradedAlgebra.quotientPiece_def]
      split_ifs <;> simp only [Submodule.map_bot, I]
    have hI : I.IsHomogeneous 𝒜ℤ :=
      Ideal.homogeneous_span 𝒜ℤ ({F} : Set R) (by
        rintro a ha
        rw [Set.mem_singleton_iff.mp ha]
        exact ⟨(3 : ℕ), standardHomogeneous_mem_integer 3 F hhom⟩)
    let dQ : DirectSum.Decomposition Q :=
      (TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜ℤ I hI).chooseDecomposition
    have htransport (N : ℤ → Submodule ℂ A) [dN : DirectSum.Decomposition N]
        [SetLike.GradedSMul 𝒜ℤ N] (hqN : LinearMap.IsHomogeneous q 𝒜ℤ N 0)
        (hN : N = Q) :
        let qN := gradedModuleInducedSheafMorphism 𝒜ℤ N q hqN
        ∃ hz : μTilde ≫ qN = 0, (ShortComplex.mk μTilde qN hz).ShortExact := by
      subst N
      have hd : dN = dQ := Subsingleton.elim _ _
      subst dN
      exact associated_sheaf_exact F hF hhom
    exact @htransport grading
      ((quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition)
      (quotientAlgebraIntegerGrading_gradedSMul F hF hhom) hψ hQ
  obtain ⟨α, β, hα, hβ, hcomm, hchart⟩ := quotientSheafPushforward F hF hhom
  obtain ⟨hcompq, hexactq⟩ := hsheaf
  have htr : (μTilde ≫ α) ≫ iSharp = 0 := by
    have e2 : α ≫ iSharp = qTilde ≫ β := hcomm.symm
    rw [Category.assoc μTilde α iSharp, e2, ← Category.assoc μTilde qTilde β,
      hcompq, Limits.zero_comp]
  have hexact1 : (ShortComplex.mk (μTilde ≫ α) iSharp htr).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := ShortComplex.mk μTilde qTilde hcompq)
        (S₂ := ShortComplex.mk (μTilde ≫ α) iSharp htr)
        (Iso.refl _) (@asIso _ _ _ _ α hα) (@asIso _ _ _ _ β hβ)
        (Category.id_comp _) hcomm.symm)
      hexactq
  -- The two identifications of associated sheaves of shifted regular modules with twists.
  have hE := exactSheafification
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, h18, h19, -⟩ := hE
  have hcong : ∀ {M : Type} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
      {𝓜 𝓝 : ℤ → Submodule ℂ M} (h : 𝓜 = 𝓝)
      [d₁ : DirectSum.Decomposition 𝓜] [SetLike.GradedSMul 𝒜ℤ 𝓜]
      [d₂ : DirectSum.Decomposition 𝓝] [SetLike.GradedSMul 𝒜ℤ 𝓝],
      associatedGradedModuleSheafOnProj 𝓜 = associatedGradedModuleSheafOnProj 𝓝 := by
    intro M _ _ _ _ 𝓜 𝓝 h d₁ _ d₂ _
    subst h
    have hd : d₁ = d₂ := Subsingleton.elim _ _
    subst hd
    rfl
  let N0 : TauCeti.GradedModuleCat.{0} 𝒜ℤ :=
    (TauCeti.GradedModuleCat.shiftFunctor (-(0 : ℤ))).obj
      (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)
  have hpiece0 : 𝒜ℤ = N0.grading.piece := by
    funext n
    ext r
    have h := (h17 0 n r).symm
    rw [zero_add] at h
    exact h
  have heq0 : associatedGradedModuleSheafOnProj 𝒜ℤ =
      associatedGradedModuleSheafFunctor.obj N0 :=
    @hcong R _ _ _ _ _ N0.grading.piece hpiece0 _ _
      (inferInstanceAs (DirectSum.Decomposition N0.grading.piece)) N0.gradedSMul
  let Nm3 : TauCeti.GradedModuleCat.{0} 𝒜ℤ :=
    (TauCeti.GradedModuleCat.shiftFunctor (-(-3 : ℤ))).obj
      (@TauCeti.GradedModuleCat.regular _ _ _ _ _ 𝒜ℤ _ _)
  have hpieceM3 : rMinusThreeGradedModule = Nm3.grading.piece := by
    funext n
    ext r
    have h1 : rMinusThreeGradedModule n = 𝒜ℤ (n + -3) := by
      rw [rMinusThreeGradedModule_apply]
      exact congrFun hpiece _
    rw [h1, add_comm]
    exact (h17 (-3) n r).symm
  have heqM3 : associatedGradedModuleSheafOnProj rMinusThreeGradedModule =
      associatedGradedModuleSheafFunctor.obj Nm3 :=
    @hcong R _ _ _ _ _ Nm3.grading.piece hpieceM3 _ _
      (inferInstanceAs (DirectSum.Decomposition Nm3.grading.piece)) Nm3.gradedSMul
  let θ0 : associatedGradedModuleSheafOnProj 𝒜ℤ ≅ Proj.twistingSheaf 𝒜 0 :=
    eqToIso heq0 ≪≫ @asIso _ _ _ _ (shiftToTwist 0) (h19 0)
  let θm3 : associatedGradedModuleSheafOnProj rMinusThreeGradedModule ≅
      Proj.twistingSheaf 𝒜 (0 - 3) :=
    eqToIso heqM3 ≪≫ @asIso _ _ _ _ (shiftToTwist (-3)) (h19 (-3))
  -- Pointwise formulas for the two identifications.
  have heqToHom_app : ∀ {X Y : (Proj 𝒜).Modules} (h : X = Y) (U : (Proj 𝒜).Opens)
      (s : X.val.obj (Opposite.op U)),
      (eqToHom h).val.app (Opposite.op U) s =
        cast (congrArg (fun M : (Proj 𝒜).Modules => ↥(M.val.obj (Opposite.op U))) h) s := by
    intro X Y h U s
    cases h
    rfl
  have hcast_val : ∀ {𝓜 𝓝 : ℤ → Submodule ℂ R}
      [d₁ : DirectSum.Decomposition 𝓜] [SetLike.GradedSMul 𝒜ℤ 𝓜]
      [d₂ : DirectSum.Decomposition 𝓝] [SetLike.GradedSMul 𝒜ℤ 𝓝] (h : 𝓜 = 𝓝)
      (U : (Proj 𝒜).Opens) (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj (Opposite.op U))
      (x : U)
      (hX : associatedGradedModuleSheafOnProj 𝓜 = associatedGradedModuleSheafOnProj 𝓝),
      ((cast (congrArg (fun M : (Proj 𝒜).Modules => ↥(M.val.obj (Opposite.op U))) hX) s :
        ↥((associatedGradedModuleSheafOnProj 𝓝).val.obj (Opposite.op U)))).1 x = s.1 x := by
    intro 𝓜 𝓝 d₁ _ d₂ _ h U s x hX
    subst h
    have hd : d₁ = d₂ := Subsingleton.elim _ _
    subst hd
    cases hX
    rfl
  have hθ0pt : ∀ (U : (Proj 𝒜).Opens)
      (s : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj (Opposite.op U)) (x : U),
      ((θ0.hom.val.app (Opposite.op U) s).1 x) =
        IsLocalizedModule.iso
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          (Algebra.linearMap R (Localization
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime))) (s.1 x) := by
    intro U s x
    have hcomp_app : θ0.hom.val.app (Opposite.op U) s =
        (shiftToTwist 0).val.app (Opposite.op U)
          ((eqToHom heq0).val.app (Opposite.op U) s) := rfl
    rw [hcomp_app, heqToHom_app, h18 0 U _ x]
    congr 1
    exact @hcast_val 𝒜ℤ N0.grading.piece _ _
      (inferInstanceAs (DirectSum.Decomposition N0.grading.piece)) N0.gradedSMul
      hpiece0 U s x heq0
  have hθm3pt : ∀ (U : (Proj 𝒜).Opens)
      (s : (associatedGradedModuleSheafOnProj rMinusThreeGradedModule).val.obj
        (Opposite.op U)) (x : U),
      ((θm3.hom.val.app (Opposite.op U) s).1 x) =
        IsLocalizedModule.iso
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          (Algebra.linearMap R (Localization
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime))) (s.1 x) := by
    intro U s x
    have hcomp_app : θm3.hom.val.app (Opposite.op U) s =
        (shiftToTwist (-3)).val.app (Opposite.op U)
          ((eqToHom heqM3).val.app (Opposite.op U) s) := rfl
    rw [hcomp_app, heqToHom_app, h18 (-3) U _ x]
    congr 1
    exact @hcast_val rMinusThreeGradedModule Nm3.grading.piece _ _
      (inferInstanceAs (DirectSum.Decomposition Nm3.grading.piece)) Nm3.gradedSMul
      hpieceM3 U s x heqM3
  have hiso_mk : ∀ (S : Submonoid R) (b : R) (t : R) (ht : t ∈ S),
      IsLocalizedModule.iso S (Algebra.linearMap R (Localization S))
        (LocalizedModule.mk b ⟨t, ht⟩) = Localization.mk b ⟨t, ht⟩ := by
    intro S b t ht
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_mk']
    rfl
  -- Compatibility of μTilde with the twist multiplication by F.
  have hcompat : μTilde ≫ θ0.hom =
      θm3.hom ≫ HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Proj.twistingSheaf.ext
    intro x
    have hμpt : ((μTilde.val.app (Opposite.op U) s).1 x) =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) μ.1 (s.1 x) :=
      associatedGradedModuleSheafFunctor_map_id_and_pointwise.2 _ _ μ.1 hμ _ s x
    have hz : ∀ z : LocalizedModule
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) R,
        IsLocalizedModule.iso
            (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
            (Algebra.linearMap R (Localization
              (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)))
            (LocalizedModule.map
              (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) μ.1 z) =
          Localization.mk F 1 *
            IsLocalizedModule.iso
              (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
              (Algebra.linearMap R (Localization
                (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime))) z := by
      intro z
      induction z using LocalizedModule.induction_on with
      | h b t =>
        rw [LocalizedModule.map_mk, hiso_mk, hiso_mk]
        have hψb : μ.1 b = F * b := multiplicationByCubicGradedModuleMap_apply F hhom b
        rw [hψb, Localization.mk_mul]
        simp
    have step1 : ((μTilde ≫ θ0.hom).val.app (Opposite.op U) s) =
        θ0.hom.val.app (Opposite.op U) (μTilde.val.app (Opposite.op U) s) := rfl
    have step2 : ((θm3.hom ≫ HodgeAtoms.definingSectionInducedTwistMultiplication
        ⟨F, hhom⟩ 0).val.app (Opposite.op U) s) =
        (HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ 0).val.app
          (Opposite.op U) (θm3.hom.val.app (Opposite.op U) s) := rfl
    rw [step1, hθ0pt U _ x, hμpt, hz]
    rw [step2]
    have hzda : (((HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ 0).val.app
        (Opposite.op U) (θm3.hom.val.app (Opposite.op U) s)).1 x) =
        (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U ⟨F, hhom⟩).val x *
          (θm3.hom.val.app (Opposite.op U) s).val x :=
      definingSectionInducedTwistMultiplication_zero_direct_app ⟨F, hhom⟩ U
        (θm3.hom.val.app (Opposite.op U) s) x
    rw [hzda, hθm3pt U s x, Proj.toTwistingSheaf_apply_apply]
  -- The canonical α agrees with θ0 followed by the unit identification.
  have hαEq : α = θ0.hom ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv := by
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis (Proj.isBasis_basicOpen_pos 𝒜)
    intro i t
    obtain ⟨k, m, hm, hrep, hαt⟩ := (hchart (i.2 : R) (i.1 : ℕ) i.1.2 i.2.2).2.1 t
    rw [hαt]
    apply Subtype.ext
    funext y
    obtain ⟨hden, hty⟩ := hrep y
    have hRHS : HomogeneousLocalization.val
        (((θ0.hom ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv).val.app
          (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t).1 y) =
        Localization.mk m ⟨(i.2 : R) ^ k, hden⟩ := by
      have hstep : ((θ0.hom ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv).val.app
          (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t) =
          (Proj.unitIsoTwistingSheafZero 𝒜).inv.val.app
            (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R)))
            (θ0.hom.val.app (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t) := rfl
      rw [hstep]
      have hinv : (Proj.unitIsoTwistingSheafZero 𝒜).inv.val.app
          (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R)))
          (θ0.hom.val.app (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t) =
          (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 (Proj.basicOpen 𝒜 (i.2 : R))).symm
            (θ0.hom.val.app (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t) :=
        Proj.unitIsoTwistingSheafZero_inv_app_apply _ _
      rw [hinv]
      have hsymm : HomogeneousLocalization.val
          (((Proj.sectionsLinearEquivTwistingSheafZero 𝒜 (Proj.basicOpen 𝒜 (i.2 : R))).symm
            (θ0.hom.val.app (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t)).1 y) =
          (θ0.hom.val.app (Opposite.op (Proj.basicOpen 𝒜 (i.2 : R))) t).val y :=
        Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val _ _ _
      rw [hsymm, hθ0pt _ t y, hty]
      exact hiso_mk _ _ _ _
    refine HomogeneousLocalization.val_injective _ ?_
    change HomogeneousLocalization.val
      ((ConcreteCategory.hom (Proj.awayToSection 𝒜 (i.2 : R))
        (HomogeneousLocalization.Away.mk 𝒜 i.2.2 k m hm)).1 y) = _
    rw [hRHS]
    exact Proj.val_awayToSection_mk_apply i.2.2 k m hm y
  -- Identify the first maps and transfer short exactness along θm3.
  have hident : μTilde ≫ α = θm3.hom ≫ μ₀ := by
    have e1 : μTilde ≫ α =
        μTilde ≫ (θ0.hom ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv) := by rw [hαEq]
    have e2 : μTilde ≫ (θ0.hom ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv) =
        (μTilde ≫ θ0.hom) ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv :=
      (Category.assoc μTilde θ0.hom _).symm
    have e3 : (μTilde ≫ θ0.hom) ≫ (Proj.unitIsoTwistingSheafZero 𝒜).inv =
        θm3.hom ≫ μ₀ := by
      rw [hcompat]
      exact Category.assoc θm3.hom _ _
    exact e1.trans (e2.trans e3)
  have hcomp0 : μ₀ ≫ iSharp = 0 := by
    have h0 : θm3.hom ≫ (μ₀ ≫ iSharp) = 0 := by
      rw [← Category.assoc θm3.hom μ₀ iSharp, ← hident]
      exact htr
    calc μ₀ ≫ iSharp = 𝟙 _ ≫ (μ₀ ≫ iSharp) := (Category.id_comp _).symm
      _ = (θm3.inv ≫ θm3.hom) ≫ (μ₀ ≫ iSharp) := by rw [Iso.inv_hom_id]
      _ = θm3.inv ≫ (θm3.hom ≫ (μ₀ ≫ iSharp)) := Category.assoc _ _ _
      _ = θm3.inv ≫ 0 := by rw [h0]
      _ = 0 := Limits.comp_zero
  refine ⟨hcomp0, ?_⟩
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk (μTilde ≫ α) iSharp htr)
      (S₂ := ShortComplex.mk μ₀ iSharp hcomp0)
      θm3 (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id]; exact hident.symm)
      (by exact (Category.id_comp iSharp).trans (Category.comp_id iSharp).symm))
    hexact1

end HodgeAtoms
