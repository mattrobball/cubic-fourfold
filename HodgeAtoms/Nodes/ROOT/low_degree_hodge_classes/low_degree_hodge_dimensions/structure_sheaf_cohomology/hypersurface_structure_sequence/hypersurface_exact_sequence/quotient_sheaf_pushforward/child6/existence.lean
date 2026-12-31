module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild3
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.chart_locally_exact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.degree_zero_localization_exact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.basic_open_section_localization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion.api
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Oka.AlgebraicGeometry.Modules.LocallyExact
import TauCeti.Algebra.Module.GradedModule.Shift
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map.api
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization.api
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import Mathlib.Topology.Sheaves.LocallySurjective
import StacksFrontier.AlgebraicGeometry.FormalGeometry.PrincipalFormalLocusTagInjectivity

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Given a regular-module identification `α` on Proj that is an isomorphism and satisfies
the stated chart condition on positive-degree standard opens, there is an isomorphism from
the associated sheaf of the graded quotient to the pushforward of the structure sheaf of the
cubic hypersurface, compatible with the quotient map: the map induced by `R → A` followed by
the isomorphism equals `α` followed by the structure map to the pushforward. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child6.existence"]
theorem quotientSheafPushforwardBetaExistence
    (F : R) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3)
    (α : associatedGradedModuleSheafOnProj 𝒜ℤ ⟶
      SheafOfModules.unit (Proj 𝒜).ringCatSheaf)
    (hα : IsIso α)
    (hαChart :
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        (∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
          ∃ s : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj
              (op (Proj.basicOpen 𝒜 f)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                s.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) s =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)) ∧
        (∀ t : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj
              (op (Proj.basicOpen 𝒜 f)),
          ∃ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                t.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) t =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)))     :
    let A := R ⧸ Ideal.span {F}
    let q : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
    let grading := quotientAlgebraIntegerGrading F hF hhom
    have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
      Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
    letI : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    letI : DirectSum.Decomposition grading :=
      (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
    letI : SetLike.GradedSMul 𝒜ℤ grading :=
      quotientAlgebraIntegerGrading_gradedSMul F hF hhom
    let qlin : R →ₗ[R] A := Algebra.linearMap R A
    let hψ : LinearMap.IsHomogeneous qlin 𝒜ℤ grading 0 :=
      quotientAlgebraQuotientMap_isHomogeneous F hF hhom
    let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
    let Atilde := associatedGradedModuleSheafOnProj grading
    let qTilde := gradedModuleInducedSheafMorphism 𝒜ℤ grading qlin hψ
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := cubicHypersurfaceInclusion F hF hhom
    let OX := SheafOfModules.unit X.ringCatSheaf
    let iPush := (Scheme.Modules.pushforward i).obj OX
    let iSharp := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    ∃ (β : Atilde ⟶ iPush),
      IsIso β ∧ qTilde ≫ β = α ≫ iSharp := by
  intro A q ℬ grading hI qlin hψ Rtilde Atilde qTilde X i OX iPush iSharp
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  letI : DirectSum.Decomposition grading :=
    (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ grading :=
    quotientAlgebraIntegerGrading_gradedSMul F hF hhom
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
  let μ := multiplicationByCubicGradedModuleMap F hhom
  have hμ : LinearMap.IsHomogeneous μ.1 rMinusThreeGradedModule 𝒜ℤ 0 :=
    LinearMap.isHomogeneous_def.mpr fun n m hm => by
      have hm' := LinearMap.isHomogeneous_def.mp μ.2 n m hm
      rw [add_zero] at hm' ⊢
      split_ifs at hm' with hn
      · exact Int.toNat_of_nonneg hn ▸ standardHomogeneous_mem_integer n.toNat (μ.1 m) hm'
      · rw [Submodule.mem_bot] at hm'
        rw [hm']
        exact Submodule.zero_mem _
  have hμapply : ∀ b : R, μ.1 b = F * b := fun b =>
    multiplicationByCubicGradedModuleMap_apply F hhom b
  let φμ := gradedModuleInducedSheafMorphism rMinusThreeGradedModule 𝒜ℤ μ.1 hμ
  let γ : Rtilde ⟶ iPush := α ≫ iSharp
  have hμinj : Function.Injective μ.1 := by
    intro a b hab
    rw [hμapply a, hμapply b] at hab
    exact mul_left_cancel₀ hF hab
  have hqlin_apply : ∀ m : R, qlin m =
      Submodule.mkQ (Ideal.span {F}) m := fun m =>
    Algebra.linearMap_apply R A m
  have hμexact : Function.Exact μ.1 qlin := by
    intro m
    constructor
    · intro hm
      have hmem : m ∈ Ideal.span {F} := by
        rw [hqlin_apply] at hm
        exact (Submodule.Quotient.mk_eq_zero (Ideal.span {F})).mp hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨a, ?_⟩
      rw [hμapply a]
      exact ha.symm
    · rintro ⟨a, rfl⟩
      rw [hqlin_apply, hμapply a]
      exact (Submodule.Quotient.mk_eq_zero (Ideal.span {F})).mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self F))
  have hqsurj : Function.Surjective qlin := by
    intro a
    obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨m, hm⟩
  obtain ⟨hφmono, hqloc⟩ := toSheafShortExactChartLocallyExact
    rMinusThreeGradedModule 𝒜ℤ grading μ.1 hμ qlin hψ hμinj hμexact hqsurj
  have hγbasic : ∀ (a : R) (d : ℕ) (hd : 0 < d) (ha : a ∈ 𝒜 d),
      Function.Surjective (γ.app (Proj.basicOpen 𝒜 a)) ∧
        (∀ s : Γ(Rtilde, Proj.basicOpen 𝒜 a), γ.app (Proj.basicOpen 𝒜 a) s = 0 →
          ∃ t : Γ(associatedGradedModuleSheafOnProj rMinusThreeGradedModule,
              Proj.basicOpen 𝒜 a), φμ.app (Proj.basicOpen 𝒜 a) t = s) ∧
        ∀ t : Γ(associatedGradedModuleSheafOnProj rMinusThreeGradedModule,
            Proj.basicOpen 𝒜 a),
          γ.app (Proj.basicOpen 𝒜 a) (φμ.app (Proj.basicOpen 𝒜 a) t) = 0 := by
    intro a d hd ha
    have hqa : q a ∈ ℬ d :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) ha
    obtain ⟨e, he⟩ := cubicHypersurfaceInclusion_awayToSection_appLE F hF hhom a hd ha
    have htrans : ∀ w : X.presheaf.obj (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 a)),
        X.presheaf.map (eqToHom e).op
          (X.presheaf.map (homOfLE e.ge).op w) = w := by
      intro w
      rw [← CategoryTheory.Functor.map_comp_apply]
      have hmorph : (homOfLE e.ge).op ≫ (eqToHom e).op =
          𝟙 (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 a)) := Subsingleton.elim _ _
      rw [hmorph, CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
    have htrans2 : ∀ w : X.presheaf.obj (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 a)),
        X.presheaf.map (eqToHom e).op
          (X.presheaf.map (eqToHom e.symm).op w) = w := by
      intro w
      rw [← CategoryTheory.Functor.map_comp_apply]
      have hmorph : (eqToHom e.symm).op ≫ (eqToHom e).op =
          𝟙 (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 a)) := Subsingleton.elim _ _
      rw [hmorph, CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
    have htrans3 : ∀ w : X.presheaf.obj (op (Proj.basicOpen ℬ (q a))),
        X.presheaf.map (eqToHom e.symm).op
          (X.presheaf.map (eqToHom e).op w) = w := by
      intro w
      have hmorph : (eqToHom e).op ≫ (eqToHom e.symm).op =
          𝟙 (op (Proj.basicOpen ℬ (q a))) := Subsingleton.elim _ _
      have h2 : X.presheaf.map ((eqToHom e).op ≫ (eqToHom e.symm).op) =
          𝟙 (X.presheaf.obj (op (Proj.basicOpen ℬ (q a)))) := by
        rw [hmorph]
        exact CategoryTheory.Functor.map_id _ _
      exact (CategoryTheory.Functor.map_comp_apply X.presheaf (eqToHom e).op
        (eqToHom e.symm).op w).symm.trans
        ((CategoryTheory.ConcreteCategory.congr_hom h2 w).trans
          (CategoryTheory.ConcreteCategory.id_apply w))
    have hiSharp : ∀ z, iSharp.val.app (op (Proj.basicOpen 𝒜 a)) z =
        (i.app (Proj.basicOpen 𝒜 a)).hom z := fun z =>
      SheafOfModules.unitToPushforwardObjUnit_val_app_apply _ z
    have hγAway : ∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d))
        (sR : Γ(Rtilde, Proj.basicOpen 𝒜 a)),
        α.val.app (op (Proj.basicOpen 𝒜 a)) sR =
          (Proj.basicOpenIsoAway 𝒜 a ha hd).hom (Away.mk 𝒜 ha k m hm) →
        γ.val.app (op (Proj.basicOpen 𝒜 a)) sR =
          X.presheaf.map (eqToHom e).op
            ((Proj.basicOpenIsoAway ℬ (q a) hqa hd).hom
              (Away.mk ℬ hqa k (q m)
                (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm))) := by
      intro k m hm sR hsα
      have happ := he k m hm
      show iSharp.val.app (op (Proj.basicOpen 𝒜 a))
          (α.val.app (op (Proj.basicOpen 𝒜 a)) sR) = _
      rw [hsα]
      exact (hiSharp _).trans ((htrans _).symm.trans
        (congrArg (X.presheaf.map (eqToHom e).op) happ))
    have hgen : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] [Module ℂ Y]
        [IsScalarTower ℂ R Y] (𝓨 : ℤ → Submodule ℂ Y) [DirectSum.Decomposition 𝓨]
        [SetLike.GradedSMul 𝒜ℤ 𝓨] (k : ℕ) (m : Y), m ∈ 𝓨 (k • (d : ℤ)) →
        LocalizedModule.mk m ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ ∈
          associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓨
            ⟨(d : ℤ), by exact_mod_cast hd⟩
            ⟨a, standardHomogeneous_mem_integer d a ha⟩ := by
      intro Y _ _ _ _ 𝓨 _ _ k m hm
      rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff]
      let : Module (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a Y) :=
        @Module.compHom (Localization (Submonoid.powers a))
          (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a Y)
          inferInstance inferInstance
          (LocalizedModule.moduleOfIsLocalization
            (S := Submonoid.powers a) (M := Y)
            (T := Localization (Submonoid.powers a)))
          inferInstance
          (algebraMap (HomogeneousLocalization.Away 𝒜ℤ a)
            (Localization (Submonoid.powers a)))
      exact Submodule.subset_span
        ⟨k, m, hm, SetLike.pow_mem_graded k (standardHomogeneous_mem_integer d a ha), rfl⟩
    have hmk_p : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] [Module ℂ Y]
        [IsScalarTower ℂ R Y] (u v : Y) (k l : ℕ),
        LocalizedModule.mk u ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ =
          LocalizedModule.mk v ⟨a ^ l, (Submonoid.mem_powers_iff _ _).2 ⟨l, rfl⟩⟩ →
        ∀ (y : Proj 𝒜) (hy : y ∈ Proj.basicOpen 𝒜 a),
          LocalizedModule.mk u
            (⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) k⟩ :
              ↥(@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)) =
            LocalizedModule.mk v
              (⟨a ^ l, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) l⟩ :
                ↥(@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)) := by
      intro Y _ _ _ _ u v k l hEq y hy
      rw [LocalizedModule.mk_eq] at hEq ⊢
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := hEq
      refine ⟨⟨a ^ n, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) n⟩, ?_⟩
      simpa only [Submonoid.smul_def] using hn
    refine ⟨?_, ?_, ?_⟩
    · -- surjectivity on the basic open
      intro w
      set w' := X.presheaf.map (eqToHom e.symm).op w with hw'_def
      obtain ⟨k, a', ha', hk⟩ := HomogeneousLocalization.Away.mk_surjective ℬ hqa
        ((Proj.basicOpenIsoAway ℬ (q a) hqa hd).inv w')
      have hw' : (Proj.basicOpenIsoAway ℬ (q a) hqa hd).hom
          (Away.mk ℬ hqa k a' ha') = w' := by
        rw [hk]
        exact CategoryTheory.Iso.inv_hom_id_apply
          (Proj.basicOpenIsoAway ℬ (q a) hqa hd) w'
      obtain ⟨m, hm, hma⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).mp ha'
      obtain ⟨sR, -, hsRα⟩ := (hαChart a d hd ha).1 k m hm
      refine ⟨sR, ?_⟩
      have hmk : Away.mk ℬ hqa k a' ha' =
          Away.mk ℬ hqa k (q m)
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm) := by
        congr 1
        show a' = (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})) m
        simp only [Ideal.Quotient.mkₐ_eq_mk]
        exact hma.symm
      show γ.val.app (op (Proj.basicOpen 𝒜 a)) sR = w
      rw [hγAway k m hm sR hsRα, ← hmk, hw']
      exact htrans2 w
    · -- exactness in the middle on the basic open
      intro s hs0
      obtain ⟨k, m, hm, hspt, hsα⟩ := (hαChart a d hd ha).2 s
      have hs0' : γ.val.app (op (Proj.basicOpen 𝒜 a)) s = 0 := hs0
      have hmap0 : X.presheaf.map (eqToHom e).op
          ((Proj.basicOpenIsoAway ℬ (q a) hqa hd).hom
            (Away.mk ℬ hqa k (q m)
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜
                (Ideal.span {F}) hm))) = 0 :=
        (hγAway k m hm s hsα).symm.trans hs0'
      have hAway0 : (Proj.basicOpenIsoAway ℬ (q a) hqa hd).hom
          (Away.mk ℬ hqa k (q m)
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜
              (Ideal.span {F}) hm)) = 0 := by
        have h := congrArg (X.presheaf.map (eqToHom e.symm).op) hmap0
        exact (htrans3 _).symm.trans (h.trans (map_zero _))
      have hmk0 : Away.mk ℬ hqa k (q m)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm) = 0 := by
        have h := congrArg ((Proj.basicOpenIsoAway ℬ (q a) hqa hd).inv) hAway0
        simpa using h
      obtain ⟨l, hl⟩ := (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff ℬ hqa k (q m)
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm)).mp hmk0
      have hq0 : q (a ^ l * m) = 0 := by
        rw [map_mul, map_pow]
        exact hl
      have hydeg : LocalizedModule.mk m
            ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ ∈
          associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝒜ℤ
            ⟨(d : ℤ), by exact_mod_cast hd⟩
            ⟨a, standardHomogeneous_mem_integer d a ha⟩ :=
        hgen 𝒜ℤ k m (by simpa using standardHomogeneous_mem_integer (k • d) m hm)
      have esmul : ∀ r x : R, r • qlin x = qlin (r * x) := by
        intro r x
        simp only [hqlin_apply, Submodule.mkQ_apply]
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      have hmap0' : LocalizedModule.map (Submonoid.powers a) qlin
          (LocalizedModule.mk m
            ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩) = 0 := by
        rw [LocalizedModule.map_mk,
          ← LocalizedModule.zero_mk (S := Submonoid.powers a)
            (⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ :
              Submonoid.powers a),
          LocalizedModule.mk_eq]
        refine ⟨⟨a ^ l, (Submonoid.mem_powers_iff _ _).2 ⟨l, rfl⟩⟩, ?_⟩
        simp only [Submonoid.smul_def, smul_smul, smul_zero]
        rw [esmul, hqlin_apply]
        refine (Submodule.Quotient.mk_eq_zero (Ideal.span {F})).mpr ?_
        have hmem : a ^ l * m ∈ Ideal.span {F} :=
          (Submodule.Quotient.mk_eq_zero (Ideal.span {F})).mp hq0
        rw [show a ^ l * a ^ k * m = a ^ k * (a ^ l * m) by ring]
        exact Ideal.mul_mem_left _ _ hmem
      obtain ⟨x0, hx0deg, hx0⟩ := (degreeZeroLocalizationExact
        rMinusThreeGradedModule 𝒜ℤ grading μ.1 hμ qlin hψ hμexact hqsurj
        a d ha hd).2.2.1 _ hydeg hmap0'
      obtain ⟨K, m1, hm1, hxeq⟩ := (degreeZeroLocalizationExact
        rMinusThreeGradedModule 𝒜ℤ grading μ.1 hμ qlin hψ hμexact hqsurj
        a d ha hd).1 rMinusThreeGradedModule hx0deg
      obtain ⟨t, htpt⟩ := (basicOpenSectionLocalization
        rMinusThreeGradedModule a d ha hd).2.1 K m1 hm1
      refine ⟨t, ?_⟩
      apply Subtype.ext
      funext y
      have hφt : (φμ.app (Proj.basicOpen 𝒜 a) t).1 y =
          LocalizedModule.mk (F * m1)
            ⟨a ^ K, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) K⟩ := by
        have h1 : (φμ.val.app (op (Proj.basicOpen 𝒜 a)) t).1 y =
            LocalizedModule.map
              (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
              μ.1 (t.1 y) :=
          (gradedModuleInducedSheafMorphismSectionMap rMinusThreeGradedModule
            𝒜ℤ μ.1 hμ (op (Proj.basicOpen 𝒜 a))).2.1 t y
        refine h1.trans ?_
        rw [htpt y.1 y.2, LocalizedModule.map_mk, hμapply m1]
      obtain ⟨hden, hy⟩ := hspt y
      rw [hφt, hy]
      have hAwayEq : LocalizedModule.mk (F * m1)
            ⟨a ^ K, (Submonoid.mem_powers_iff _ _).2 ⟨K, rfl⟩⟩ =
          LocalizedModule.mk m
            ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ := by
        have h := hx0
        rw [hxeq, LocalizedModule.map_mk, hμapply m1] at h
        exact h
      exact hmk_p (F * m1) m K k hAwayEq y.1 y.2
    · -- the composite is zero on the basic open
      intro t
      obtain ⟨K, m1, hm1, htpt⟩ := (basicOpenSectionLocalization
        rMinusThreeGradedModule a d ha hd).1 t
      rw [rMinusThreeGradedModule_apply] at hm1
      have hm1Z : m1 ∈ 𝒜ℤ (K • (d : ℤ) + -3) := by
        rw [show (fun d' : ℤ => if 0 ≤ d' then 𝒜 d'.toNat else ⊥)
            (K • (d : ℤ) + -3) = 𝒜ℤ (K • (d : ℤ) + -3) from
            congrFun hpiece _] at hm1
        exact hm1
      have hFm1 : F * m1 ∈ 𝒜 (K • d) := by
        have hprod : F * m1 ∈ 𝒜ℤ (K • (d : ℤ)) := by
          have h := SetLike.mul_mem_graded
            (standardHomogeneous_mem_integer 3 F hhom) hm1Z
          rwa [show ((3 : ℕ) : ℤ) + (K • (d : ℤ) + -3) = K • (d : ℤ) by
            push_cast; ring] at h
        have h2 : F * m1 ∈ (fun d' : ℤ =>
            if 0 ≤ d' then 𝒜 d'.toNat else ⊥) (K • (d : ℤ)) := by
          rw [show (fun d' : ℤ => if 0 ≤ d' then 𝒜 d'.toNat else ⊥)
              (K • (d : ℤ)) = 𝒜ℤ (K • (d : ℤ)) from congrFun hpiece _]
          exact hprod
        have hnn : 0 ≤ K • (d : ℤ) := by
          rw [nsmul_eq_mul]
          exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have h2' : F * m1 ∈ 𝒜 (K • (d : ℤ)).toNat := by
          change F * m1 ∈ (if 0 ≤ K • (d : ℤ) then 𝒜 (K • (d : ℤ)).toNat
            else ⊥) at h2
          rwa [if_pos hnn] at h2
        have hcast : (K • (d : ℤ)).toNat = K • d := by
          have e : K • (d : ℤ) = ((K • d : ℕ) : ℤ) := by simp [nsmul_eq_mul]
          rw [e, Int.toNat_natCast]
        rwa [hcast] at h2'
      obtain ⟨sR, hsRpt, hsRα⟩ := (hαChart a d hd ha).1 K (F * m1) hFm1
      have hφt : φμ.val.app (op (Proj.basicOpen 𝒜 a)) t = sR := by
        apply Subtype.ext
        funext y
        have h1 : (φμ.val.app (op (Proj.basicOpen 𝒜 a)) t).1 y =
            LocalizedModule.map
              (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
              μ.1 (t.1 y) :=
          (gradedModuleInducedSheafMorphismSectionMap rMinusThreeGradedModule
            𝒜ℤ μ.1 hμ (op (Proj.basicOpen 𝒜 a))).2.1 t y
        have h2 : (φμ.val.app (op (Proj.basicOpen 𝒜 a)) t).1 y =
            LocalizedModule.mk (F * m1)
              ⟨a ^ K, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) K⟩ :=
          h1.trans (by rw [htpt y.1 y.2, LocalizedModule.map_mk, hμapply m1])
        obtain ⟨hden, hy⟩ := hsRpt y
        rw [h2, hy]
      show γ.val.app (op (Proj.basicOpen 𝒜 a))
          (φμ.val.app (op (Proj.basicOpen 𝒜 a)) t) = 0
      rw [hφt, hγAway K (F * m1) hFm1 sR hsRα]
      have hqFm : q (F * m1) = 0 := by
        rw [map_mul]
        have hqF : q F = 0 :=
          (Submodule.Quotient.mk_eq_zero (Ideal.span {F})).mpr
            (Ideal.mem_span_singleton_self F)
        rw [hqF, zero_mul]
      have hmk0 : Away.mk ℬ hqa K (q (F * m1))
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hFm1) = 0 :=
        (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff ℬ hqa K (q (F * m1)) _).mpr
          ⟨0, by simpa using hqFm⟩
      rw [hmk0]
      exact map_zero _
  have hγloc : ∀ (x : Proj 𝒜) (V : (Proj 𝒜).Opens), x ∈ V →
      ∃ W : (Proj 𝒜).Opens, W ≤ V ∧ x ∈ W ∧
        (∀ b : Γ(Rtilde, W), γ.app W b = 0 →
          ∃ a : Γ(associatedGradedModuleSheafOnProj rMinusThreeGradedModule, W),
            φμ.app W a = b) ∧ Function.Surjective (γ.app W) := by
    intro x V hxV
    obtain ⟨i, hxi⟩ : ∃ i : Fin 6, x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X i) :=
      Stacks.ProjectiveSpace.exists_mem_basicOpen_X x
    obtain ⟨d, hdpos, a, ha, hxa, haV⟩ :=
      Proj.exists_homogeneous_basicOpen_superset_le (s := {x})
        (W := V ⊓ Proj.basicOpen 𝒜 (MvPolynomial.X i)) (Set.finite_singleton x) (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hxV, hxi⟩)
    have hxaW : x ∈ Proj.basicOpen 𝒜 a := hxa (Set.mem_singleton x)
    obtain ⟨hsurj, hexact, -⟩ := hγbasic a d hdpos ha
    exact ⟨Proj.basicOpen 𝒜 a, le_trans haV inf_le_left, hxaW, hexact, hsurj⟩
  have hzeroq : φμ ≫ qTilde = 0 := by
    have hqμ : ∀ m : R, qlin (μ.1 m) = 0 := fun m =>
      (hμexact (μ.1 m)).mpr ⟨m, rfl⟩
    have hpt : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Module ℂ M]
        [IsScalarTower ℂ R M]
        [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
        (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
        [SetLike.GradedSMul 𝒜ℤ 𝓜]
        (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
        [SetLike.GradedSMul 𝒜ℤ 𝓝]
        (ψ : M →ₗ[R] N) (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
        (U : (TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U) (y : U.unop),
        ((gradedModuleInducedSheafMorphism 𝓜 𝓝 ψ hψ).val.app U s).1 y =
          LocalizedModule.map
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
            ψ (s.1 y) := by
      intro M N _ _ _ _ _ _ _ _ 𝓜 _ _ 𝓝 _ _ ψ hψ U s y
      exact (gradedModuleInducedSheafMorphismSectionMap 𝓜 𝓝 ψ hψ U).2.1 s y
    have hzero : ∀ (W : (TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (y : W.unop)
        (w : LocalizedModule
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) R),
        LocalizedModule.map
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) qlin
          (LocalizedModule.map
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
            μ.1 w) = 0 := by
      intro W y w
      refine LocalizedModule.induction_on (fun m t => ?_) w
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hqμ,
        LocalizedModule.zero_mk]
    have hsec : ∀ (W : (TopologicalSpace.Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
        (s : (associatedGradedModuleSheafOnProj rMinusThreeGradedModule).val.obj W),
        ((φμ ≫ qTilde).val.app W s :
          (associatedGradedModuleSheafOnProj grading).val.obj W) = 0 := by
      intro W s
      apply Subtype.ext
      funext y
      have h1 : ((φμ ≫ qTilde).val.app W s).1 y =
          (qTilde.val.app W (φμ.val.app W s)).1 y :=
        congrArg (fun ψ => (ψ s).1 y)
          (PresheafOfModules.comp_app φμ.val qTilde.val W)
      rw [h1, hpt 𝒜ℤ grading qlin hψ W _ y,
        hpt rMinusThreeGradedModule 𝒜ℤ μ.1 hμ W s y]
      exact hzero W y _
    refine SheafOfModules.hom_ext ?_
    refine PresheafOfModules.hom_ext fun W => ?_
    refine ModuleCat.hom_ext ?_
    refine LinearMap.ext fun s => ?_
    rw [hsec W s]
    have e2 : ((ConcreteCategory.hom ((0 :
        (associatedGradedModuleSheafOnProj rMinusThreeGradedModule) ⟶
        (associatedGradedModuleSheafOnProj grading)).val.app W)) s :
        (associatedGradedModuleSheafOnProj grading).val.obj W) = 0 := by
      have hz : ((0 :
            (associatedGradedModuleSheafOnProj rMinusThreeGradedModule) ⟶
            (associatedGradedModuleSheafOnProj grading)).val.app W) = 0 :=
        PresheafOfModules.zero_app _ _ W
      rw [hz]
      simp
    rw [e2]
  have hzeroγ : φμ ≫ γ = 0 := by
    have hnat : ∀ {M N : (Proj 𝒜).Modules} (ψ : M ⟶ N) (U W : (Proj 𝒜).Opens)
        (h : W ≤ U) (t : Γ(M, U)), ψ.val.app (Opposite.op W)
          (M.val.map (homOfLE h).op t) =
        N.val.map (homOfLE h).op (ψ.val.app (Opposite.op U) t) := by
      intro M N ψ U W h t
      have hnat' := ψ.val.naturality (homOfLE h).op
      have hcongr := CategoryTheory.ConcreteCategory.congr_hom hnat' t
      exact hcongr
    refine SheafOfModules.hom_ext ?_
    refine PresheafOfModules.hom_ext fun U => ?_
    refine ModuleCat.hom_ext ?_
    refine LinearMap.ext fun s => ?_
    have e2 : ((ConcreteCategory.hom ((0 :
        (associatedGradedModuleSheafOnProj rMinusThreeGradedModule) ⟶
        iPush).val.app U)) s :
        iPush.val.obj U) = 0 := by
      have hz : ((0 :
            (associatedGradedModuleSheafOnProj rMinusThreeGradedModule) ⟶
            iPush).val.app U) = 0 :=
        PresheafOfModules.zero_app _ _ U
      rw [hz]
      simp
    rw [e2]
    apply Stacks.AlgebraicGeometry.eq_zero_of_forall_germ_eq_zero iPush U.unop
    intro x hx
    obtain ⟨i, hxi⟩ : ∃ i : Fin 6, x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X i) :=
      Stacks.ProjectiveSpace.exists_mem_basicOpen_X x
    obtain ⟨d, hdpos, a, ha, hxa, haV⟩ :=
      Proj.exists_homogeneous_basicOpen_superset_le (s := {x})
        (W := U.unop ⊓ Proj.basicOpen 𝒜 (MvPolynomial.X i))
        (Set.finite_singleton x) (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hx, hxi⟩)
    have hxW : x ∈ Proj.basicOpen 𝒜 a := hxa (Set.mem_singleton x)
    have hWU : Proj.basicOpen 𝒜 a ≤ U.unop := le_trans haV inf_le_left
    have hres : iPush.presheaf.map (homOfLE hWU).op
        ((φμ ≫ γ).val.app U s) =
        γ.val.app (op (Proj.basicOpen 𝒜 a))
          (φμ.val.app (op (Proj.basicOpen 𝒜 a))
            ((associatedGradedModuleSheafOnProj rMinusThreeGradedModule).val.map
              (homOfLE hWU).op s)) :=
      (hnat γ U.unop (Proj.basicOpen 𝒜 a) hWU _).symm.trans
        (congrArg (γ.val.app (op (Proj.basicOpen 𝒜 a)))
          (hnat φμ U.unop (Proj.basicOpen 𝒜 a) hWU s).symm)
    have h0 : γ.val.app (op (Proj.basicOpen 𝒜 a))
        (φμ.val.app (op (Proj.basicOpen 𝒜 a))
          ((associatedGradedModuleSheafOnProj rMinusThreeGradedModule).val.map
            (homOfLE hWU).op s)) = 0 :=
      (hγbasic a d hdpos ha).2.2 _
    exact (TopCat.Presheaf.germ_res_apply iPush.presheaf (homOfLE hWU) x hxW _).symm.trans
      ((congrArg (ConcreteCategory.hom
        (iPush.presheaf.germ (Proj.basicOpen 𝒜 a) x hxW)) (hres.trans h0)).trans
        (map_zero _))
  have hexactq : (ShortComplex.mk φμ qTilde hzeroq).Exact := by
    apply AlgebraicGeometry.Scheme.Modules.exact_of_locally_exact
    intro x V hxV
    obtain ⟨i, W, hWV, hxW, -, hexW, -⟩ := hqloc x V hxV
    exact ⟨W, hWV, hxW, hexW⟩
  have hexactγ : (ShortComplex.mk φμ γ hzeroγ).Exact := by
    apply AlgebraicGeometry.Scheme.Modules.exact_of_locally_exact
    intro x V hxV
    obtain ⟨W, hWV, hxW, hexW, -⟩ := hγloc x V hxV
    exact ⟨W, hWV, hxW, hexW⟩
  have hepi_of_loc : ∀ {M N : (Proj 𝒜).Modules} (φ : M ⟶ N),
      (∀ (x : Proj 𝒜) (V : (Proj 𝒜).Opens), x ∈ V →
        ∃ W : (Proj 𝒜).Opens, W ≤ V ∧ x ∈ W ∧ Function.Surjective (φ.app W)) →
      Epi φ := by
    intro M N φ hφ
    have hab : Epi ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ) := by
      refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
      refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2 ?_
      intro x g
      obtain ⟨U, hxU, t, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj N).1 g
      obtain ⟨W, hWU, hxW, hsurjW⟩ := hφ x U hxU
      obtain ⟨s0, hs0⟩ := hsurjW (N.val.map (homOfLE hWU).op t)
      refine ⟨TopCat.Presheaf.germ
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj M).1 W x hxW s0, ?_⟩
      have hgerm : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ).hom)
          (TopCat.Presheaf.germ
            ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj M).1 W x hxW s0) =
        TopCat.Presheaf.germ
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj N).1 W x hxW
          (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ).hom.app
            (Opposite.op W) s0) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
          ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ).hom s0
      rw [hgerm]
      exact (congrArg (TopCat.Presheaf.germ
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj N).1 W x hxW) hs0).trans
        (TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) x hxW t)
    haveI := hab
    refine ⟨?_⟩
    intro K w z hwz
    apply (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map_injective
    have h1 : ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ) ≫
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map w) =
      ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ) ≫
        ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map z) :=
      (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg (SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map hwz).trans
          (CategoryTheory.Functor.map_comp _ _ _))
    exact (CategoryTheory.cancel_epi
      ((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).map φ)).mp h1
  have hepiq : Epi qTilde := by
    apply hepi_of_loc
    intro x V hxV
    obtain ⟨i, W, hWV, hxW, -, -, hsurjW⟩ := hqloc x V hxV
    exact ⟨W, hWV, hxW, hsurjW⟩
  have hepiγ : Epi γ := by
    apply hepi_of_loc
    intro x V hxV
    obtain ⟨W, hWV, hxW, -, hsurjW⟩ := hγloc x V hxV
    exact ⟨W, hWV, hxW, hsurjW⟩
  haveI : Epi qTilde := hepiq
  haveI : Epi γ := hepiγ
  have hisoq : IsIso (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) :=
    hexactq.isIso_cokernelDesc
  have hisoγ : IsIso (CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ) :=
    hexactγ.isIso_cokernelDesc
  refine ⟨(CategoryTheory.inv (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq)) ≫
      (CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ), ?_, ?_⟩
  · haveI := hisoq
    haveI := hisoγ
    infer_instance
  · haveI := hisoq
    have h1 : CategoryTheory.Limits.cokernel.π φμ ≫
        CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq = qTilde :=
      CategoryTheory.Limits.cokernel.π_desc φμ qTilde hzeroq
    have h2 : CategoryTheory.Limits.cokernel.π φμ ≫
        CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ = γ :=
      CategoryTheory.Limits.cokernel.π_desc φμ γ hzeroγ
    have hγeq : qTilde ≫ (CategoryTheory.inv
          (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) ≫
        CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ) = γ := by
      calc qTilde ≫ (CategoryTheory.inv
            (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) ≫
          CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ)
          = (CategoryTheory.Limits.cokernel.π φμ ≫
              CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) ≫
            (CategoryTheory.inv
              (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) ≫
              CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ) :=
          congrArg (fun t => t ≫ (CategoryTheory.inv
            (CategoryTheory.Limits.cokernel.desc φμ qTilde hzeroq) ≫
            CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ)) h1.symm
        _ = CategoryTheory.Limits.cokernel.π φμ ≫
            CategoryTheory.Limits.cokernel.desc φμ γ hzeroγ := by
          simp only [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id_assoc,
            CategoryTheory.Category.comp_id]
        _ = γ := h2
    exact hγeq

end HodgeAtoms
