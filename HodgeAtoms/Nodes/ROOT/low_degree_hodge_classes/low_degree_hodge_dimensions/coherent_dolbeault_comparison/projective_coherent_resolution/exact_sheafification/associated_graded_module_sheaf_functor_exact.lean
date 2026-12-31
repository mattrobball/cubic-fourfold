module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

import StacksFrontier.AlgebraicGeometry.ProjSheafFunctoriality.Exact
import TauCeti.Algebra.Category.GradedModuleCat.Abelian
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_additive
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.GradedLocalization

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- For every short exact sequence in the category of graded S-modules in
`graded_module_category`, applying the specific associated-sheaf functor in
`associated_graded_module_sheaf_functor` gives a short exact sequence of O_P-modules. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_exact"]
theorem associatedGradedModuleSheafFunctor_exact
    (S : ShortComplex (TauCeti.GradedModuleCat.{0} 𝒜ℤ)) (hS : S.ShortExact) :
    ∃ (hzero : associatedGradedModuleSheafFunctor.map S.f ≫ associatedGradedModuleSheafFunctor.map S.g = 0),
      (ShortComplex.mk (associatedGradedModuleSheafFunctor.map S.f)
        (associatedGradedModuleSheafFunctor.map S.g) hzero).ShortExact := by
  classical
  let conv : TauCeti.GradedModuleCat.{0} 𝒜ℤ →
      Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.{0, 0, 0} 𝒜 :=
    fun M => by
      letI : DirectSum.Decomposition (fun i => (M.grading.piece i).toAddSubgroup) :=
        (show DirectSum.IsInternal (fun i => (M.grading.piece i).toAddSubgroup) from
          DirectSum.Decomposition.isInternal M.grading.piece).chooseDecomposition
      letI : SetLike.GradedSMul 𝒜 (fun i => (M.grading.piece i).toAddSubgroup) :=
        ⟨fun {i j a b} ha hb => by
          have ha' : a ∈ 𝒜ℤ (i : ℤ) := standardHomogeneous_mem_integer i a ha
          have hb' : b ∈ M.grading.piece j := hb
          have h : a • b ∈ M.grading.piece ((i : ℤ) + j) :=
            SetLike.GradedSMul.smul_mem ha' hb'
          exact h⟩
      exact { carrier := M.carrier, grade := fun i => (M.grading.piece i).toAddSubgroup }
  let convMap : ∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ}, (M ⟶ N) → (conv M ⟶ conv N) :=
    fun {M N} f => ⟨f.hom, fun i m hm => TauCeti.GradedModuleCat.map_mem f hm⟩
  have hTzero : convMap S.f ≫ convMap S.g = 0 := by
    apply Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    show S.g.hom (S.f.hom x) = 0
    have hz : S.g.hom (S.f.hom x) = 0 :=
      LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom S.zero) x
    exact hz
  let T : ShortComplex (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.{0, 0, 0} 𝒜) :=
    ShortComplex.mk (convMap S.f) (convMap S.g) hTzero
  have hinj : Function.Injective S.f.hom :=
    (TauCeti.GradedModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have hsurj : Function.Surjective S.g.hom :=
    (TauCeti.GradedModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hex : Function.Exact S.f.hom S.g.hom :=
    TauCeti.GradedModuleCat.exact_iff.1 hS.exact
  have hT : T.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.exact_iff_mono_cokernel_desc]
      apply Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.mono_of_injective
      intro a b hab
      have hπsurj : Function.Surjective (cokernel.π T.f).toLinearMap :=
        (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.epi_iff_surjective _).1
          inferInstance
      obtain ⟨x, rfl⟩ := hπsurj a
      obtain ⟨y, rfl⟩ := hπsurj b
      have hdesc : ∀ z, (cokernel.desc T.f T.g hTzero).toLinearMap
          ((cokernel.π T.f).toLinearMap z) = S.g.hom z := fun z =>
        LinearMap.congr_fun
          (congrArg Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.Hom.toLinearMap
            (cokernel.π_desc T.f T.g hTzero)) z
      rw [hdesc x, hdesc y] at hab
      obtain ⟨z, hz⟩ := (hex (x - y)).1 (by rw [map_sub, hab, sub_self])
      have hπz : (cokernel.π T.f).toLinearMap (x - y) = 0 := by
        have h : (cokernel.π T.f).toLinearMap (T.f.toLinearMap z) = 0 :=
          LinearMap.congr_fun
            (congrArg Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.Hom.toLinearMap
              (show T.f ≫ cokernel.π T.f = 0 by simp)) z
        change (cokernel.π T.f).toLinearMap (S.f.hom z) = 0 at h
        rw [hz] at h
        exact h
      rw [map_sub, sub_eq_zero] at hπz
      exact hπz
    · exact Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.mono_of_injective hinj
    · exact Stacks.AlgebraicGeometry.ProjSheafFunctoriality.GradedModuleCat.epi_of_surjective hsurj
  have iso_obj_ex : ∀ M : TauCeti.GradedModuleCat.{0} 𝒜ℤ,
      ∃ α : @Iso (AlgebraicGeometry.Proj 𝒜).Modules _
          (associatedGradedModuleSheafFunctor.obj M)
          ((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
            𝒜).obj (conv M)),
        (∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
          (t : (associatedGradedModuleSheafOnProj M.grading.piece).val.obj U) (y : U.unop),
          (α.hom.val.app U t).1 y = t.1 y) ∧
        (∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
          (t : ((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
            𝒜).obj (conv M)).val.obj U) (y : U.unop),
          (α.inv.val.app U t).1 y = t.1 y) := by
    intro M
    letI : DirectSum.Decomposition (conv M).grade := (conv M).decomposition
    letI : SetLike.GradedSMul 𝒜 (conv M).grade := (conv M).gradedSMul
    have hTS : ∀ (U : Opens (ProjectiveSpectrum.top 𝒜))
        (s : (associatedGradedModuleSheafOnProj M.grading.piece).val.obj (op U)),
        Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.IsLocallyModuleFraction 𝒜 (conv M).grade s.1 := by
      intro U s x
      obtain ⟨V, hxV, k, i, b, t, hb, ht, h, hw⟩ := s.2 x
      exact ⟨V, hxV, k, i, b, t, hb, ht, h, hw⟩
    have hHS : ∀ (U : Opens (ProjectiveSpectrum.top 𝒜))
        (t : ((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
          𝒜).obj (conv M)).val.obj (op U)),
        ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V) (k : V ⟶ U)
          (i : ℕ) (b : M.carrier) (tt : R) (_ : b ∈ M.grading.piece (i : ℤ)) (_ : tt ∈ 𝒜 i)
          (h : ∀ y : V, tt ∉ y.1.asHomogeneousIdeal),
          ∀ y : V, t.1 (k y) = LocalizedModule.mk b ⟨tt, h y⟩ := by
      intro U t x
      obtain ⟨V, hxV, k, i, b, tt, hb, ht, h, hw⟩ := t.2 x
      exact ⟨V, hxV, k, i, b, tt, hb, ht, h, hw⟩
    letI : ∀ U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ,
        Module ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
          ((Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U) :=
      fun U => Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheafModule 𝒜 (conv M).grade U
    letI : ∀ U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ,
        Module (((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙
            forget₂ CommRingCat.{0} RingCat.{0}).obj U)
          ((Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U) :=
      fun U => Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheafModule 𝒜 (conv M).grade U
    have hH : ∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
        (r : (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
        (s : (associatedGradedModuleSheafOnProj M.grading.piece).val.obj U) (y : U.unop),
        (r • s).1 y = @SMul.smul _ _ (LocalizedModule.smulOfIsLocalization (Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)))
          (HomogeneousLocalization.val (r.val y)) (s.1 y) := by
      intro U r s y
      with_unfolding_all rfl
    have hS : ∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
        (r : (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
        (t : (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U) (y : U.unop),
        (r • t).1 y = @SMul.smul _ _
          (LocalizedModule.smulOfIsLocalization (Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)))
          (HomogeneousLocalization.val (r.val y)) (t.1 y) := by
      intro U r t y
      have key : ∀ (a : LocalizedModule
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M.carrier)
          (t : (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U),
          t.1 y = a → (r • t).1 y = @SMul.smul _ _
            (LocalizedModule.smulOfIsLocalization (Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)))
            (HomogeneousLocalization.val (r.val y)) a := by
        intro a
        induction a using LocalizedModule.induction_on with
        | _ m s₀ =>
          intro t ht
          obtain ⟨⟨c₁, c'⟩, hc⟩ := IsLocalization.mk'_surjective
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
            (HomogeneousLocalization.val (r.val y))
          dsimp only at hc
          calc (r • t).1 y
              = (HomogeneousLocalization.val (r.val y)) • (t.1 y) := rfl
            _ = (HomogeneousLocalization.val (r.val y)) • (LocalizedModule.mk m s₀) := by
                rw [ht]
            _ = @SMul.smul _ _ (LocalizedModule.smulOfIsLocalization
                  (Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)))
                  (HomogeneousLocalization.val (r.val y)) (LocalizedModule.mk m s₀) := by
                rw [← hc]
                calc IsLocalization.mk' _ c₁ c' • LocalizedModule.mk m s₀
                    = Localization.mk c₁ c' • LocalizedModule.mk m s₀ := by
                      rw [Localization.mk_eq_mk']
                  _ = LocalizedModule.mk (c₁ • m) (c' * s₀) :=
                      LocalizedModule.mk_smul_mk c₁ m c' s₀
                  _ = @SMul.smul _ _ (LocalizedModule.smulOfIsLocalization
                        (Localization (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)))
                        (IsLocalization.mk' _ c₁ c') (LocalizedModule.mk m s₀) :=
                      (LocalizedModule.mk'_smul_mk _ c₁ m c' s₀).symm
      exact key (t.1 y) t rfl
    letI : ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
        Module (((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙
            forget₂ CommRingCat.{0} RingCat.{0}).obj U)
          ((associatedGradedModuleSheafOnProj M.grading.piece).val.obj U) :=
      fun U => inferInstanceAs (Module ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
        ((associatedGradedModuleSheafOnProj M.grading.piece).val.obj U))
    refine ⟨⟨⟨⟨fun U => ModuleCat.ofHom
      { toFun := fun s => ⟨s.1, hTS U.unop s⟩
        map_add' := fun s t => rfl
        map_smul' := fun r s => by
          apply Subtype.ext
          funext y
          exact (hH U r s y).trans (hS U r ⟨s.1, hTS U.unop s⟩ y).symm }, ?_⟩⟩,
      ⟨⟨fun U => @ModuleCat.ofHom _ _ _ _ _ _ _
          (inferInstance : Module ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
            ((associatedGradedModuleSheafFunctor.obj M).val.obj U))
          { toFun := fun t => ⟨t.1, hHS U.unop t⟩
            map_add' := fun s t => rfl
            map_smul' := fun r t => by
              apply Subtype.ext
              funext y
              exact (hS U r t y).trans (hH U r ⟨t.1, hHS U.unop t⟩ y).symm }, ?_⟩⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro U V i
      ext s
      apply Subtype.ext
      rfl
    · intro U V i
      ext s
      apply Subtype.ext
      rfl
    · ext U s
      apply Subtype.ext
      rfl
    · ext U s
      apply Subtype.ext
      rfl
    · intro U t y
      rfl
    · intro U t y
      rfl
  letI : ∀ M : TauCeti.GradedModuleCat.{0} 𝒜ℤ,
      DirectSum.Decomposition (conv M).grade := fun M => (conv M).decomposition
  letI : ∀ M : TauCeti.GradedModuleCat.{0} 𝒜ℤ,
      SetLike.GradedSMul 𝒜 (conv M).grade := fun M => (conv M).gradedSMul
  let α : ∀ M : TauCeti.GradedModuleCat.{0} 𝒜ℤ,
      @Iso (AlgebraicGeometry.Proj 𝒜).Modules _
        (associatedGradedModuleSheafFunctor.obj M)
        ((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
          𝒜).obj (conv M)) :=
    fun M => Classical.choose (iso_obj_ex M)
  have α_spec : ∀ M : TauCeti.GradedModuleCat.{0} 𝒜ℤ,
      (∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
        (t : (associatedGradedModuleSheafOnProj M.grading.piece).val.obj U) (y : U.unop),
        ((α M).hom.val.app U t).1 y = t.1 y) ∧
      (∀ (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
        (t : (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U) (y : U.unop),
        ((α M).inv.val.app U t).1 y = t.1 y) :=
    fun M => Classical.choose_spec (iso_obj_ex M)
  have nat : ∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (f : M ⟶ N),
      associatedGradedModuleSheafFunctor.map f ≫ (α N).hom =
        (α M).hom ≫
          (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
            𝒜).map (convMap f) := by
    intro M N f
    ext U s
    apply Subtype.ext
    funext y
    have hSmap : ∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (f : M ⟶ N)
        (U : (Opens (AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
        (t : (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheaf 𝒜 (conv M).grade).obj U) (y : U.unop),
        ((((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
          𝒜).map (convMap f)).val.app U t).1 y) =
          LocalizedModule.map _ f.hom (t.1 y) := fun f U t y => rfl
    have h1 := associatedGradedModuleSheafFunctor_map_id_and_pointwise.2
      M.grading.piece N.grading.piece f.hom f.isHomogeneous (Opposite.op U) s y
    change (((α N).hom).val.app (Opposite.op U)
        ((associatedGradedModuleSheafFunctor.map f).val.app (Opposite.op U) s)).1 y =
      ((((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
        𝒜).map (convMap f)).val.app (Opposite.op U)
          (((α M).hom).val.app (Opposite.op U) s))).1 y
    calc (((α N).hom).val.app (Opposite.op U)
          ((associatedGradedModuleSheafFunctor.map f).val.app (Opposite.op U) s)).1 y
        = ((associatedGradedModuleSheafFunctor.map f).val.app (Opposite.op U) s).1 y :=
          (α_spec N).1 (Opposite.op U) _ y
      _ = LocalizedModule.map _ f.hom (s.1 y) := h1
      _ = ((((Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
            𝒜).map (convMap f)).val.app (Opposite.op U)
            (((α M).hom).val.app (Opposite.op U) s))).1 y :=
          (congrArg (LocalizedModule.map _ f.hom)
            ((α_spec M).1 (Opposite.op U) s y).symm).trans
            (hSmap f (Opposite.op U) (((α M).hom).val.app (Opposite.op U) s) y).symm
  haveI : associatedGradedModuleSheafFunctor.Additive :=
    associatedGradedModuleSheafFunctor_additive.1
  haveI : associatedGradedModuleSheafFunctor.PreservesZeroMorphisms := inferInstance
  haveI : (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor
      𝒜).Additive := inferInstance
  haveI : (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor.{0, 0, 0}
      𝒜).PreservesZeroMorphisms := inferInstance
  have hS' := Stacks.AlgebraicGeometry.ProjSheafFunctoriality.shortExact_map_associatedModuleSheafFunctor
    𝒜 T hT
  have e : S.map associatedGradedModuleSheafFunctor ≅
      @ShortComplex.map _ _ _ _ _ _ T
        (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor.{0, 0, 0}
          𝒜)
        (inferInstance : (Stacks.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafFunctor.{0, 0, 0}
          𝒜).PreservesZeroMorphisms) :=
    ShortComplex.isoMk (α S.X₁) (α S.X₂) (α S.X₃) (nat S.f).symm (nat S.g).symm
  have h1 := (ShortComplex.exact_and_mono_f_iff_of_iso e).mpr ⟨hS'.exact, hS'.mono_f⟩
  have h2 := (ShortComplex.exact_and_epi_g_iff_of_iso e).mpr ⟨hS'.exact, hS'.epi_g⟩
  exact ⟨(S.map associatedGradedModuleSheafFunctor).zero,
    ShortComplex.ShortExact.mk' h1.1 h1.2 h2.2⟩

end HodgeAtoms
