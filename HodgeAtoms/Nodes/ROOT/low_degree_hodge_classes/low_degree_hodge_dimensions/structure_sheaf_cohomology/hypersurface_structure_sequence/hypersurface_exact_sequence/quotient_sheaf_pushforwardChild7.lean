module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import TauCeti.RingTheory.Localization.Module
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.api

public meta import HodgeAtoms.Blueprint.Attr

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The canonical comparison from the associated module sheaf of the total-degree polynomial
ring to the structure sheaf is an isomorphism and sends every homogeneous fraction on a positive
degree standard open to the same structure-sheaf fraction. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child7"]
theorem quotientSheafPushforwardAlphaForward :
    let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
    let OP := SheafOfModules.unit (Proj 𝒜).ringCatSheaf
    ∃ (α : Rtilde ⟶ OP),
      IsIso α ∧
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        ∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
          ∃ s : Rtilde.val.obj (op (Proj.basicOpen 𝒜 f)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                s.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) s =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm) := by
  classical
  intro Rtilde OP
  -- The global section `1` of `Rtilde`: at every point the fraction `1/1`.
  have hex1 : ∀ X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ, ∃ s : Rtilde.val.obj X,
      ∀ y : X.unop, s.1 y = LocalizedModule.mk (1 : R) ⟨1, Ideal.one_notMem _⟩ := by
    intro X
    apply (associatedGradedModuleSheafOnProj_section_exists_iff 𝒜ℤ X _).2
    intro y
    exact ⟨X.unop, y.2, 𝟙 X.unop, 0, 1, 1, SetLike.one_mem_graded 𝒜ℤ,
      SetLike.one_mem_graded 𝒜, fun _ => Ideal.one_notMem _, fun _ => rfl⟩
  choose oneVal oneVal_apply using hex1
  let oneSec : Rtilde.sections := Rtilde.val.sectionsMk oneVal (by
    intro X Y f
    apply Subtype.ext
    funext y
    calc ((Rtilde.val.map f (oneVal X)).1 y) = (oneVal X).1 (f.unop y) :=
          (associatedGradedModuleSheafOnProj_eval_apply 𝒜ℤ).1 f (oneVal X) y
      _ = LocalizedModule.mk (1 : R) ⟨1, Ideal.one_notMem _⟩ := oneVal_apply X _
      _ = (oneVal Y).1 y := (oneVal_apply Y y).symm)
  let γ : OP ⟶ Rtilde := Rtilde.unitHomEquiv.symm oneSec
  have hγone : ∀ X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
      γ.val.app X (1 : (Proj 𝒜).ringCatSheaf.obj.obj X) = oneVal X := by
    intro X
    have h := SheafOfModules.unitHomEquiv_apply_coe Rtilde γ X
    rw [show Rtilde.unitHomEquiv γ = oneSec from Equiv.apply_symm_apply _ _] at h
    exact h.symm
  have hγsmul : ∀ (X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (r : (Proj 𝒜).ringCatSheaf.obj.obj X),
      γ.val.app X r = r • oneVal X := by
    intro X r
    have h1 : γ.val.app X r = γ.val.app X (r • (1 : (Proj 𝒜).ringCatSheaf.obj.obj X)) := by
      rw [smul_eq_mul, mul_one]
    calc γ.val.app X r = γ.val.app X (r • (1 : (Proj 𝒜).ringCatSheaf.obj.obj X)) := h1
      _ = r • γ.val.app X (1 : (Proj 𝒜).ringCatSheaf.obj.obj X) := by
          exact map_smul (γ.val.app X).hom r (1 : (Proj 𝒜).ringCatSheaf.obj.obj X)
      _ = r • oneVal X := by rw [hγone]
  -- Pointwise formula for the module action on sections of `Rtilde`.
  have hsmulpt : ∀ (X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (r : (Proj 𝒜).ringCatSheaf.obj.obj X)
      (s : Rtilde.val.obj X) (y : X.unop),
      (r • s).1 y =
        (((show (Proj.structureSheaf 𝒜).1.obj X from r).1 y).val) • s.1 y :=
    (associatedGradedModuleSheafOnProj_eval_apply 𝒜ℤ).2
  have hγval : ∀ (X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) (r : (Proj 𝒜).ringCatSheaf.obj.obj X)
      (y : X.unop),
      LocalizedModule.equivLocalization
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)
          ((γ.val.app X r).1 y) =
        ((show (Proj.structureSheaf 𝒜).1.obj X from r).1 y).val := by
    intro X r y
    rw [hγsmul, hsmulpt, oneVal_apply]
    rw [map_smul, LocalizedModule.equivLocalization_mk, smul_eq_mul,
      show Localization.mk (1 : R) ⟨1, Ideal.one_notMem _⟩ = 1 from
        Localization.mk_self_mk 1 _, mul_one]
  have hmem𝒜 : ∀ {n : ℕ} {b : R}, b ∈ 𝒜ℤ (n : ℤ) → b ∈ 𝒜 n := by
    intro n b hb
    change (∀ ⦃d⦄, b.coeff d ≠ 0 → Finsupp.weight (1 : Fin 6 → ℤ) d = (n : ℤ)) at hb
    change (∀ ⦃d⦄, b.coeff d ≠ 0 → Finsupp.weight (1 : Fin 6 → ℕ) d = n)
    intro d hd
    have h := hb hd
    rw [Finsupp.weight_apply] at h ⊢
    simp only [Pi.one_apply, nsmul_one] at h ⊢
    exact_mod_cast h

  have hbij : ∀ X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ, Function.Bijective (γ.val.app X) := by
    intro X
    constructor
    · intro r r' hrr
      apply Subtype.ext
      funext y
      apply HomogeneousLocalization.ext_iff_val _ _ |>.2
      have hy : ((γ.val.app X r).1 y) = ((γ.val.app X r').1 y) := by
        have := congrArg Subtype.val hrr
        exact congrFun this y
      have h1 := hγval X r y
      have h2 := hγval X r' y
      rw [hy] at h1
      rw [← h1, ← h2]
    · intro t
      have ht2 := (associatedGradedModuleSheafOnProj_section_exists_iff 𝒜ℤ X t.1).1
        ⟨t, fun _ => rfl⟩
      choose V hxV j i b tden hb ht hnot heq using ht2
      let g : ∀ y : X.unop, HomogeneousLocalization.AtPrime 𝒜
          y.1.asHomogeneousIdeal.toIdeal := fun y =>
        HomogeneousLocalization.mk ⟨i y, ⟨b y, hmem𝒜 (hb y)⟩, ⟨tden y, ht y⟩,
          hnot y ⟨y.1, hxV y⟩⟩
      have hgval : ∀ y : X.unop, (g y).val =
          LocalizedModule.equivLocalization
            (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) (t.1 y) := by
        intro y
        have hy : t.1 y = LocalizedModule.mk (b y) ⟨tden y, hnot y ⟨y.1, hxV y⟩⟩ :=
          heq y ⟨y.1, hxV y⟩
        show (HomogeneousLocalization.mk ⟨i y, ⟨b y, hmem𝒜 (hb y)⟩, ⟨tden y, ht y⟩,
          hnot y ⟨y.1, hxV y⟩⟩).val = _
        rw [HomogeneousLocalization.val_mk, hy, LocalizedModule.equivLocalization_mk]
      have hg : (AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf.isLocallyFraction
          𝒜).pred g := by
        intro y
        refine ⟨V y, hxV y, j y, i y, ⟨b y, hmem𝒜 (hb y)⟩, ⟨tden y, ht y⟩, ?_, ?_⟩
        · intro z
          exact hnot y z
        · intro z
          apply (HomogeneousLocalization.ext_iff_val _ _).2
          rw [hgval (j y z), HomogeneousLocalization.val_mk]
          have e := heq y z
          rw [e, LocalizedModule.equivLocalization_mk]
      refine ⟨(show (Proj 𝒜).ringCatSheaf.obj.obj X from
        (⟨g, hg⟩ : (Proj.structureSheaf 𝒜).1.obj X)), ?_⟩
      apply Subtype.ext
      funext y
      apply (LocalizedModule.equivLocalization
        (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)).injective
      rw [hγval]
      exact hgval y
  have hγiso : IsIso γ := by
    have hiso : IsIso ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map γ) := by
      haveI : ∀ X : (Opens ↥(Proj 𝒜))ᵒᵖ,
          IsIso (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map γ).app X) := by
        intro X
        rw [ConcreteCategory.isIso_iff_bijective]
        exact hbij X
      exact CategoryTheory.NatIso.isIso_of_isIso_app _
    exact CategoryTheory.isIso_of_reflects_iso γ
      (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)
  clear_value γ oneSec
  refine ⟨@CategoryTheory.inv _ _ _ _ γ hγiso,
    @CategoryTheory.IsIso.inv_isIso _ _ _ _ γ hγiso, ?_⟩
  intro f d hd hf k m hm
  refine ⟨γ.val.app (op (Proj.basicOpen 𝒜 f))
    ((Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)), ?_, ?_⟩
  · intro y
    have hden : f ^ k ∉ y.1.asHomogeneousIdeal :=
      fun h => y.2 (y.1.isPrime.mem_of_pow_mem k h)
    refine ⟨hden, ?_⟩
    apply (LocalizedModule.equivLocalization
      (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime)).injective
    rw [LocalizedModule.equivLocalization_mk]
    exact (hγval _ _ y).trans (Proj.val_awayToSection_mk_apply hf k m hm y)
  · letI : IsIso γ := hγiso
    have h := congrArg (fun φ => φ.val.app (op (Proj.basicOpen 𝒜 f)))
      (CategoryTheory.IsIso.hom_inv_id γ)
    exact CategoryTheory.congr_fun h _

end HodgeAtoms
