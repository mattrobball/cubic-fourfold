module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The inverse images of the open complement of the zero-section center under the two
endpoint sections of `X × P`: the infinity section pulls it back to all of `X`, and the
zero section pulls it back to the complement of `Z`. -/
@[blueprint "endpoint_preimages"]
theorem endpointPreimages {B : Scheme.{u}} (X : Over B) (Z : X.left.IdealSheafData)
    [AlgebraicGeometry.IsReduced Z.subscheme] :
    let P : Over B := Over.mk (ProjectiveSpace.toBase (Fin 2) B)
    let Y : Over B := X ⊗ P
    let e₀ : 𝟙_ (Over B) ⟶ P := scalingActionEndpoint 0
    let e1 : 𝟙_ (Over B) ⟶ P := scalingActionEndpoint 1
    let Zover : Over B := Over.mk (Z.subschemeι ≫ X.hom)
    let i : Zover ⊗ 𝟙_ (Over B) ⟶ Y :=
      Over.homMk Z.subschemeι rfl ⊗ₘ e₀
    let C : Y.left.IdealSheafData := i.left.ker
    let U : Y.left.Opens := C.support.compl
    let j0 : X ⟶ Y := CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e₀)
    let j1 : X ⟶ Y := CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e1)
    let XminusZ : X.left.Opens := Z.support.compl
    j1.left ⁻¹ᵁ U = ⊤ ∧ j0.left ⁻¹ᵁ U = XminusZ := by
  extract_lets P Y e₀ e1 Zover i C U j0 j1 XminusZ
  have hj1fst : j1 ≫ fst X P = 𝟙 X := by
    dsimp only [j1]
    rw [lift_fst]
  have hj0fst : j0 ≫ fst X P = 𝟙 X := by
    dsimp only [j0]
    rw [lift_fst]
  have hj1snd : j1 ≫ snd X P = toUnit X ≫ e1 := by
    dsimp only [j1]
    rw [lift_snd]
  have hj0snd : j0 ≫ snd X P = toUnit X ≫ e₀ := by
    dsimp only [j0]
    rw [lift_snd]
  have hfac : i = (MonoidalCategory.rightUnitor Zover).hom ≫
      Over.homMk Z.subschemeι rfl ≫ j0 := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [i, j0]
      simp only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id,
        CartesianMonoidalCategory.rightUnitor_hom]
    · dsimp only [i, j0]
      simp only [Category.assoc, tensorHom_snd, lift_snd]
      rw [show snd Zover (𝟙_ (Over B)) =
          (MonoidalCategory.rightUnitor Zover).hom ≫ Over.homMk Z.subschemeι rfl ≫
            toUnit X from SemiCartesianMonoidalCategory.toUnit_unique _ _]
      simp only [Category.assoc]
  have hzred : AlgebraicGeometry.IsReduced Zover.left := by
    dsimp only [Zover]
    exact inferInstanceAs (AlgebraicGeometry.IsReduced Z.subscheme)
  haveI : AlgebraicGeometry.IsReduced (Zover ⊗ 𝟙_ (Over B)).left :=
    @isReduced_of_isOpenImmersion _ _ (MonoidalCategory.rightUnitor Zover).hom.left _ hzred
  have hsupp : C.support = TopologicalSpace.Closeds.closure (Set.range i.left) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.support_ker_eq_closure_range i.left
  have hj1sndL : j1.left ≫ (snd X P).left = (toUnit X).left ≫ e1.left := by
    simpa using congrArg Over.Hom.left hj1snd
  have hisnd : i ≫ snd X P = snd Zover (𝟙_ (Over B)) ≫ e₀ := by
    dsimp only [i]
    rw [tensorHom_snd]
  have hisndL : i.left ≫ (snd X P).left =
      (snd Zover (𝟙_ (Over B))).left ≫ e₀.left := by
    simpa using congrArg Over.Hom.left hisnd
  have hfacL : i.left = (MonoidalCategory.rightUnitor Zover).hom.left ≫
      Z.subschemeι ≫ j0.left := by
    simpa using congrArg Over.Hom.left hfac
  have hfstj0L : j0.left ≫ (fst X P).left = 𝟙 X.left := by
    simpa using congrArg Over.Hom.left hj0fst
  -- The standard chart D₊(X₁) of ℙ¹, pulled back to `Y`.
  set π := pullback.snd (terminal.from B)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)))) with hπdef
  set Dc : Y.left.Opens := (snd X P).left ⁻¹ᵁ
    (π ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
      (MvPolynomial.X 1)) with hDcdef
  have step0 : (e₀.left ≫ π) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
        (MvPolynomial.X 1) = ⊥ := by
    dsimp only [e₀]
    rw [hπdef, scalingActionEndpoint_preimage_basicOpen 0 1]
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Scheme.basicOpen_zero]
  have step1 : (e1.left ≫ π) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
        (MvPolynomial.X 1) = ⊤ := by
    dsimp only [e1]
    rw [hπdef, scalingActionEndpoint_preimage_basicOpen 1 1]
    rw [ite_eq_left rfl, Scheme.basicOpen_one]
  have hDc1 : j1.left ⁻¹ᵁ Dc = ⊤ := by
    rw [hDcdef, ← Scheme.Hom.comp_preimage, hj1sndL, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage e1.left π
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
          (MvPolynomial.X 1)), step1, Scheme.Hom.preimage_top]
  have hDci : i.left ⁻¹ᵁ Dc = ⊥ := by
    rw [hDcdef, ← Scheme.Hom.comp_preimage, hisndL, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage e₀.left π
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
          (MvPolynomial.X 1)), step0, Scheme.Hom.preimage_bot]
  have hsuppSet : (C.support : Set Y.left) = closure (Set.range i.left) := by
    rw [hsupp]
    rfl
  -- The closure of the center image lies outside the pulled-back chart.
  have hsubset_snd : closure (Set.range i.left) ⊆ (Dc : Set Y.left)ᶜ := by
    apply closure_minimal _ Dc.isOpen.isClosed_compl
    rintro _ ⟨t, rfl⟩
    show i.left t ∉ (Dc : Set Y.left)
    intro ht
    have ht' : t ∈ (i.left ⁻¹ᵁ Dc : Set _) := ht
    rw [hDci] at ht'
    exact absurd ht' (by simp)
  -- The closure of the center image lies over the support of `Z`.
  have hsubset_fst : closure (Set.range i.left) ⊆
      (fst X P).left ⁻¹' (Z.support : Set X.left) := by
    apply closure_minimal _ (Z.support.isClosed.preimage (fst X P).left.continuous)
    rintro _ ⟨t, rfl⟩
    have hpt : (fst X P).left (i.left t) =
        Z.subschemeι ((MonoidalCategory.rightUnitor Zover).hom.left t) := by
      rw [hfacL]
      simp only [Scheme.Hom.comp_apply]
      rw [← Scheme.Hom.comp_apply, hfstj0L]
      rfl
    show (fst X P).left (i.left t) ∈ (Z.support : Set X.left)
    rw [hpt, ← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  -- Conversely, `j0` over the support of `Z` lands in the center image closure.
  have hZtoC : ∀ x ∈ (Z.support : Set X.left), j0.left x ∈ (C.support : Set Y.left) := by
    intro x hx
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨z, hz⟩ := hx
    rw [hsuppSet]
    apply subset_closure
    refine ⟨(MonoidalCategory.rightUnitor Zover).inv.left z, ?_⟩
    have hρ : (MonoidalCategory.rightUnitor Zover).inv.left ≫
        (MonoidalCategory.rightUnitor Zover).hom.left = 𝟙 Zover.left := by
      simpa using congrArg Over.Hom.left (MonoidalCategory.rightUnitor Zover).inv_hom_id
    have hpt : (MonoidalCategory.rightUnitor Zover).hom.left
        ((MonoidalCategory.rightUnitor Zover).inv.left z) = z := by
      rw [← Scheme.Hom.comp_apply, hρ]
      rfl
    rw [hfacL]
    simp only [Scheme.Hom.comp_apply]
    rw [hpt, ← hz]
  constructor
  · ext x
    constructor
    · intro _
      exact TopologicalSpace.Opens.mem_top x
    · intro _
      show j1.left x ∈ U
      have hxDc : j1.left x ∈ (Dc : Set Y.left) := by
        have hmem : x ∈ (j1.left ⁻¹ᵁ Dc : Set X.left) := by
          rw [hDc1]
          exact TopologicalSpace.Opens.mem_top x
        exact hmem
      intro hxU
      have hxC : j1.left x ∈ (C.support : Set Y.left) := by
        have := hxU
        dsimp only [U] at this
        exact this
      exact (hsubset_snd (hsuppSet ▸ hxC)) hxDc
  · ext x
    show (j0.left x ∈ U) ↔ x ∈ XminusZ
    constructor
    · intro hxU hxZ
      have hxC : j0.left x ∈ (C.support : Set Y.left) := hZtoC x hxZ
      have hxU' : j0.left x ∈ U := hxU
      dsimp only [U] at hxU'
      exact hxU' hxC
    · intro hx hxC
      have hxZ : x ∈ (Z.support : Set X.left) := by
        have h1 : j0.left x ∈ closure (Set.range i.left) := hsuppSet ▸ hxC
        have h2 := hsubset_fst h1
        have hpt : (fst X P).left (j0.left x) = x := by
          rw [← Scheme.Hom.comp_apply, hfstj0L]
          rfl
        rw [← hpt]
        exact h2
      exact hx hxZ

end HodgeAtoms
