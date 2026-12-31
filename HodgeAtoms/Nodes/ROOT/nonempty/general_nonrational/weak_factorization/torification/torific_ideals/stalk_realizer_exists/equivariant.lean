module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Monoidal.Mod
import HodgeAtoms.Nodes.«def».gm_weight_function.unit_of_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Equivariance of the glued weight ideal

Over `G_m × V` with `V` affine, the two pullbacks of the ideal spanned by the functions of weight
`c` agree, since the action pullback of such a function is a unit times its projection pullback.
An ideal sheaf that is of this form over every affine open of the quotient is therefore equivariant.
-/

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section General

universe u

/-- On an affine scheme with an action of the multiplicative group, the ideal spanned by the
functions of weight `c` has the same pullback along the action and along the projection. -/
private theorem comap_smul_span_weight (K : Type u) [Field K] (V : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] [ModObj (multiplicativeGroupScheme K).X V] (c : ℤ) :
    (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {a : Γ(V.left, ⊤) | IsWeightFunction K V c a})).comap
          (γ[(multiplicativeGroupScheme K).X, V]).left =
      (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {a : Γ(V.left, ⊤) | IsWeightFunction K V c a})).comap
          (snd (multiplicativeGroupScheme K).X V).left := by
  obtain ⟨w, hw⟩ := exists_unit_smul_appTop K V c
  rw [Stacks.IdealSheaf.comap_ofIdealTop, Stacks.IdealSheaf.comap_ofIdealTop]
  congr 1
  rw [Ideal.map_span, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨a, ha, rfl⟩
    have h1 := Ideal.mul_mem_left _ (w : Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤))
      (Ideal.subset_span (Set.mem_image_of_mem
        (snd (multiplicativeGroupScheme K).X V).left.appTop.hom ha))
    exact (hw a ha).symm ▸ h1
  · rintro _ ⟨a, ha, rfl⟩
    have h1 := Ideal.mul_mem_left _
      ((w⁻¹ : Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤)ˣ) :
        Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤))
      (Ideal.subset_span (Set.mem_image_of_mem
        (γ[(multiplicativeGroupScheme K).X, V]).left.appTop.hom ha))
    have h2 : ((w⁻¹ : Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤)ˣ) :
        Γ(((multiplicativeGroupScheme K).X ⊗ V).left, ⊤)) *
          (γ[(multiplicativeGroupScheme K).X, V]).left.appTop a =
        (snd (multiplicativeGroupScheme K).X V).left.appTop a := by
      rw [hw a ha, Units.inv_mul_cancel_left]
    exact h2 ▸ h1

/-- Invariance of an ideal sheaf may be checked after restricting the action along an isomorphism of
groups. -/
private theorem comap_smul_eq_of_scalarRestriction {S : Scheme.{u}} {G G' : Over S} [MonObj G]
    [MonObj G'] (φ : G ⟶ G') [IsMonHom φ] [IsIso φ] (V : Over S) [ModObj G' V]
    (I : V.left.IdealSheafData)
    (h : I.comap (Mod.scalarRestriction φ V).smul.left = I.comap (snd G V).left) :
    I.comap (γ[G', V]).left = I.comap (snd G' V).left := by
  have h1 : (Mod.scalarRestriction φ V).smul = (φ ▷ V) ≫ γ[G', V] :=
    Mod.scalarRestriction_smul φ V
  have h2 : snd G V = (φ ▷ V) ≫ snd G' V := (whiskerRight_snd φ V).symm
  have h3 : ∀ J : (G' ⊗ V).left.IdealSheafData,
      (J.comap (φ ▷ V).left).comap (inv (φ ▷ V)).left = J := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, IsIso.inv_hom_id]
    exact Scheme.IdealSheafData.comap_id J
  rw [h1, h2, Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp] at h
  rw [← h3 (I.comap (γ[G', V]).left), h, h3]

end General

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- An ideal sheaf restricting over every affine open of the quotient to the span of the
weight-`c` functions is equivariant. -/
theorem equivariant_of_comap_eq_span_weight {B : Scheme}
    (b : B ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
    {Q : Over (Spec (CommRingCat.of K))} (pi : Over.mk b ⟶ Q)
    (hpi_aff : IsAffineHom pi.left)
    (actT : ∀ T : Q.left.affineOpens,
      ModObj 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b)))
    (hactT : ∀ T : Q.left.affineOpens, letI := actT T
      IsModHom 𝐆 (Over.homMk (pi.left ⁻¹ᵁ T.val).ι rfl :
        Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b) ⟶ Over.mk b))
    (c : ℤ) {J : B.IdealSheafData}
    (hJ : ∀ T : Q.left.affineOpens, letI := actT T
      J.comap (pi.left ⁻¹ᵁ T.val).ι = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {a : Γ((pi.left ⁻¹ᵁ T.val).toScheme, ⊤) |
          @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b))
            (Mod.scalarRestriction (gmHom).hom.hom _) c a})) :
    J.comap (γ[𝐆, Over.mk b]).left = J.comap (snd 𝐆 (Over.mk b)).left := by
  classical
  let P : Q.left.affineOpens → Over 𝐒 := fun T => Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b)
  let κ : ∀ T, P T ⟶ Over.mk b := fun T => Over.homMk (pi.left ⁻¹ᵁ T.val).ι rfl
  have hop : ∀ T, IsOpenImmersion (κ T).left := fun T =>
    inferInstanceAs (IsOpenImmersion (pi.left ⁻¹ᵁ T.val).ι)
  let 𝒰 : (𝐆 ⊗ Over.mk b).left.OpenCover :=
    Scheme.Cover.mkOfCovers Q.left.affineOpens (fun T => (𝐆 ⊗ P T).left)
      (fun T => (𝐆 ◁ κ T).left)
      (fun w => by
        obtain ⟨T, hT, hw, -⟩ := exists_isAffineOpen_mem_and_subset (X := Q.left)
          (x := pi.left ((snd 𝐆 (Over.mk b)).left w)) (U := ⊤) trivial
        have := hop ⟨T, hT⟩
        refine ⟨⟨T, hT⟩, (whiskerLeft_isOpenImmersion_range 𝐆 (κ ⟨T, hT⟩)).2 w ?_⟩
        exact ⟨⟨_, hw⟩, rfl⟩)
      (fun T => by
        have := hop T
        exact (whiskerLeft_isOpenImmersion_range 𝐆 (κ T)).1)
  refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 fun T => ?_
  change Q.left.affineOpens at T
  change (J.comap (γ[𝐆, Over.mk b]).left).comap (𝐆 ◁ κ T).left =
    (J.comap (snd 𝐆 (Over.mk b)).left).comap (𝐆 ◁ κ T).left
  let : ModObj 𝐆 (P T) := actT T
  have hκ : γ[𝐆, P T] ≫ κ T = (𝐆 ◁ κ T) ≫ γ[𝐆, Over.mk b] := (hactT T).1
  have h1 : (𝐆 ◁ κ T).left ≫ (γ[𝐆, Over.mk b]).left = (γ[𝐆, P T]).left ≫ (κ T).left :=
    congrArg Over.Hom.left hκ.symm
  have h2 : (𝐆 ◁ κ T).left ≫ (snd 𝐆 (Over.mk b)).left = (snd 𝐆 (P T)).left ≫ (κ T).left :=
    congrArg Over.Hom.left (whiskerLeft_snd 𝐆 (κ T))
  have hJT : J.comap (κ T).left = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {a : Γ((P T).left, ⊤) |
        @IsWeightFunction K _ (P T) (Mod.scalarRestriction (gmHom).hom.hom _) c a}) := hJ T
  have haff : IsAffine (P T).left := hpi_aff.isAffine_preimage _ T.property
  have hiso : IsIso (gmHom) := isIso_gmToSplit K
  have hiso' : IsIso (gmHom).hom.hom := inferInstance
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1, h2,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJT]
  refine comap_smul_eq_of_scalarRestriction (gmHom).hom.hom (P T) _ ?_
  let : ModObj (multiplicativeGroupScheme K).X (P T) := Mod.scalarRestriction (gmHom).hom.hom _
  exact comap_smul_span_weight K (P T) c

end HodgeAtoms
