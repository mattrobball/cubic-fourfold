module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality

import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.FieldExtensionCodimension
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionFactorSelfIntersection

public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology Stacks.Chow
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

/-- Represent a class and its Gysin image by the same operational class. -/
theorem bigJFixed_gysin_operational (X X' : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (a : TauCeti.AlgebraicGeometry.Chow.ChowGroup X'.left (k' : ℤ))
    (b : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ))
    (hγ : chowGroupToCodimension X.hom k c (tauCeti_chowEquiv X.hom k b) =
      Stacks.Chow.codimensionGysin X.hom X'.hom (Over.w f) c
        (chowGroupToCodimension X'.hom k' c (tauCeti_chowEquiv X'.hom k' a))) :
    ∃ α : Stacks.Chow.chowCohomologyComponent C₀ G₀ X'.hom c,
      Stacks.Chow.chowGroupDegreeEquiv C₀ X'.hom
        (show (m' : ℤ) - c = k' by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X'.hom m' c α) = tauCeti_chowEquiv X'.hom k' a ∧
      Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)) = tauCeti_chowEquiv X.hom k b := by
  have hd := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.hom
  have hd' := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m' X'.hom
  have hk : (m : ℤ) - c = k := by omega
  have hk' : (m' : ℤ) - c = k' := by omega
  obtain ⟨α, hα⟩ := capFundamentalClassSurjective ℂ X'.hom m' hd' c
    ((chowGroupDegreeEquiv C₀ X'.hom hk').symm (tauCeti_chowEquiv X'.hom k' a))
  have ha := (chowGroupDegreeEquiv C₀ X'.hom hk').eq_symm_apply.mp hα
  refine ⟨α, ha, ?_⟩
  apply chowGroupToCodimension_injective_of_relativeDimension X.hom hd
    (m := k) (c := c) hk.symm
  rw [hγ, ← ha]
  funext d
  by_cases hd₀ : d = m
  swap
  · have := isEmpty_dimPart_of_relativeDimension X.hom hd hd₀
    exact (subsingleton_chowGroup_of_isEmpty _ _ _).elim _ _
  subst d
  rw [chowGroupToCodimension_apply_of_eq _ _ _ _ _ hk.symm,
    chowGroupRestrict_chowGroupDegreeEquiv, chowGroupDegreeEquiv_chowGroupDegreeEquiv,
    chowGroupDegreeEquiv_self]
  refine (chowGroupDimPartPieceEquiv X.hom X'.hom (f := f.left) m (m - (c : ℤ))).injective
    (funext fun e => ?_)
  obtain ⟨e⟩ := e
  rw [chowGroupDimPartPieceEquiv_apply, chowGroupDimPartPieceEquiv_apply,
    chowGroupRestrict_codimensionGysin X.hom X'.hom (Over.w f)]
  by_cases he : e = m'
  swap
  · have h0 := isEmpty_dimPart_of_relativeDimension X'.hom hd' he
    have : IsEmpty (dimPartPiece X.hom X'.hom f.left m e).toScheme :=
      ⟨fun x => h0.false (dimPartPieceHom X.hom X'.hom f.left m e x)⟩
    exact (subsingleton_chowGroup_of_isEmpty _ _ _).elim _ _
  subst e
  have hres := chowGroupRestrict_capFundamentalClass_restrictionOfEq (C := C₀) X'.hom X'.hom
    (partBase X'.hom m') (𝟙 _) (Category.id_comp _) (dimPart X'.hom m').ι rfl m'
    (schemeDeltaDimension_le_of_relativeDimension X'.hom hd') c α
  rw [chowCohomologyRestrictionOfEq_id] at hres
  rw [chowGroupToCodimension_apply_of_eq _ _ _ _ _ hk'.symm,
    chowGroupRestrict_chowGroupDegreeEquiv, chowGroupDegreeEquiv_chowGroupDegreeEquiv,
    chowGroupDegreeEquiv_self, hres,
    eq_of_heq (dimPartPieceGysin_chowCohomologyCapFundamentalClass X.hom X'.hom
      (Over.w f) m m' c _)]
  rw [chowGroupRestrict_capFundamentalClass_restrictionOfEq (C := C₀) X'.hom X.hom
    (partBase X.hom m) f.left (Over.w f) _ rfl m
    (schemeDeltaDimension_le_of_relativeDimension X.hom hd),
    chowGroupRestrict_capFundamentalClass_restrictionOfEq (C := C₀) X'.hom (partBase X.hom m)
      _ _ _ _ rfl m (schemeDeltaDimension_le_of_relativeDimension _
        (relativeDimension_partBase X.hom m))]
  congr 1
  have hh := dimPartPieceHom_comp_partBase X.hom X'.hom (Over.w f) m m'
  rw [chowCohomologyRestrictionOfEq_restrictionOfEq (C := C₀) X'.hom
    (partBase X'.hom m') _ ((dimPart X'.hom m').ι ≫ 𝟙 _) _ _ hh
    (by rw [Category.comp_id, Category.assoc]; exact hh)]
  refine Stacks.Chow.chowCohomologyRestrictionOfEq_congr _ _ ?_ _ _ _ _
  rw [Category.comp_id, dimPartPieceHom_ι]

end HodgeAtoms
