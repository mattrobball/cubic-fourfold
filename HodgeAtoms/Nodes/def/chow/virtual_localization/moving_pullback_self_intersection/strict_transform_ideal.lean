module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_space.api
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Hironaka.Scheme.BlowUp.Transform
public import Hironaka.Scheme.IdealSheaf.Defs
public import Hironaka.Scheme.BlowUpSequence.PullbackInduced
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Resolution.Algebraic.MaximalContact.Existence
public import Hironaka.Resolution.Algebraic.MaximalContact.Principal
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership

/-!
# The strict transform ideal on the deformation space of an ideal sheaf

On a scheme `X` with an ideal sheaf `I` (the centre) and an ideal sheaf `V` (the closed
subscheme to be transformed), let `d = deformationSpace I` over `𝔸¹_X`.  The parameter
`t` is a global section of `d.left`, the ideal sheaf `K = principal t` is invertible, and
the strict transform ideal is `(V.comap π).saturate K`, where `π : d.left ⟶ X` is the
projection.  On every affine chart `Spec B ⟶ d.left` this is the saturation of the pullback
of `V` by the parameter, and saturation commutes with flat base change.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Ideal.extendedReesAlgebra
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The parameter section of the deformation space of an ideal sheaf on a scheme. -/
noncomputable def deformationSpaceParam {X : Scheme.{u}} (I : X.IdealSheafData) :
    Γ((Scheme.IdealSheafData.deformationSpace I).left, ⊤) :=
  (Scheme.IdealSheafData.deformationSpace I).hom.appTop
    (AffineSpace.coord X PUnit.unit)

/-- Unfolding equation for the parameter section of a deformation space. -/
theorem deformationSpaceParam_eq {X : Scheme.{u}} (I : X.IdealSheafData) :
    deformationSpaceParam I =
      (Scheme.IdealSheafData.deformationSpace I).hom.appTop
        (AffineSpace.coord X PUnit.unit) := by
  rfl

/-- The parameter ideal sheaf on the deformation space of an ideal sheaf. -/
noncomputable def deformationSpaceParamIdeal {X : Scheme.{u}} (I : X.IdealSheafData) :
    (Scheme.IdealSheafData.deformationSpace I).left.IdealSheafData :=
  Scheme.IdealSheafData.principal (deformationSpaceParam I)

/-- The strict transform ideal of a closed subscheme `V` of the base in the deformation space
of an ideal sheaf `I`. -/
noncomputable def strictTransformIdeal {X : Scheme.{u}} (I V : X.IdealSheafData) :
    (Scheme.IdealSheafData.deformationSpace I).left.IdealSheafData :=
  (V.comap ((Scheme.IdealSheafData.deformationSpace I).hom ≫
      (𝔸(PUnit.{u + 1}; X) ↘ X))).saturate (deformationSpaceParamIdeal I)

/-- The parameter ideal of a deformation space is invertible. -/
theorem deformationSpaceParamIdeal_isInvertible {X : Scheme.{u}} (I : X.IdealSheafData) :
    (deformationSpaceParamIdeal I).IsInvertible := by
  classical
  let d := Scheme.IdealSheafData.deformationSpace I
  let π : d.left ⟶ X := d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  choose c hc hcoord using fun U : X.affineOpens =>
    Scheme.IdealSheafData.exists_deformationSpace_chart I U
  have hoi : ∀ U : X.affineOpens, IsOpenImmersion (c U) := fun U =>
    MorphismProperty.of_isPullback (hc U).flip
      (IsAffineOpen.isOpenImmersion_fromSpec U.2)
  have hcov : ∀ z : d.left, ∃ U : X.affineOpens, z ∈ (c U).opensRange := by
    intro z
    obtain ⟨W, hW, hzW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := π z) (U := ⊤) trivial
    let U : X.affineOpens := ⟨W, hW⟩
    have hzrange : π z ∈ Set.range U.2.fromSpec := by
      rw [U.2.range_fromSpec]
      exact hzW
    obtain ⟨w, hw⟩ := hzrange
    obtain ⟨w', hw', -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := π) (g := U.2.fromSpec) z w hw.symm
    refine ⟨U, ?_⟩
    refine ⟨(hc U).isoPullback.inv w', ?_⟩
    rw [← Scheme.Hom.comp_apply, (hc U).isoPullback_inv_fst]
    exact hw'
  have hchart : ∀ U : X.affineOpens,
      ((deformationSpaceParamIdeal I).comap (c U)).IsInvertible := by
    intro U
    change ((Scheme.IdealSheafData.principal (deformationSpaceParam I)).comap (c U)).IsInvertible
    rw [Scheme.IdealSheafData.comap_principal]
    let B := ↥(I.ideal U).extendedReesAlgebra
    have hg : (c U).appTop (deformationSpaceParam I) ∈
        nonZeroDivisors Γ(Spec (CommRingCat.of B), ⊤) := by
      have hcoordU : ∀ i : PUnit.{u + 1},
          (c U ≫ d.hom).appTop (AffineSpace.coord X i) =
            (Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U)) :=
        hcoord U
      have hval : (c U).appTop (deformationSpaceParam I) =
          (Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U)) := by
        have h := hcoordU PUnit.unit
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
        exact h
      rw [hval]
      rw [mem_nonZeroDivisors_iff]
      have hreg : IsSMulRegular Γ(Spec (CommRingCat.of B), ⊤)
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv
            (tInv (I.ideal U))) := by
        apply isSMulRegular_of_germ
        intro x
        exact isSMulRegular_germ_Spec (A := CommRingCat.of B) (tInv (I.ideal U))
          (by simpa using isSMulRegular_tInv (I.ideal U)) x
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have h0 : ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U))) •
            x = ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U))) • 0 := by
          simpa [smul_eq_mul] using hx
        simpa using hreg h0
      · rw [mul_comm] at hx
        have h0 : ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U))) •
            x = ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (tInv (I.ideal U))) • 0 := by
          simpa [smul_eq_mul] using hx
        simpa using hreg h0
    exact isInvertible_ofIdealTop_span_singleton (X := Spec (CommRingCat.of B)) hg
  haveI : ∀ U : X.affineOpens, IsOpenImmersion (c U) := hoi
  exact Scheme.IdealSheafData.IsInvertible.of_forall_comap_isOpenImmersion
    (J := deformationSpaceParamIdeal I)
    (Z := fun U : X.affineOpens =>
      Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra))
    (j := c) hcov hchart

/-- On an affine chart of the deformation space, the strict transform ideal is the saturation
of the pulled-back ideal by the pulled-back parameter, by flat base change. -/
theorem strictTransformIdeal_comap_chart {X : Scheme.{u}} (I V : X.IdealSheafData)
    (U : X.affineOpens)
    (c : Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra) ⟶
      (Scheme.IdealSheafData.deformationSpace I).left)
    (hc : IsPullback c
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1)
        ↥(I.ideal U).extendedReesAlgebra)))
      ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X)) U.2.fromSpec) :
    (strictTransformIdeal I V).comap c =
      ((V.comap (c ≫ ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X)))).saturate
        (Scheme.IdealSheafData.principal (c.appTop (deformationSpaceParam I)))) := by
  let d := Scheme.IdealSheafData.deformationSpace I
  let π : d.left ⟶ X := d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  have : IsOpenImmersion c := by
    have h := MorphismProperty.of_isPullback hc.flip
      (IsAffineOpen.isOpenImmersion_fromSpec U.2)
    exact h
  rw [strictTransformIdeal]
  change (((V.comap π).saturate (deformationSpaceParamIdeal I)).comap c) = _
  rw [AlgebraicGeometry.saturate_comap_of_flat c (V.comap π)
    (deformationSpaceParamIdeal_isInvertible I)]
  rw [← Scheme.IdealSheafData.comap_comp V c π]
  rw [show deformationSpaceParamIdeal I =
      Scheme.IdealSheafData.principal (deformationSpaceParam I) from rfl]
  rw [Scheme.IdealSheafData.comap_principal]

/-- Saturation commutes with flat base change, so two flat maps into the deformation space
with equal pulled-back closed subscheme and equal pulled-back parameter give equal pullbacks of
the strict transform ideal. -/
theorem strictTransformIdeal_comap_eq_of_flat {X : Scheme.{u}} (I V : X.IdealSheafData)
    {S : Scheme.{u}} (f g : S ⟶ (Scheme.IdealSheafData.deformationSpace I).left)
    [Flat f] [Flat g]
    (hV : V.comap (f ≫ ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X))) =
      V.comap (g ≫ ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X))))
    (ht : f.appTop (deformationSpaceParam I) = g.appTop (deformationSpaceParam I)) :
    (strictTransformIdeal I V).comap f = (strictTransformIdeal I V).comap g := by
  let d := Scheme.IdealSheafData.deformationSpace I
  let π : d.left ⟶ X := d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  have hK := deformationSpaceParamIdeal_isInvertible I
  rw [strictTransformIdeal]
  change (((V.comap π).saturate (deformationSpaceParamIdeal I)).comap f) =
    (((V.comap π).saturate (deformationSpaceParamIdeal I)).comap g)
  rw [AlgebraicGeometry.saturate_comap_of_flat f (V.comap π) hK]
  rw [AlgebraicGeometry.saturate_comap_of_flat g (V.comap π) hK]
  rw [← Scheme.IdealSheafData.comap_comp V f π]
  rw [← Scheme.IdealSheafData.comap_comp V g π]
  rw [show deformationSpaceParamIdeal I =
      Scheme.IdealSheafData.principal (deformationSpaceParam I) from rfl]
  rw [Scheme.IdealSheafData.comap_principal, Scheme.IdealSheafData.comap_principal]
  rw [hV, ht]

end HodgeAtoms
