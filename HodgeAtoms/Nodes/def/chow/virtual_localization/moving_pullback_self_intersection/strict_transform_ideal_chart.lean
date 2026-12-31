module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal.api
public import Hironaka.Scheme.BlowUp.InverseImage
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Manifold.BlowUp.Transform.GermIso
public import Hironaka.Algebra.ColonPow
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Ideal.extendedReesAlgebra

namespace HodgeAtoms

/-- On an affine chart of the deformation space of an ideal sheaf, the section of the strict
transform ideal over the chart is the saturation of the pulled-back ideal by the parameter,
identified inside the extended Rees algebra. -/
theorem strictTransformIdeal_comap_chart_ideal_top
    {k : Type u} [Field k] {X : Scheme.{u}}
    (I V : X.IdealSheafData) (U : X.affineOpens)
    (c : Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra) ⟶
      (Scheme.IdealSheafData.deformationSpace I).left)
    (hc : IsPullback c
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1)
        ↥(I.ideal U).extendedReesAlgebra)))
      ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X)) U.2.fromSpec)
    (hcoord : ∀ i : PUnit.{u + 1},
      ((c ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
        (AffineSpace.coord X i)) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv
          (tInv (I.ideal U))) :
    (strictTransformIdeal I V |>.comap c).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv.hom
        (⨆ i : ℕ,
          (Ideal.map (algebraMap Γ(X, U.1)
              ↥(I.ideal U).extendedReesAlgebra) (V.ideal U)).colon
            {tInv (I.ideal U) ^ i}) := by
  classical
  have hpresheafTop : ∀ (Y : Scheme.{u}),
      Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 Γ(Y, ⊤) := by
    intro Y
    rw [show homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤) = 𝟙 (⊤ : Y.Opens) from
      Subsingleton.elim _ _]
    simp
  have hofIdealTop : ∀ (Y : Scheme.{u}) [IsAffine Y] (M : Ideal Γ(Y, ⊤)),
      (Scheme.IdealSheafData.ofIdealTop M).ideal ⟨⊤, isAffineOpen_top Y⟩ = M := by
    intro Y _ M
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    have h := hpresheafTop Y
    simp only at h ⊢
    rw [h]
    simp
  have hprincipal : ∀ (Y : Scheme.{u}) [IsAffine Y] (h : Γ(Y, ⊤)),
      (Scheme.IdealSheafData.principal h).ideal ⟨⊤, isAffineOpen_top Y⟩ =
        Ideal.span {h} := by
    intro Y _ h
    rw [Scheme.IdealSheafData.principal_ideal]
    have hmap := hpresheafTop Y
    simp only at hmap ⊢
    rw [hmap]
    simp
  let d := Scheme.IdealSheafData.deformationSpace I
  let π : d.left ⟶ X := d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  let R := Γ(X, U.1)
  let J : Ideal R := I.ideal U
  let q : Ideal R := V.ideal U
  let B := ↥J.extendedReesAlgebra
  let φ : CommRingCat.of R ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (algebraMap R B)
  let e : B ≃+* Γ(Spec (CommRingCat.of B), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm
  have hcOI : IsOpenImmersion c :=
    MorphismProperty.of_isPullback hc.flip (IsAffineOpen.isOpenImmersion_fromSpec U.2)
  have hcπ : c ≫ π = Spec.map φ ≫ U.2.fromSpec := hc.w
  have hV1 : V.comap (c ≫ π) = (V.comap U.2.fromSpec).comap (Spec.map φ) := by
    rw [hcπ, Scheme.IdealSheafData.comap_comp]
  have hV_fromSpec : (V.comap U.2.fromSpec).ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom q := by
    rw [Scheme.IdealSheafData.comap_fromSpec]
    exact hofIdealTop _ _
  have hV_ideal : (V.comap (c ≫ π)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
        (Ideal.map (algebraMap R B) q) := by
    rw [hV1]
    rw [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen
      (I := V.comap U.2.fromSpec) (f := Spec.map φ)
      (U := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩)
      (V := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩) le_top]
    rw [show (Spec.map φ).appLE (⊤ : (Spec (CommRingCat.of R)).Opens)
        (⊤ : (Spec (CommRingCat.of B)).Opens) le_top = (Spec.map φ).appTop from
      Stacks.Descent.appLE_top_top _ _]
    rw [hV_fromSpec]
    rw [Scheme.IdealSheafData.appTop_Spec_map φ]
    simp only [CommRingCat.hom_comp, Ideal.map_map]
    have hri : ∀ x : R,
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x) = x := by
      intro x
      have h := congrArg
        (fun f : (CommRingCat.of R) ⟶ (CommRingCat.of R) => f.hom x)
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
        RingHom.id_apply] using h
    congr 1
    ext x
    simp only [RingHom.comp_apply]
    rw [hri x]
    rfl
  have hpinv : (Scheme.IdealSheafData.principal
      (c.appTop (deformationSpaceParam I))).IsInvertible := by
    have h := deformationSpaceParamIdeal_isInvertible I
    have h2 := Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion c h
    rw [deformationSpaceParamIdeal_eq I] at h2
    rw [Scheme.IdealSheafData.comap_principal] at h2
    exact h2
  have hprincTop : (Scheme.IdealSheafData.principal
      (c.appTop (deformationSpaceParam I))).ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩ =
      Ideal.span {c.appTop (deformationSpaceParam I)} :=
    hprincipal _ _
  have he : c.appTop (deformationSpaceParam I) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (tInv J) := by
    rw [deformationSpaceParam_eq I]
    change c.appTop (d.hom.appTop (AffineSpace.coord X PUnit.unit)) = _
    have hcapp : (c ≫ d.hom).appTop = d.hom.appTop ≫ c.appTop :=
      Scheme.Hom.comp_appTop c d.hom
    have hcapp' : (c ≫ d.hom).appTop (AffineSpace.coord X PUnit.unit) =
        c.appTop (d.hom.appTop (AffineSpace.coord X PUnit.unit)) := by
      rw [hcapp]
      rfl
    exact hcapp'.symm.trans (hcoord PUnit.unit)
  rw [strictTransformIdeal_comap_chart I V U c hc]
  rw [Scheme.IdealSheafData.ideal_saturate_of_isInvertible _ hpinv
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of B))⟩
    (c.appTop (deformationSpaceParam I)) hprincTop]
  rw [hV_ideal]
  rw [he]
  rw [Ideal.map_iSup]
  refine iSup_congr fun i => ?_
  have hf : (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom = (e : B →+* _) := rfl
  change ((Ideal.map e (Ideal.map (algebraMap R B) q)).colon {e (tInv J) ^ i}) =
    Ideal.map e ((Ideal.map (algebraMap R B) q).colon {tInv J ^ i})
  symm
  rw [← Ideal.colon_coe_span_singleton_pow (Ideal.map (algebraMap R B) q) (tInv J) i]
  rw [← Ideal.colon_coe_span_singleton_pow
    (Ideal.map e (Ideal.map (algebraMap R B) q)) (e (tInv J)) i]
  have hp : Ideal.span {e (tInv J)} =
      Ideal.map e (Ideal.span {tInv J}) := by
    rw [Ideal.map_span]
    simp
  rw [hp]
  exact Ideal.map_colon_pow_equiv e (Ideal.map (algebraMap R B) q)
    (Ideal.span {tInv J}) i

end HodgeAtoms
