module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_flat_chart
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceAssembly.ZeroSchemePieces
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceRestriction

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Ideal.extendedReesAlgebra
open HodgeAtoms

namespace HodgeAtoms

/-- On a scheme over a field, the closed subscheme cut out by the strict transform ideal in the
deformation space of an ideal sheaf maps flatly to the affine line. -/
theorem flat_strictTransformIdeal_subscheme
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I V : X.IdealSheafData) :
    Flat ((strictTransformIdeal I V).subschemeι ≫
      (Scheme.IdealSheafData.deformationSpace I).hom ≫
        AffineSpace.map PUnit.{u + 1} f) := by
  classical
  let d := Scheme.IdealSheafData.deformationSpace I
  let K := strictTransformIdeal I V
  let g : d.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
    d.hom ≫ AffineSpace.map PUnit.{u + 1} f
  let c : ∀ U : X.affineOpens,
      Spec (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra) ⟶ d.left :=
    fun U => Classical.choose (Scheme.IdealSheafData.exists_deformationSpace_chart I U)
  have hc : ∀ U : X.affineOpens,
      IsPullback (c U)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1)
          ↥(I.ideal U).extendedReesAlgebra)))
        ((Scheme.IdealSheafData.deformationSpace I).hom ≫
          (𝔸(PUnit.{u + 1}; X) ↘ X)) U.2.fromSpec :=
    fun U => (Classical.choose_spec (Scheme.IdealSheafData.exists_deformationSpace_chart I U)).1
  have hcoord : ∀ U : X.affineOpens, ∀ i : PUnit.{u + 1},
      ((c U ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
        (AffineSpace.coord X i)) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥(I.ideal U).extendedReesAlgebra)).inv
          (tInv (I.ideal U)) :=
    fun U =>
      (Classical.choose_spec (Scheme.IdealSheafData.exists_deformationSpace_chart I U)).2
  have hcOI : ∀ U : X.affineOpens, IsOpenImmersion (c U) := by
    intro U
    exact MorphismProperty.of_isPullback (hc U).flip
      (IsAffineOpen.isOpenImmersion_fromSpec U.2)
  have hcover : ∀ z : K.subscheme, ∃ U : X.affineOpens,
      ∃ w : (K.comap (c U)).subscheme,
        Stacks.Chow.comapSubschemeMap K (c U) w = z := by
    intro z
    let x0 : d.left := K.subschemeι z
    let π : d.left ⟶ X := d.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
    obtain ⟨W, hW, hxW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := π x0) (U := ⊤) trivial
    let U : X.affineOpens := ⟨W, hW⟩
    have hxrange : π x0 ∈ Set.range U.2.fromSpec := by
      rw [U.2.range_fromSpec]
      exact hxW
    obtain ⟨w, hw⟩ := hxrange
    obtain ⟨w', hw', -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := π) (g := U.2.fromSpec) x0 w hw.symm
    have hmem : x0 ∈ (c U).opensRange := by
      refine ⟨(hc U).isoPullback.inv w', ?_⟩
      rw [← Scheme.Hom.comp_apply, (hc U).isoPullback_inv_fst]
      exact hw'
    haveI := hcOI U
    have hzrange : z ∈ (Stacks.Chow.comapSubschemeMap K (c U)).opensRange := by
      rw [Stacks.Chow.opensRange_comapSubschemeMap]
      exact hmem
    rw [Scheme.Hom.mem_opensRange] at hzrange
    obtain ⟨w, hw⟩ := hzrange
    exact ⟨U, w, hw⟩
  have hcomap_eq : ∀ U : X.affineOpens,
      Stacks.Chow.comapSubschemeMap K (c U) =
        (K.comap (c U)).subschemeMap K (c U) (K.le_map_comap (c U)) :=
    fun U => Scheme.IdealSheafData.comapIso_hom_snd K (c U)
  have hOI : ∀ U : X.affineOpens,
      IsOpenImmersion (Stacks.Chow.comapSubschemeMap K (c U)) := by
    intro U
    haveI := hcOI U
    exact Stacks.Chow.isOpenImmersion_comapSubschemeMap K (c U)
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat.{u})
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat)
    (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X.affineOpens
      (fun U => (K.comap (c U)).subscheme)
      (fun U => Stacks.Chow.comapSubschemeMap K (c U))
      hcover hOI)).2 fun U => ?_
  change Flat (Stacks.Chow.comapSubschemeMap K (c U) ≫ (K.subschemeι ≫ g))
  have hchart := flat_strictTransformIdeal_comap_chart (k := k) f I V U (c U) (hc U) (hcoord U)
  have hcomp : Stacks.Chow.comapSubschemeMap K (c U) ≫ K.subschemeι =
      (K.comap (c U)).subschemeι ≫ c U := by
    rw [hcomap_eq U]
    exact Scheme.IdealSheafData.subschemeMap_subschemeι (K.comap (c U)) K (c U)
      (K.le_map_comap (c U))
  rw [← Category.assoc, hcomp]
  change Flat ((K.comap (c U)).subschemeι ≫ c U ≫ d.hom ≫ AffineSpace.map PUnit.{u + 1} f)
  exact hchart

end HodgeAtoms

end
