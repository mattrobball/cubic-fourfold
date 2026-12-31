module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.BaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.AbsoluteApproximation.GluedRelation

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite Ideal.extendedReesAlgebra
open scoped TensorProduct

/-- The deformation space of the inverse image of an ideal sheaf along a flat morphism is the base
change of the deformation space, compatibly with the maps to the affine lines. -/
theorem Scheme.IdealSheafData.exists_deformationSpace_comap_isPullback {X Y : Scheme.{u}}
    (g : Y ⟶ X) [Flat g] (I : X.IdealSheafData) :
    ∃ m : (Scheme.IdealSheafData.deformationSpace (I.comap g)).left ⟶
        (Scheme.IdealSheafData.deformationSpace I).left,
      IsPullback m (Scheme.IdealSheafData.deformationSpace (I.comap g)).hom
        (Scheme.IdealSheafData.deformationSpace I).hom (AffineSpace.map PUnit.{u + 1} g) := by
  classical
  let D := Scheme.IdealSheafData.deformationSpace I
  let D' := Scheme.IdealSheafData.deformationSpace (I.comap g)
  let b : D.left ⟶ X := D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  let b' : D'.left ⟶ Y := D'.hom ≫ (𝔸(PUnit.{u + 1}; Y) ↘ Y)
  let ι := { V : Y.affineOpens // ∃ U : X.affineOpens, V.1 ≤ g ⁻¹ᵁ U.1 }
  choose U hU using fun V : ι => V.2
  choose c hc hct using fun V : ι => Scheme.IdealSheafData.exists_deformationSpace_chart I (U V)
  choose c' hc' hct' using fun V : ι => Scheme.IdealSheafData.exists_deformationSpace_chart (I.comap g) V.1
  let φ : ∀ V : ι, Γ(X, (U V).1) ⟶ Γ(Y, V.1.1) := fun V => g.appLE (U V).1 V.1.1 (hU V)
  have hφ : ∀ V, (φ V).hom.Flat := fun V => Flat.flat_appLE g (U V).2 V.1.2 (hU V)
  choose k hk hkt using fun V : ι => exists_extendedRees_isPullback (φ V) (hφ V) (I.ideal (U V))
    ((I.comap g).ideal V.1) (Stacks.Discriminant.ideal_comap_affine I g (U V) V.1 (hU V))
  have hof : ∀ V : ι, IsOpenImmersion (IsAffineOpen.fromSpec V.1.2) := fun V =>
    IsAffineOpen.isOpenImmersion_fromSpec V.1.2
  have hoi : ∀ V, IsOpenImmersion (c' V) := fun V =>
    MorphismProperty.of_isPullback (hc' V).flip (hof V)
  -- The open cover of the base.
  have hcovY : ∀ y : Y, ∃ V : ι, y ∈ V.1.1 := by
    intro y
    obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y) (U := ⊤) trivial
    obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := g ⁻¹ᵁ W) hyW
    exact ⟨⟨⟨V, hV⟩, ⟨W, hW⟩, hVW⟩, hyV⟩
  have hrange : ∀ (V : ι) (y : Y), y ∈ V.1.1 →
      ∃ z, (IsAffineOpen.fromSpec V.1.2 : Spec Γ(Y, V.1.1) ⟶ Y) z = y := by
    intro V y hy
    have : y ∈ Set.range (IsAffineOpen.fromSpec V.1.2) := by
      rw [IsAffineOpen.range_fromSpec V.1.2]
      exact hy
    exact this
  let 𝒱 : Y.OpenCover :=
    { I₀ := ι
      X := fun V => Spec Γ(Y, V.1.1)
      f := fun V => V.1.2.fromSpec
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y => ?_, hof⟩
        obtain ⟨V, hV⟩ := hcovY y
        obtain ⟨z, hz⟩ := hrange V _ hV
        exact ⟨V, z, hz⟩ }
  let 𝒟 : D'.left.OpenCover :=
    { I₀ := ι
      X := fun V => Spec (CommRingCat.of ↥((I.comap g).ideal V.1).extendedReesAlgebra)
      f := c'
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, hoi⟩
        obtain ⟨V, hV⟩ := hcovY (b' x)
        obtain ⟨z, hz⟩ := hrange V _ hV
        obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := b')
          (g := V.1.2.fromSpec) x z hz.symm
        refine ⟨V, (hc' V).isoPullback.inv w, ?_⟩
        rw [← Scheme.Hom.comp_apply, (hc' V).isoPullback_inv_fst]
        exact hw }
  have hkey : ∀ V, (Spec.map (k V) ≫ c V) ≫ D.hom =
      c' V ≫ D'.hom ≫ AffineSpace.map PUnit.{u + 1} g := by
    intro V
    apply AffineSpace.hom_ext
    · have h1 : c V ≫ b = _ := (hc V).w
      have h2 : c' V ≫ b' = _ := (hc' V).w
      calc ((Spec.map (k V) ≫ c V) ≫ D.hom) ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
          = Spec.map (k V) ≫ c V ≫ b := by simp only [Category.assoc, b]
        _ = (c' V ≫ b') ≫ g := by
          rw [h1, h2, ← Category.assoc, (hk V).w, Category.assoc, Category.assoc]
          congr 1
          exact IsAffineOpen.SpecMap_appLE_fromSpec g (U V).2 V.1.2 (hU V)
        _ = _ := by simp only [Category.assoc, b', AffineSpace.map_over]
    · intro i
      have h1 : ((Spec.map (k V) ≫ c V) ≫ D.hom).appTop (AffineSpace.coord X i) =
          (Spec.map (k V)).appTop ((c V ≫ D.hom).appTop (AffineSpace.coord X i)) := by
        rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 : (c' V ≫ D'.hom ≫ AffineSpace.map PUnit.{u + 1} g).appTop (AffineSpace.coord X i) =
          (c' V ≫ D'.hom).appTop ((AffineSpace.map PUnit.{u + 1} g).appTop
            (AffineSpace.coord X i)) := by
        rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [h1, h2, AffineSpace.map_appTop_coord, hct, hct', ← hkt, ← CommRingCat.comp_apply,
        ← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality]
  have hreg : ∀ (V : ι) (x : Spec (CommRingCat.of
      ↥((I.comap g).ideal V.1).extendedReesAlgebra)), IsSMulRegular ((Spec (CommRingCat.of
      ↥((I.comap g).ideal V.1).extendedReesAlgebra)).presheaf.stalk x) ((Spec (CommRingCat.of
      ↥((I.comap g).ideal V.1).extendedReesAlgebra)).presheaf.germ ⊤ x trivial
        (((Spec.map (k V) ≫ c V) ≫ D.hom).appTop (AffineSpace.coord X PUnit.unit))) := by
    intro V x
    have h2 : ((Spec.map (k V) ≫ c V) ≫ D.hom).appTop (AffineSpace.coord X PUnit.unit) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥((I.comap g).ideal V.1).extendedReesAlgebra)).inv
          (tInv ((I.comap g).ideal V.1)) := by
      rw [hkey, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.map_appTop_coord, hct']
    rw [h2]
    exact isSMulRegular_germ_Spec _ (isSMulRegular_tInv _) x
  let m : D'.left ⟶ D.left := 𝒟.glueMorphisms (fun V => Spec.map (k V) ≫ c V) (by
    intro V V'
    apply Scheme.IdealSheafData.deformationSpace_hom_ext I
    · change (pullback.fst (c' V) (c' V') ≫ Spec.map (k V) ≫ c V) ≫ D.hom =
        (pullback.snd (c' V) (c' V') ≫ Spec.map (k V') ≫ c V') ≫ D.hom
      refine (Category.assoc _ _ _).trans ((congrArg (pullback.fst (c' V) (c' V') ≫ ·)
        (hkey V)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (pullback.snd (c' V) (c' V') ≫ ·) (hkey V'))).symm
      rw [pullback.condition_assoc]
    · intro x
      have := hoi V'
      have h3 := isSMulRegular_germ_of_flat (pullback.fst (c' V) (c' V')) _ (hreg V) x
      rw [← appTop_comp_assoc] at h3
      exact h3)
  have hm : ∀ V, c' V ≫ m = Spec.map (k V) ≫ c V := fun V => 𝒟.ι_glueMorphisms _ _ V
  have hmw : m ≫ D.hom = D'.hom ≫ AffineSpace.map PUnit.{u + 1} g := by
    refine Scheme.Cover.hom_ext 𝒟 _ _ fun V => ?_
    change c' V ≫ m ≫ D.hom = c' V ≫ D'.hom ≫ AffineSpace.map PUnit.{u + 1} g
    rw [← Category.assoc, hm, hkey]
  refine ⟨m, ?_⟩
  have hpb : IsPullback b' m g b := by
    refine Stacks.AlgebraicGeometry.Scheme.isPullback_of_openCover_of_isPullback b' m g b 𝒱
      (fun V => Spec (CommRingCat.of ↥((I.comap g).ideal V.1).extendedReesAlgebra)) c' _
      (fun V => hc' V) (fun V => ?_)
    have h4 := (hk V).flip.paste_vert (hc V).flip
    have h5 : Spec.map (φ V) ≫ (U V).2.fromSpec = V.1.2.fromSpec ≫ g :=
      IsAffineOpen.SpecMap_appLE_fromSpec g (U V).2 V.1.2 (hU V)
    rw [h5] at h4
    rw [hm]
    exact h4
  exact IsPullback.of_bot hpb.flip hmw (AffineSpace.isPullback_map g)

end HodgeAtoms
