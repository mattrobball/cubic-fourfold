module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.sheaf_differentials_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- An isomorphism from the degree `n` homology of an object concentrated in
degree `n` to `J` comes from an isomorphism to `J` placed in degree `n`. -/
theorem iso_single_of_concentrated_homology
    {D : Type*} [CategoryTheory.Category D] [CategoryTheory.Abelian D]
    [HasDerivedCategory D] {X : DerivedCategory D} {n : ℤ}
    [X.IsGE n] [X.IsLE n] {J : D}
    (e : (DerivedCategory.homologyFunctor D n).obj X ≅ J) :
    ∃ d : X ≅ (DerivedCategory.singleFunctor D n).obj J,
      (DerivedCategory.homologyFunctor D n).map d.hom ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J = e.hom := by
  obtain ⟨Y, ⟨i⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  set φ : (DerivedCategory.homologyFunctor D n).obj X ≅ Y :=
    (DerivedCategory.homologyFunctor D n).mapIso i ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app Y with hφdef
  set b : Y ≅ J := φ.symm ≪≫ e with hbdef
  refine ⟨i ≪≫ (DerivedCategory.singleFunctor D n).mapIso b, ?_⟩
  · have hnat : (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.singleFunctor D n).map b.hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom := by
      have h := (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.naturality b.hom
      exact h
    calc (DerivedCategory.homologyFunctor D n).map
          ((i ≪≫ (DerivedCategory.singleFunctor D n).mapIso b).hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J
        = (DerivedCategory.homologyFunctor D n).map i.hom ≫
            ((DerivedCategory.homologyFunctor D n).map
              ((DerivedCategory.singleFunctor D n).map b.hom) ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app J) := by
          simp [Category.assoc]
      _ = (DerivedCategory.homologyFunctor D n).map i.hom ≫
            ((DerivedCategory.singleFunctorCompHomologyFunctorIso D n).hom.app Y ≫ b.hom) := by
          rw [hnat]
      _ = φ.hom ≫ b.hom := by
          rw [hφdef]
          simp [Category.assoc]
      _ = e.hom := by
          simp [hbdef]

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


/-- The normalized conormal truncation for any locally surjective map of ring sheaves. -/
theorem cotangentConormalTruncation_of_surj (_surj : Sheaf.IsLocallySurjective φ) :
    ∃ e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧,
      isCotangentConormalTruncation φ e := by
  let K := cotangentCochainComplexOfSheafMap φ
  let L := DerivedCategory.Q.obj K
  let tr := (DerivedCategory.TStructure.t.truncGEπ (-1)).app L
  let J := cotangentKernelInQuotientRing φ
  obtain ⟨eh, heh⟩ := cotangentConormalHomology_kernel φ _surj
  have hLpos : ∀ i : ℤ, 0 < i →
      Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := by
    intro i hi
    have hXi : Limits.IsZero (K.X i) := by
      apply HomologicalComplex.isZero_extend_X
      intro n hn
      rw [ComplexShape.embeddingDownNat_f] at hn
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      omega
    have hKh : Limits.IsZero (K.homology i) :=
      (K.exactAt_iff_isZero_homology i).mp (ShortComplex.exact_of_isZero_X₂ (K.sc i) hXi)
    exact hKh.of_iso ((DerivedCategory.homologyFunctorFactors _ i).app K)
  have hH0 : Limits.IsZero ((DerivedCategory.homologyFunctor _ 0).obj L) := by
    obtain ⟨eaug, heaugspec⟩ := cotangentDegreeZeroAugmentation_map_exists φ
    have hiso := cotangentDegreeZeroAugmentation_homology_iso φ eaug heaugspec
    have hΩ : Limits.IsZero (sheafDifferentialPair φ).1 :=
      HodgeAtoms.sheafDifferentialPair_isZero_of_isLocallySurjective φ _surj
    have eiso : (DerivedCategory.homologyFunctor _ 0).obj L ≅ (sheafDifferentialPair φ).1 :=
      asIso ((DerivedCategory.homologyFunctor _ 0).map (DerivedCategory.Q.map eaug)) ≪≫
        (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
    exact hΩ.of_iso eiso
  have htrIso : ∀ i : ℤ, (-1 : ℤ) ≤ i →
      IsIso ((DerivedCategory.homologyFunctor _ i).map tr) := fun i hi =>
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L hi
  have hTGE : ((DerivedCategory.TStructure.t.truncGE (-1)).obj L).IsGE (-1) :=
    DerivedCategory.TStructure.t.isGE_truncGE_obj L (-1) (-1)
  have hTLE : ((DerivedCategory.TStructure.t.truncGE (-1)).obj L).IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have : IsIso ((DerivedCategory.homologyFunctor _ i).map tr) := htrIso i (by omega)
    have hLi : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := by
      rcases eq_or_lt_of_le (show (0 : ℤ) ≤ i by omega) with h0 | hpos
      · rw [← h0]
        exact hH0
      · exact hLpos i hpos
    exact hLi.of_iso (asIso ((DerivedCategory.homologyFunctor _ i).map tr)).symm
  have : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map tr) := htrIso (-1) le_rfl
  obtain ⟨d, hdEq⟩ :=
    iso_single_of_concentrated_homology
      ((asIso ((DerivedCategory.homologyFunctor _ (-1)).map tr)).symm ≪≫
        ((DerivedCategory.homologyFunctorFactors _ (-1)).app K ≪≫ eh))
  let shift := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app J
  refine ⟨d ≪≫ shift.symm, (isCotangentConormalTruncation_iff φ _).mpr ?_⟩
  dsimp only
  intro V s
  obtain ⟨z, hz1, hz2⟩ := heh V s
  refine ⟨z, hz1, ?_⟩
  have hfd : (K.homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (tr ≫ (d ≪≫ shift.symm).hom ≫ shift.hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app J)
        = K.homologyπ (-1) ≫ eh.hom := by
    simp [J, Category.assoc, hdEq]
  exact (congrArg (fun g : K.cycles (-1) ⟶ J => g.val.app (op V) z) hfd).trans hz2

end HodgeAtoms.Stack
