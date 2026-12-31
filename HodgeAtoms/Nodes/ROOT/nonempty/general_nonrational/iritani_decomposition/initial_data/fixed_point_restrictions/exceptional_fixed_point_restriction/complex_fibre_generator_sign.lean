module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.fundamental_class_localization.smooth_orientation_local_consistency.euclidean_finrank_iso_bridge.api
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Disk

public section

namespace HodgeAtoms

open CategoryTheory Limits Metric Module

/-- The fibre sign for `ℂ`: the generator of `H₂(ℂ, ℂ ∖ {0}; ℂ)` selected by
`singularHomologyComplSingletonIsoOfFinrankEq` is `s` times the generator selected by
the complex orientation, where `s` is the determinant sign of the chart `L` used in
`complexCoeffOrientationThomClass_exists_unique`. This is the homology form of
`gammaC = G`, not `-G`. -/
@[blueprint "complex_fibre_generator_sign"]
theorem complexFibreGeneratorSign :
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
        Complex.finrank_real_complex).inv.hom 1 =
      (if 0 < Matrix.det (LinearMap.toMatrix Complex.basisOneI
          ((PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift)
          (ContinuousLinearEquiv.ofFinrankEq
            (Complex.finrank_real_complex.trans
              (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)).toLinearEquiv.toLinearMap)
       then (1 : ℂ) else -1) •
        (Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
          Complex.finrank_real_complex).inv.hom 1 := by
  classical
  -- chart and sign, exactly as in the Child3 specification
  let L2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
    ContinuousLinearEquiv.ofFinrankEq
      (Complex.finrank_real_complex.trans (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
  let bE2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
    (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
  let dd : ℝ := Matrix.det (LinearMap.toMatrix Complex.basisOneI bE2 L2.toLinearEquiv.toLinearMap)
  -- the goal's sign
  have hsign : (if 0 < Matrix.det (LinearMap.toMatrix Complex.basisOneI
        ((PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift)
        (ContinuousLinearEquiv.ofFinrankEq
          (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)).toLinearEquiv.toLinearMap)
      then (1 : ℂ) else -1) = (if 0 < dd then (1 : ℂ) else -1) := rfl
  -- sphere homeomorphism is radial projection through `ofFinrankEq`
  have sphere_map_apply {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (h : Module.finrank ℝ V = Module.finrank ℝ W) (x : ({0}ᶜ : Set V)) :
      (TauCeti.sphereHomeomorphOfFinrankEq h
          (TauCeti.complSingletonHomotopyEquivSphere (0 : V) x) : W) =
        ‖ContinuousLinearEquiv.ofFinrankEq h (x : V)‖⁻¹ •
          ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) h (x : V) := by
    set L : V ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq h
    set z := (TauCeti.sphereHomeomorphOfFinrankEq h
      (TauCeti.complSingletonHomotopyEquivSphere (0 : V) x) : W) with hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1
      (TauCeti.sphereHomeomorphOfFinrankEq h
        (TauCeti.complSingletonHomotopyEquivSphere (0 : V) x)).property
    obtain ⟨a, ha, haz⟩ : ∃ a : ℝ, 0 ≤ a ∧ z = a • L (x : V) := by
      rw [hz, TauCeti.coe_sphereHomeomorphOfFinrankEq_apply,
        ContinuousLinearEquiv.unitBallHomeomorph_apply, gaugeRescale_def,
        TauCeti.coe_complSingletonHomotopyEquivSphere_apply, sub_zero, map_smul, smul_smul]
      exact ⟨_, mul_nonneg (div_nonneg (gauge_nonneg _) (gauge_nonneg _))
        (inv_nonneg.2 (norm_nonneg _)), rfl⟩
    have hn : a * ‖L (x : V)‖ = 1 := by
      rw [← hz1, haz, norm_smul, Real.norm_of_nonneg ha]
    rw [haz, eq_inv_of_mul_eq_one_left hn]
  -- finrank_c at ℂ coefficients: the FinrankEq iso is the chart map followed by the
  -- standard-oriented iso; the two diskBoundaryHomeomorph maps cancel.
  have finrank_c : (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
        Complex.finrank_real_complex).hom =
      TopPair.singularHomologyMap L2.complZeroPairIso.hom (ModuleCat.of ℂ ℂ) (1 + 1) ≫
        (TauCeti.singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℂ ℂ)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
          (OpenPartialHomeomorph.mem_refl_source 0) (TauCeti.stdULiftOrientation.{0} 1)
          (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1))).hom := by
    let M := EuclideanSpace ℝ (ULift.{0} (Fin 2))
    let P := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
    let rV := TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ)).toFun
    let rM := TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere (0 : M)).toFun
    let s := TopCat.ofHom (TauCeti.sphereHomeomorphTopCatSphere.{0}
      Complex.finrank_real_complex).toContinuousMap
    let d := TopCat.ofHom (TauCeti.diskBoundaryHomeomorph.{0} (1 + 1)).toHomotopyEquiv.toFun
    let c := TopPair.Hom.snd L2.complZeroPairIso.hom
    let F := TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℂ ℂ) 1
    let g := (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℂ ℂ)
      ((EuclideanSpace.basisFun (ULift.{0} (Fin 2)) ℝ).reindex Equiv.ulift)).hom
    have hL2 : L2 = ContinuousLinearEquiv.ofFinrankEq
        (Complex.finrank_real_complex.trans
          (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1)).symm) := rfl
    have hmaps : (rV ≫ s) ≫ d = c ≫ rM := by
      refine TopCat.ext fun x ↦ Subtype.ext ?_
      have hc : ((c x).val : M) = L2 x.val := by
        dsimp only [c]
        rw [ContinuousLinearEquiv.complZeroPairIso_hom]
        exact TopPair.ofSubsetMap_snd_apply (TopCat.ofHom (L2 : ℂ →L[ℝ] M).toContinuousMap)
          L2.mapsTo_compl_zero (show (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).snd from x)
      have h1 : d (s (rV x)) = TauCeti.sphereHomeomorphOfFinrankEq
          (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1)).symm)
            (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ) x) := by
        refine Eq.trans ?_ ((TauCeti.diskBoundaryHomeomorph.{0} (1 + 1)).apply_symm_apply _)
        exact congrArg (TauCeti.diskBoundaryHomeomorph.{0} (1 + 1))
          (TauCeti.sphereHomeomorphTopCatSphere_apply Complex.finrank_real_complex _)
      refine (congrArg Subtype.val h1).trans ((sphere_map_apply _ x).trans ?_)
      refine Eq.trans ?_ (TauCeti.coe_complSingletonHomotopyEquivSphere_apply (0 : M) (c x)).symm
      rw [sub_zero, ← hL2]
      exact (congrArg (fun m : M ↦ ‖m‖⁻¹ • m) hc).symm
    rw [TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom,
      TauCeti.singularHomologyComplSingletonIso_hom,
      TauCeti.singularHomologyComplSingletonIsoOfChart_refl, Iso.refl_hom,
      TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom,
      TauCeti.reducedSingularHomologySphereIsoOfOrientation_eq (ModuleCat.of ℂ ℂ)
        (TauCeti.stdULiftOrientation.{0} 1)
        (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1))
        ((EuclideanSpace.basisFun (ULift.{0} (Fin 2)) ℝ).reindex Equiv.ulift) rfl,
      TauCeti.reducedSingularHomologyTopCatSphereIso_hom]
    have hl : F.map rV ≫ F.map s ≫ F.map d ≫ g = F.map c ≫ F.map rM ≫ g := by
      have e1 : F.map ((rV ≫ s) ≫ d) = (F.map rV ≫ F.map s) ≫ F.map d :=
        (F.map_comp (rV ≫ s) d).trans (congrArg (· ≫ F.map d) (F.map_comp rV s))
      have e2 : F.map ((rV ≫ s) ≫ d) = F.map c ≫ F.map rM :=
        (congrArg F.map hmaps).trans (F.map_comp c rM)
      refine Eq.trans ?_ ((congrArg (· ≫ g) (e1.symm.trans e2)).trans (Category.assoc _ _ _))
      exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    have hn : TopPair.singularHomologyMap L2.complZeroPairIso.hom (ModuleCat.of ℂ ℂ) (1 + 1) ≫
        TopPair.reducedSingularHomologyδ _ (ModuleCat.of ℂ ℂ) 1 =
        P.reducedSingularHomologyδ (ModuleCat.of ℂ ℂ) 1 ≫ F.map c :=
      (TopPair.reducedSingularHomologyδ_naturality _ L2.complZeroPairIso.hom 1).symm
    refine Eq.trans ?_ ((congrArg (P.reducedSingularHomologyδ (ModuleCat.of ℂ ℂ) 1 ≫ ·) hl).trans ?_)
    · exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
      exact Category.assoc _ _ _
  -- orientation comparison through the same chart, by determinant
  have map_ori : (Complex.basisOneI.orientation.map (Fin 2) L2.toLinearEquiv =
        TauCeti.stdULiftOrientation.{0} 1 ∧ (if 0 < dd then (1 : ℂ) else -1) = 1) ∨
      (Complex.basisOneI.orientation.map (Fin 2) L2.toLinearEquiv =
        -TauCeti.stdULiftOrientation.{0} 1 ∧ (if 0 < dd then (1 : ℂ) else -1) = -1) := by
    have hO : TauCeti.stdULiftOrientation.{0} 1 = (bE2).orientation := by
      unfold TauCeti.stdULiftOrientation
      rw [OrthonormalBasis.reindex_toBasis, EuclideanSpace.basisFun_toBasis]
    have hdd : (bE2).det (Complex.basisOneI.map L2.toLinearEquiv) = dd := by
      rw [Module.Basis.det_apply]
      congr 1
      ext i j
      simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rw [← Module.Basis.orientation_map, hO]
    by_cases h : 0 < dd
    · refine Or.inl ⟨?_, by simp [h]⟩
      rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, hdd]
      exact h
    · refine Or.inr ⟨?_, by simp [h]⟩
      rw [← Module.Basis.orientation_ne_iff_eq_neg, ne_comm, Ne,
        Module.Basis.orientation_eq_iff_det_pos, hdd]
      exact h
  -- compare the two generators after applying the chart map
  let Ls := TopPair.singularHomologyMap L2.complZeroPairIso.hom (ModuleCat.of ℂ ℂ) (1 + 1)
  have hinj : Function.Injective Ls.hom := (ConcreteCategory.bijective_of_isIso Ls).1
  let G := TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℂ ℂ)
    (OpenPartialHomeomorph.refl ℂ) (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
    Complex.finrank_real_complex
  let gstd := TauCeti.singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℂ ℂ)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
    (OpenPartialHomeomorph.mem_refl_source 0) (TauCeti.stdULiftOrientation.{0} 1)
    (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1))
  have h2 : G.inv ≫ Ls = gstd.inv := by
    rw [← cancel_mono gstd.hom, Iso.inv_hom_id, Category.assoc]
    exact (congrArg (G.inv ≫ ·) finrank_c.symm).trans G.inv_hom_id
  have h3 : Ls.hom (G.inv.hom 1) = gstd.inv.hom 1 := congrArg (fun f ↦ f.hom 1) h2
  have h4 : Ls.hom ((Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
        Complex.finrank_real_complex).inv.hom 1) =
      (TauCeti.singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
        (OpenPartialHomeomorph.mem_refl_source 0)
        (Complex.basisOneI.orientation.map (Fin 2) L2.toLinearEquiv)
        (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1))).inv.hom 1 := by
    have e := Orientation.localHomologyIso_eq (R := ModuleCat.of ℂ ℂ)
      Complex.basisOneI.orientation Complex.finrank_real_complex L2
    have hm : (Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
          Complex.finrank_real_complex).inv ≫ Ls =
        (TauCeti.singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℂ ℂ)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
          (OpenPartialHomeomorph.mem_refl_source 0)
          (Complex.basisOneI.orientation.map (Fin 2) L2.toLinearEquiv)
          (TauCeti.finrank_euclideanSpace_ulift_fin (1 + 1))).inv := by
      have hLs : Ls = (TopPair.singularHomologyMapIso (ModuleCat.of ℂ ℂ)
          L2.complZeroPairIso (1 + 1)).hom := rfl
      rw [e, Iso.trans_inv, hLs, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun f ↦ f.hom 1) hm
  rw [hsign]
  apply hinj
  rw [h3, map_smul, h4]
  rcases map_ori with ⟨h, hs⟩ | ⟨h, hs⟩
  · rw [h, hs, one_smul]
  · rw [h, hs, TauCeti.singularHomologyComplSingletonIsoOfOrientation_neg_inv]
    simp only [ModuleCat.hom_neg, LinearMap.neg_apply, neg_smul, one_smul, neg_neg]
    rfl

end HodgeAtoms
