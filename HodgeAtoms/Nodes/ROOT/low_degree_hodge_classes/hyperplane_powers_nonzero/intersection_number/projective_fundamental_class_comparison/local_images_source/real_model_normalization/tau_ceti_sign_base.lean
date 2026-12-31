module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RelativeClass

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti
open scoped unitInterval Simplicial

namespace HodgeAtoms

/-- In dimension one: the local orientation of `ℝ¹ = Fin 1 → ℝ` at the origin selected by the
standard basis orientation (Tau Ceti, coefficients `ULift ℤ`) is the relative class of
HodgeConjecture's standard affine `1`-simplex, the path from `1` to `-1`. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_tau_ceti_base"]
theorem realModelNormalizationTauCetiBase :
    ((Pi.basisFun ℝ (Fin (0 + 1))).orientation.localOrientation
        (Module.finrank_fin_fun ℝ)).val =
      ((-1 : ℤ) ^ (0 * (0 + 1) / 2)) •
        ((puncturedPair ℝ (0 + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (standardSingularSimplex (0 + 1))
          (standardSingularSimplex_faces_avoid_origin 0)).hom (ULift.up 1) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let h : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).trans (ContinuousLinearEquiv.neg ℝ)
  let ω := (Pi.basisFun ℝ (Fin 1)).orientation
  let ωR := (Module.Basis.singleton (Fin 1) ℝ).orientation
  have hR : Module.finrank ℝ ℝ = 0 + 1 := by simp
  have hmap : ω.map _ h.toLinearEquiv = -ωR := by
    rw [← Module.Basis.orientation_ne_iff_eq_neg, ← Module.Basis.orientation_map, Ne,
      Module.Basis.orientation_eq_iff_det_pos, not_lt, Module.Basis.det_apply, Matrix.det_unique]
    simp [Module.Basis.toMatrix_apply, h]
  have h1 := Orientation.localOrientation_map h ω (Module.finrank_fin_fun ℝ) hR
  rw [hmap, Orientation.localOrientation_neg] at h1
  have h2 := Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl ωR hR
  let γ : C(I, ℝ) := ⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩
  have hγ0 : γ 0 < 0 := by simp [γ]
  have hγ1 : 0 < γ 1 := by norm_num [γ]
  have h3 := TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom γ hγ0 hγ1
  have key : TopPair.singularHomologyMap h.complZeroPairIso.hom Z 1
      (ω.localOrientation (Module.finrank_fin_fun ℝ)).val =
      (cubeRelClass Z ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) γ (Set.mem_compl_singleton_iff.2 hγ0.ne)
          (Set.mem_compl_singleton_iff.2 hγ1.ne')) Z 1).hom (ULift.up 1) := by
    have := congrArg Subtype.val h1
    rw [LocalOrientation.coe_map, LocalOrientation.coe_neg, h2, h3, neg_neg] at this
    exact this.symm
  have key2 : TopPair.singularHomologyMap h.complZeroPairIso.hom Z 1
      (((puncturedPair ℝ 1).relClass Z (standardSingularSimplex 1)
        (standardSingularSimplex_faces_avoid_origin 0)).hom (ULift.up 1)) =
      (cubeRelClass Z ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) γ (Set.mem_compl_singleton_iff.2 hγ0.ne)
          (Set.mem_compl_singleton_iff.2 hγ1.ne')) Z 1).hom (ULift.up 1) := by
    have hrel : ∀ (P : TopPair.{0}) (s s' : (TopCat.toSSet.obj P.fst) _⦋0 + 1⦌) (e : s = s')
        (hs : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i s)) ⊆
          Set.range P.map)
        (hs' : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i s')) ⊆
          Set.range P.map),
        P.relClass Z s hs = P.relClass Z s' hs' := by
      rintro P s _ rfl hs hs'
      rfl
    have hl := ConcreteCategory.congr_hom (TopPair.relClass_singularHomologyMap Z
      (standardSingularSimplex 1) (standardSingularSimplex_faces_avoid_origin 0)
      h.complZeroPairIso.hom) (ULift.up 1)
    rw [ModuleCat.comp_apply] at hl
    erw [hl]
    rw [TauCeti.cubeRelClass_singularHomologyMap, ← SSetPair.relClass_zero]
    refine Eq.trans ?_ (congrArg (fun f => (ModuleCat.Hom.hom f) (ULift.up 1))
      (TopPair.relClass_eq_of_eq_toSSet_map_app
        (TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ)) Z _ _ _))
    refine congrArg (fun f => (ModuleCat.Hom.hom f) (ULift.up 1)) (hrel _ _ _ ?_ _ _)
    change (TopCat.toSSet.map (TopPair.Hom.fst h.complZeroPairIso.hom)).app _
        (standardSingularSimplex 1) =
      (TopCat.toSSet.map (TopPair.Hom.fst (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) γ
        (Set.mem_compl_singleton_iff.2 hγ0.ne) (Set.mem_compl_singleton_iff.2 hγ1.ne')))).app _
        cubeSimplex
    apply ((TopPair.ofSubset (X := TopCat.of ℝ) ({0}ᶜ : Set ℝ)).fst.toSSetObjEquiv _).injective
    ext a
    rw [TopCat.toSSetObjEquiv_toSSet_map_app, TopCat.toSSetObjEquiv_toSSet_map_app]
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, toSSetObjEquiv_cubeSimplex_apply,
      pathPairHom_fst_apply]
    erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
    simp only [standardSingularSimplex, Equiv.apply_symm_apply]
    change -(standardAffineSimplex 1 a 0) = 2 * ((Convexity.StdSimplex.homeomorphI a : I) : ℝ) - 1
    rw [Convexity.StdSimplex.homeomorphI_apply_coe]
    simp only [standardAffineSimplex]
    have htot : a.weights 0 + a.weights 1 = 1 := by
      have := a.total_of_fintype
      simpa [Fin.sum_univ_two] using this
    change -(a.weights 0 - a.weights 1) = 2 * a.weights 1 - 1
    linarith
  simp only [zero_mul, Nat.zero_div, pow_zero, one_smul]
  apply (TopPair.singularHomologyMapIso Z h.complZeroPairIso 1).toLinearEquiv.injective
  change TopPair.singularHomologyMap h.complZeroPairIso.hom Z 1 _ =
    TopPair.singularHomologyMap h.complZeroPairIso.hom Z 1 _
  rw [key, key2]

end HodgeAtoms
