module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.fundamental_class_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open AlgebraicTopology.Singular IntegralKronecker
open scoped Manifold ContDiff

/-- Parametrizing the normalized components of a marked map by projective lines computes
its intrinsic fibre degree. -/
@[blueprint "gw_normalized_components_fibre_degree"]
theorem normalizedComponents_fibreDegree
    (Y : Over (Spec (.of ℂ))) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of ℂ))) n)
    {V : Type} [Fintype V]
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) ⟶ Y))
    (h : stableMapPointNormalizedFactorization ℂ Y n ξ V g) :
    stableMapHomologyClass Y V (fun v => Point.continuousMap (g v)) =
      markedMapFibreDegree Y.left Y.hom n ξ := by
  classical
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
  let hsP : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  let : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  let : ConnectedSpace P.left := projective_line_connected
  obtain ⟨α, hα, hsum⟩ := stableMapHomologyClass_exists_fundamental Y V
    (fun v => Point.continuousMap (g v))
  let η := (homologyComparison (TopCat.of (ComplexPoint P)) 2).symm α
  -- Transport the chart-normalized integral class along a parametrization.
  have transport (D : Over (Spec (.of ℂ))) [hsD : SmoothOfRelativeDimension 1 D.hom]
      [IsProjective D.hom] [ConnectedSpace D.left]
      (j : P ≅ D) (β : Homology ℤ (TopCat.of (ComplexPoint D)) 2)
      (hβ : ∀ (x : ComplexPoint D) (φ : OpenPartialHomeomorph (ComplexPoint D) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint D) →
        ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom β =
            chartLocalClass 1 φ x hx) :
      integralHomologyMap 2 (complexAnalytification.map j.hom) η =
        (homologyComparison (TopCat.of (ComplexPoint D)) 2).symm β := by
    let : Smooth P.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := P.hom)
    let : Smooth D.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := D.hom)
    let : AlgebraicGeometry.IsIntegral P.left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let j' : P.left ≅ D.left := (Over.forget _).mapIso j
    let : AlgebraicGeometry.IsIntegral D.left := IsIntegral.of_isIso j'.hom
    let A : SmoothProjectiveComplexVariety :=
      { scheme := P.left
        structureMap := P.hom }
    let B : SmoothProjectiveComplexVariety :=
      { scheme := D.left
        structureMap := D.hom }
    have hpush := @fundamentalClass_pushforward_of_iso A B
      j' (Over.w j.hom) 1 hsP hsD
    have hp := integral_complex_fundamental_class 1 P
    have hd := integral_complex_fundamental_class 1 D
    have h₁ := hp.unique hα (Classical.choose_spec hp.exists)
    have h₂ := hd.unique (Classical.choose_spec hd.exists) hβ
    apply (homologyComparison (TopCat.of (ComplexPoint D)) 2).injective
    have h₃ := (homologyComparison (TopCat.of (ComplexPoint P)) 2).apply_symm_apply α
    have h₄ := (homologyComparison (TopCat.of (ComplexPoint D)) 2).apply_symm_apply β
    refine (homologyComparison_naturality 2 (complexAnalytification.map j.hom) η).trans ?_
    exact (congrArg (homologyMap ℤ 2 (complexAnalytification.map j.hom)) (h₃.trans h₁)).trans
      (hpush.trans (h₂.trans h₄.symm))
  have comp {A B T : Over (Spec (.of ℂ))} (a : A ⟶ B) (b : B ⟶ T)
      (z : IntegralSingularHomology 2 (complexAnalytification.obj A)) :
      integralHomologyMap 2 (complexAnalytification.map (a ≫ b)) z =
        integralHomologyMap 2 (complexAnalytification.map b)
          (integralHomologyMap 2 (complexAnalytification.map a) z) := by
    rw [complexAnalytification.map_comp]
    simp only [integralHomologyMap_def, Functor.map_comp]
    rfl
  -- Use the actual indexing of this normalization to reindex the fibre-degree sum.
  obtain ⟨W, hW, e, he⟩ := (stableMapPointNormalizedFactorization_iff ℂ Y n ξ V g).mp h
  let E := Equiv.ofBijective W hW
  obtain ⟨c, hc, hfib⟩ := markedMapFibreDegree_exists_fundamental Y.left Y.hom n ξ
  rw [hsum, hfib, ← finsum_comp_equiv E, finsum_eq_sum_of_fintype, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  let C := Over.mk ξ.of.obj.curve.toBase
  let f : C ⟶ Y := Over.homMk (ξ.of.obj.map ≫ Limits.pullback.fst _ _) (by
    change (ξ.of.obj.map ≫ Limits.pullback.fst _ _) ≫ Y.hom = ξ.of.obj.curve.toBase
    rw [Category.assoc, Limits.pullback.condition, Category.comp_id, ξ.of.obj.w])
  let gN := Limits.Sigma.desc fun Z : irreducibleComponents C.left =>
    C.left.fromSpecResidueField Z.property.1.genericPoint
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n ξ
  let hqc : QuasiCompact gN := insts.2.2.2.2.1
  let hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
  let N := Scheme.Hom.normalization gN
  let hN : AlgebraicGeometry.IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  let m := N.irreducibleComponentι (W v).1 (W v).2 ≫ Scheme.Hom.fromNormalization gN
  let D := Over.mk (m ≫ ξ.of.obj.curve.toBase)
  let i : D ⟶ C := Over.homMk m rfl
  have hD := insts.2.2.2.2.2.2.2 hqc hqs hN (W v)
  have hj := @transport D hD.1 hD.2.1 hD.2.2 (e v).symm (c (W v)) (hc (W v))
  have hv : g v = (e v).inv ≫ i ≫ f := Over.OverMorphism.ext (he v)
  rw [← integralHomologyMap_apply]
  change integralHomologyMap 2 (complexAnalytification.map (g v)) η =
    integralHomologyMap 2 (complexAnalytification.map f)
      (integralHomologyMap 2 (complexAnalytification.map i)
        ((homologyComparison (TopCat.of (ComplexPoint D)) 2).symm (c (W v))))
  rw [hv]
  refine (comp (e v).inv (i ≫ f) η).trans ?_
  refine (comp i f (integralHomologyMap 2 (complexAnalytification.map (e v).inv) η)).trans ?_
  exact congrArg (fun z => integralHomologyMap 2 (complexAnalytification.map f)
    (integralHomologyMap 2 (complexAnalytification.map i) z)) hj

end HodgeAtoms
