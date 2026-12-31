module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# Pointwise evaluation into the holomorphic structure sheaf

Regular functions on a smooth complex scheme are holomorphic in its existing algebraic
coordinate charts. Their evaluation ring homomorphisms commute with restrictions, and hence
assemble into a morphism to the pushforward of the reviewed holomorphic-function sheaf.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pointwise evaluation gives a morphism of sheaves of commutative rings. The construction
works for every smooth complex scheme of relative dimension `d`, in particular for smooth
connected projective varieties of that dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism"]
theorem exists_pointwiseEvaluationSheafMorphism
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    ∃ φ : Y.left.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat a).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)),
      ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
        (z : ComplexPoint Y) (hz : Point.underlying z ∈ U),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
          (op ((Opens.map a).obj U)) (φ.hom.app (op U) s)
          ⟨z, hz⟩ = Point.evaluate U s z := by
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  have heval (U : Y.left.Opens) (s : Γ(Y.left, U)) :
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun z : (Opens.map a).obj U => Point.evaluate U s z.1) := by
    intro z
    apply contMDiffAt_subtype_iff.mpr
    rw [contMDiffAt_iff_source]
    have hzsource := ComplexPoint.mem_localChart_source Y d z.1
    have ha := ComplexPoint.analyticAt_localChart_symm_evaluate Y d z.1
      ((ComplexPoint.localChart Y d z.1).map_source hzsource) U s
      (by
        rw [OpenPartialHomeomorph.left_inv _ hzsource]
        exact z.2)
    have hm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun v => Point.evaluate U s ((ComplexPoint.localChart Y d z.1).symm v))
        (ComplexPoint.localChart Y d z.1 z.1) := ha.contDiffAt.contMDiffAt
    have hchart : extChartAt 𝓘(ℂ, Fin d → ℂ) z.1 =
        (ComplexPoint.localChart Y d z.1).toPartialEquiv := by
      simp only [extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
      rfl
    rw [hchart]
    exact hm.contMDiffWithinAt
  let φ : Y.left.presheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat a).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).obj :=
    { app := fun U => CommRingCat.ofHom
        { toFun := fun s => ⟨fun z => Point.evaluate U.unop s z.1, heval U.unop s⟩
          map_one' := by
            apply ContMDiffMap.ext
            intro z
            change Point.evaluate U.unop 1 z.1 = 1
            rw [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
            exact map_one (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom
          map_mul' := by
            intro s t
            apply ContMDiffMap.ext
            intro z
            change Point.evaluate U.unop (s * t) z.1 =
              Point.evaluate U.unop s z.1 * Point.evaluate U.unop t z.1
            simp only [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
            exact map_mul (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom s t
          map_zero' := by
            apply ContMDiffMap.ext
            intro z
            change Point.evaluate U.unop 0 z.1 = 0
            rw [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
            exact map_zero (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom
          map_add' := by
            intro s t
            apply ContMDiffMap.ext
            intro z
            change Point.evaluate U.unop (s + t) z.1 =
              Point.evaluate U.unop s z.1 + Point.evaluate U.unop t z.1
            simp only [← Point.evaluationHom_apply U.unop ⟨z.1, z.2⟩]
            exact map_add (Point.evaluationHom U.unop ⟨z.1, z.2⟩).hom s t }
      naturality := by
        intro U V h
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        apply ContMDiffMap.ext
        intro z
        exact (Point.evaluate_res (CategoryTheory.leOfHom h.unop) s z.1 z.2).symm }
  exact ⟨⟨φ⟩, fun _ _ _ _ => rfl⟩

/-- The pointwise evaluation morphism furnished by the existence theorem. -/
noncomputable def pointwiseEvaluationSheafMorphism
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)) :=
  Classical.choose (exists_pointwiseEvaluationSheafMorphism Y d)

/-- On sections, the chosen morphism agrees with evaluation at each complex point. -/
theorem pointwiseEvaluationSheafMorphism_apply
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : ComplexPoint Y)
    (hz : Point.underlying z ∈ U) :
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
      (op ((Opens.map a).obj U)) ((pointwiseEvaluationSheafMorphism Y d).hom.app (op U) s)
      ⟨z, hz⟩ = Point.evaluate U s z :=
  Classical.choose_spec (exists_pointwiseEvaluationSheafMorphism Y d) U s z hz

/-- Pointwise evaluation as a morphism of ring sheaves, indexed by the underlying-point map. -/
noncomputable def pointwiseEvaluationRingSheafMorphism
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩ = a) :
    (sheafCompose _ (forget₂ CommRingCat RingCat)).obj Y.left.sheaf ⟶
      (TopCat.Sheaf.pushforward RingCat a).obj ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))) := by
  subst a
  exact (sheafCompose _ (forget₂ CommRingCat RingCat)).map (pointwiseEvaluationSheafMorphism Y d)

/-- At the underlying-point map, the ring-sheaf morphism is obtained by forgetting commutativity. -/
theorem pointwiseEvaluationRingSheafMorphism_eq_map
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    pointwiseEvaluationRingSheafMorphism Y d a rfl =
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map (pointwiseEvaluationSheafMorphism Y d) := by
  rfl

end HodgeAtoms
