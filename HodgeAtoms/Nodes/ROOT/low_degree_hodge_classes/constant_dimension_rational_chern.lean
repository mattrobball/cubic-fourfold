module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a smooth separated finite-type complex scheme of constant relative dimension `d`, the glued
rational first Chern class of an invertible sheaf is the rationalization of its integral first
Chern class in dimension `d`. -/
@[blueprint "ROOT.low_degree_hodge_classes.constant_dimension_rational_chern"]
theorem rationalFirstChern_eq_of_constantDimension
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hSeparated : Scheme.IsSeparated Y.left)
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (show (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated N) =
      (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (algebraicLineBundleFirstChernClass Y d N)) := by
  have hspec := Classical.choose_spec
    (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated N).exists
  have hclopen : ∀ i : Fin 1, IsClopen ((fun _ => (⊤ : Y.left.Opens)) i).carrier :=
    fun i => ⟨isClosed_univ, isOpen_univ⟩
  have hpair : Pairwise (fun i j : Fin 1 => Disjoint ((fun _ => (⊤ : Y.left.Opens)) i).carrier
      ((fun _ => (⊤ : Y.left.Opens)) j).carrier) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hcover : (⋃ i : Fin 1, ((fun _ => (⊤ : Y.left.Opens)) i).carrier) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, Set.mem_univ x⟩
  have hrel : ∀ i : Fin 1, SmoothOfRelativeDimension ((fun _ => d) i)
      (((fun _ => (⊤ : Y.left.Opens)) i).ι ≫ Y.hom) := by
    intro i
    simp only []
    rw [← Nat.zero_add d]
    infer_instance
  have h1 := hspec 1 (fun _ => (⊤ : Y.left.Opens)) (fun _ => d) hclopen hpair hcover hrel 0
  have hdpiece : SmoothOfRelativeDimension d (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom :=
    hrel 0
  letI := hdpiece
  letI : LocallyOfFiniteType (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom := by
    change LocallyOfFiniteType ((⊤ : Y.left.Opens).ι ≫ Y.hom)
    infer_instance
  letI : QuasiCompact (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom :=
    openScheme_quasiCompact_of_clopen Y (⊤ : Y.left.Opens) (hclopen 0)
  letI : T2Space (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) :=
    complexPoint_openScheme_t2_of_separated Y hSeparated (⊤ : Y.left.Opens) (hclopen 0)
  letI : SecondCountableTopology
      (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) :=
    generalAnalyticLineBundle_finite_type_second_countable
      (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))
  have hpiece :
      (show AlgebraicTopology.Singular.Cohomology ℤ
          (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)))) 2 from by
        letI : SmoothOfRelativeDimension d (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom := by
          change SmoothOfRelativeDimension d ((⊤ : Y.left.Opens).ι ≫ Y.hom)
          exact hrel 0
        letI : LocallyOfFiniteType (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom := by
          change LocallyOfFiniteType ((⊤ : Y.left.Opens).ι ≫ Y.hom)
          infer_instance
        letI : QuasiCompact (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)).hom :=
          openScheme_quasiCompact_of_clopen Y (⊤ : Y.left.Opens) (hclopen 0)
        let Nᵢ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (⊤ : Y.left.Opens)).left).obj N
        let Z := generalAnalyticLineBundle (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)) Nᵢ
        letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic
            (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)) Nᵢ).1 d
        letI : T2Space
            (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) :=
          complexPoint_openScheme_t2_of_separated Y hSeparated (⊤ : Y.left.Opens) (hclopen 0)
        letI : SecondCountableTopology
            (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) :=
          generalAnalyticLineBundle_finite_type_second_countable
            (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))
        exact integralFirstChernClass d
          (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) Z.Fiber) =
      algebraicLineBundleFirstChernClass (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)) d
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (ComplexPoint.openInclusion Y (⊤ : Y.left.Opens)).left).obj N) := rfl
  have h1' := h1
  rw [hpiece] at h1'
  have hpull := algebraicLineBundleFirstChernClass_pullback
    (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)) Y d d
    (ComplexPoint.openInclusion Y (⊤ : Y.left.Opens)) N
  have hnat := integralCoefficientMap_cochainModelComparison_natural
    2 (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (⊤ : Y.left.Opens))))
    (algebraicLineBundleFirstChernClass Y d N)
  rw [hpull] at hnat
  rw [hnat] at h1'
  have heq : Point.overOpen (⊤ : Y.left.Opens) = Set.univ := by
    ext z
    simp [Point.overOpen]
  let e : ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens)) ≃ₜ ComplexPoint Y :=
    (ComplexPoint.openHomeomorph Y (⊤ : Y.left.Opens)).trans
      (Homeomorph.Set.univ (ComplexPoint Y))
  let iso : TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (⊤ : Y.left.Opens))) ≅
      TopCat.of (ComplexPoint Y) :=
    TopCat.isoOfHomeo e
  have hφ : TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (⊤ : Y.left.Opens))) =
      iso.hom := rfl
  rw [hφ] at h1'
  have hcomp1 : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.hom 2 ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.inv 2 = 𝟙 _ := by
    rw [← TopCat.singularCohomologyMap_comp, iso.inv_hom_id, TopCat.singularCohomologyMap_id]
  have hcomp2 : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.inv 2 ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.hom 2 = 𝟙 _ := by
    rw [← TopCat.singularCohomologyMap_comp, iso.hom_inv_id, TopCat.singularCohomologyMap_id]
  have hST : ∀ x :
      ((TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.inv 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.hom 2).hom x) = x := by
    intro x
    have h := congrArg (fun h => h.hom x) hcomp1
    exact h
  have hleft : ∀ x :
      ((forget₂ (ModuleCat ℚ) AddCommGrpCat).obj
        ((TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2)),
      ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.inv 2)).hom
        (((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.hom 2)).hom x) = x := by
    intro x
    show (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.inv 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) iso.hom 2).hom x) = x
    exact hST x
  have hceq := Function.LeftInverse.injective hleft h1'
  exact hceq

end HodgeAtoms
