module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.isomorphism_invariance"]
theorem rationalAlgebraicLineBundleFirstChernClass_isomorphism_invariance
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : AlgebraicGeometry.Scheme.IsSeparated Y.left)
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (N N' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (e : N ≅ N') :
    rationalAlgebraicLineBundleFirstChernClass Y hSeparated N =
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated N' := by
  have hN := Classical.choose_spec
    (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated N).exists
  have hN' := Classical.choose_spec
    (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated N').exists
  apply (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated N).unique
  · exact hN
  · intro n U d hclopen hpair hcover hrel i
    dsimp only [rationalAlgebraicLineBundleFirstChernClass]
    rw [hN' n U d hclopen hpair hcover hrel i]
    let V := ComplexPoint.openScheme Y (U i)
    let F := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (ComplexPoint.openInclusion Y (U i)).left
    let Nᵢ := F.obj N
    let N'ᵢ := F.obj N'
    letI : LocallyOfFiniteType V.hom := by
      change LocallyOfFiniteType ((U i).ι ≫ Y.hom)
      infer_instance
    letI : QuasiCompact V.hom :=
      openScheme_quasiCompact_of_clopen Y (U i) (hclopen i)
    letI : SmoothOfRelativeDimension (d i) V.hom := by
      change SmoothOfRelativeDimension (d i) ((U i).ι ≫ Y.hom)
      exact hrel i
    letI : T2Space (ComplexPoint V) :=
      complexPoint_openScheme_t2_of_separated Y hSeparated (U i) (hclopen i)
    letI : SecondCountableTopology (ComplexPoint V) :=
      generalAnalyticLineBundle_finite_type_second_countable V
    have hIso : Nonempty (Nᵢ.obj ≅ N'ᵢ.obj) := by
      let eᵢ := F.mapIso e
      let G : TauCeti.AlgebraicGeometry.InvertibleSheaf V.left ⥤ V.left.Modules :=
        ObjectProperty.ι _
      exact ⟨G.mapIso eᵢ⟩
    have hChern :=
      algebraicLineBundleFirstChernClass_of_iso V (d i) hIso
    dsimp only [algebraicLineBundleFirstChernClass] at hChern
    rw [← hChern]

end HodgeAtoms
