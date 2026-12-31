module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.standard_projective_bertini_line.proj_twist_one_stacks_tauceti
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Stacks.Bertini.ProjectiveSubscheme Stacks.AmpleProjectiveImmersion

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The line of hyperplane sections from the integral model pulls back to O(1)
for the given embedding in the polynomial model over the complex numbers. -/
@[blueprint "standard_projective_bertini_line"]
theorem standardProjectiveBertiniLine (N : ℕ) {X : Scheme.{0}}
    (i : X ⟶ (standardProjectiveO1 N).1.left) :
    Nonempty ((Scheme.Modules.pullback
        ((i ≫ (standardProjectiveComparison N).hom) ≫
          Stacks.AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of ℂ)))).obj
        (twistingSheafAtUniverse.{0} N) ≅
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        (standardProjectiveO1 N).2).obj) := by
  let R := ULift.{0, 0} ℤ
  let a : R →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
  let : Algebra R ℂ := a.toAlgebra
  let A := homogeneousSubmodule (Fin (N + 1)) R
  let O : (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} N).Modules := twistingSheafAtUniverse N
  let p := Stacks.AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of ℂ))
  let u := (standardProjectiveComparison N).hom
  let g := Proj.projMap (Fin (N + 1)) R ℂ
  have hg : u ≫ p = g := by
    dsimp only [u]
    rw [standardProjectiveComparison.eq_def]
    exact IsPullback.isoPullback_hom_snd _
  have hX (j : Fin (N + 1)) : MvPolynomial.X (R := R) j ∈ A 1 :=
    (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R j)
  have hcov := Proj.iSup_basicOpen_eq_top A (MvPolynomial.X (R := R) (σ := Fin (N + 1)))
    (Proj.irrelevant_le_span_range_X (Fin (N + 1)) R)
  obtain ⟨e⟩ := projTwistOne_stacks_tauCeti A
  let f : (Scheme.Modules.pullback g).obj O ≅
      Proj.twistingSheaf (homogeneousSubmodule (Fin (N+1)) ℂ) 1 :=
    (Scheme.Modules.pullback g).mapIso e ≪≫
      Proj.pullbackTwistingSheafIso _ (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) R ℂ)
        _ hX hcov 1
  have he : (i ≫ u) ≫ p = i ≫ g :=
    (Category.assoc i u p).trans (congrArg (i ≫ ·) hg)
  change Nonempty ((Scheme.Modules.pullback ((i ≫ u) ≫ p)).obj O ≅
    (Scheme.Modules.pullback i).obj (standardProjectiveO1 N).2.obj)
  refine ⟨eqToIso (congrArg (fun m => (Scheme.Modules.pullback m).obj O) he) ≪≫
    ((Scheme.Modules.pullbackComp i g).app O).symm ≪≫
    (Scheme.Modules.pullback i).mapIso ?_⟩
  simpa only [standardProjectiveO1.eq_def] using! f

end HodgeAtoms
