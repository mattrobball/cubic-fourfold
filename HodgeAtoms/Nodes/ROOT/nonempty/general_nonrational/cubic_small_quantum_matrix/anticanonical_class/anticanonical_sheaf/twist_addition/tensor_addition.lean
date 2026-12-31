module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic in six variables, the twists on the canonical
cubic hypersurface are the restrictions of the native projective twists associated
to the graded shifts `R(k)_n = R_(n+k)`. Tensoring any two integer twists gives the
twist indexed by their sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.tensor_addition"]
theorem cubicHypersurface_twist_tensor_addition
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (a b : ℤ) :
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let twist : ℤ → Scheme.Modules X := fun k =>
      (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k)
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist a) ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist b) ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist (a + b)) ∧
      Nonempty
        (TauCeti.SheafOfModules.tensorProduct X.sheaf (twist a) (twist b) ≅
          twist (a + b)) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P := Proj A
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  let twist : ℤ → Scheme.Modules X := fun k =>
    (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
  have hcover : ⨆ j : Fin 6, Proj.basicOpen A (MvPolynomial.X j) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    intro p hp
    have h0 : GradedRing.proj A 0 p = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
    have hc : p.coeff 0 = 0 := by
      have := congrArg (fun q : MvPolynomial _ _ => q.coeff 0) h0
      rw [GradedRing.proj_apply] at this
      erw [MvPolynomial.decomposition.decompose'_apply,
        MvPolynomial.coeff_homogeneousComponent] at this
      simpa using this
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨j, Set.mem_univ _, hj⟩
  have hdegree : ∀ j : Fin 6, MvPolynomial.X j ∈ A 1 := by
    intro j
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_X ℂ j)
  have hproj : TauCeti.SheafOfModules.tensorProduct P.sheaf
      (Proj.twistingSheaf A a) (Proj.twistingSheaf A b) ≅
        Proj.twistingSheaf A (a + b) := by
    exact Proj.twistingSheaf.tensorProductIso
      (fun j : Fin 6 => MvPolynomial.X j)
      hdegree hcover a b
  have hA : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      (Proj.twistingSheaf A a) := HodgeAtoms.projectiveSpaceTwistInvertible a
  have hB : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      (Proj.twistingSheaf A b) := HodgeAtoms.projectiveSpaceTwistInvertible b
  have hSum : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      (Proj.twistingSheaf A (a + b)) := HodgeAtoms.projectiveSpaceTwistInvertible (a + b)
  let LaX := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A a)
  let LbX := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A b)
  let αX : MonoidalCategory.tensorObj LaX LbX ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf (twist a) (twist b) :=
    LaX.tensorUnderlyingIso LbX ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf (twist a) (twist b)).symm
  let αP : MonoidalCategory.tensorObj (Proj.twistingSheaf A a)
      (Proj.twistingSheaf A b) ≅
      TauCeti.SheafOfModules.tensorProduct P.sheaf
        (Proj.twistingSheaf A a) (Proj.twistingSheaf A b) :=
    (Proj.twistingSheaf A a).tensorUnderlyingIso (Proj.twistingSheaf A b) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso P.sheaf
        (Proj.twistingSheaf A a) (Proj.twistingSheaf A b)).symm
  have hδ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i)
      (Proj.twistingSheaf A a) (Proj.twistingSheaf A b)) := by
    exact Scheme.Modules.isIso_pullback_δ i
      (Proj.twistingSheaf A a) (Proj.twistingSheaf A b)
  let e2 : MonoidalCategory.tensorObj LaX LbX ≅
      (Scheme.Modules.pullback i).obj
        (MonoidalCategory.tensorObj (Proj.twistingSheaf A a) (Proj.twistingSheaf A b)) :=
    (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i)
      (Proj.twistingSheaf A a) (Proj.twistingSheaf A b))).symm
  let e3 : (Scheme.Modules.pullback i).obj
        (MonoidalCategory.tensorObj (Proj.twistingSheaf A a) (Proj.twistingSheaf A b)) ≅
          twist (a + b) :=
    (Scheme.Modules.pullback i).mapIso (αP.trans hproj)
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist a) := by
    dsimp [twist]
    infer_instance
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist b) := by
    dsimp [twist]
    infer_instance
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist (a + b)) := by
    dsimp [twist]
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
        (Proj.twistingSheaf A (a + b)) := hSum
    infer_instance
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance
  · exact ⟨αX.symm ≪≫ e2 ≪≫ e3⟩

end HodgeAtoms
