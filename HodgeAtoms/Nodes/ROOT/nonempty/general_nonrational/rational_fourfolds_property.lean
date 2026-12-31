module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reach
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.property_of_reach
import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

/-- Every smooth connected projective complex variety `Y` of Krull dimension four that is
birational over `ℂ` to projective 4-space `ℙ⁴_ℂ` satisfies the Euler triple-root property `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property"]
theorem rationalFourfoldsProperty (Y : SmoothProjectiveComplexVariety)
    (hdim : topologicalKrullDim Y.scheme = 4)
    (hBir : Scheme.BirationalOver Y.structureMap
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    TripleRootProperty Y := by
  obtain ⟨hInt, hConn, hSmooth, hProj, -, -, -, -, hDimP4⟩ :=
    Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.properties
  let A := MvPolynomial.homogeneousSubmodule (Fin 5) ℂ
  let f : Proj A ⟶ Spec (CommRingCat.of ℂ) :=
    Proj.toSpecZero A ≫
      (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin 5) ℂ).toCommRingCatIso.op).symm.hom
  let P4 : SmoothProjectiveComplexVariety := {
    scheme := Proj A
    isIntegral := hInt
    structureMap := f
    smooth := hSmooth
    projective := hProj
  }
  have hMor : P4.structureMap = Proj.projToSpec (Fin 5) ℂ := by
    change Proj.toSpecZero A ≫
      (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin 5) ℂ).toCommRingCatIso.op).symm.hom =
      Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    congr 1
  let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) ℂ))
  let b := Proj.projToSpec (Fin 5) (ULift.{0} ℤ)
  let baseIso : pullback a b ≅
      pullback (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 5) (ULift.{0} ℤ)))) :=
    { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
      inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
        (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
  let projectiveIso : P4.scheme ≅ ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)) :=
    Proj.projBaseChangeIso (Fin 5) (ULift.{0} ℤ) ℂ ≪≫ baseIso
  have overBase :
      projectiveIso.hom ≫ ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) =
        P4.structureMap := by
    refine Eq.trans ?_ hMor.symm
    dsimp only [projectiveIso, Iso.trans_hom, ProjectiveSpace.toBase]
    erw [Category.assoc, pullback.lift_fst, Category.comp_id, Proj.projBaseChangeIso_hom_fst]
  have hPropP4 : TripleRootProperty P4 :=
    (Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_property.projectiveSpaceProperty
      (Y := P4) ⟨projectiveIso⟩).2.1
  have hBirIso :
      Scheme.BirationalOver P4.structureMap
        (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) :=
    ⟨Scheme.PartialIso.ofIso projectiveIso, by
      dsimp only [Scheme.PartialIso.IsOver, Scheme.PartialIso.ofIso, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc,
        ← Scheme.topIso_hom (ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ))),
        Iso.inv_hom_id_assoc, overBase, Scheme.topIso_hom]⟩
  have hBir' : Scheme.BirationalOver P4.over.hom Y.over.hom := hBirIso.trans hBir.symm
  have hReach : BlowupReach P4 Y := projective_reach hBir'
  exact (propertyOfReach P4 Y hReach hConn hDimP4 hPropP4).2.2

end HodgeAtoms
