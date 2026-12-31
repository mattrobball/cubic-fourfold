module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

@[blueprint "def.parameter_space_of_cubics"]
noncomputable def «def.parameter_space_of_cubics» :
    Σ PV : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)),
      Σ B : PV.left.Opens,
        Σ X : AlgebraicGeometry.Scheme,
          X ⟶ B.toScheme := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let U := «def.parameter_space_of_cubics.universal_hypersurface»
  let smoothPoints : Set PV.left :=
    {y | AlgebraicGeometry.Smooth (U.hom.fiberToSpecResidueField y)}
  have smoothPoints_open : IsOpen smoothPoints :=
    «def.parameter_space_of_cubics.smooth_fiber_locus»
  let B : PV.left.Opens := ⟨smoothPoints, smoothPoints_open⟩
  let X := pullback U.hom B.ι
  exact ⟨PV, B, X, pullback.snd U.hom B.ι⟩
