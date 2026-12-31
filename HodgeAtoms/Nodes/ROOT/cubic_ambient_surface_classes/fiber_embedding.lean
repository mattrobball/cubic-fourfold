module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_x
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1

import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.def.cubic_fourfold.analytic_transport.biholomorphism.api
import HodgeAtoms.Nodes.def.parameter_space_of_cubics.api
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import Mathlib.Topology.Sheaves.Abelian

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The canonical inclusion of the cubic fiber into projective five-space over ℂ. -/
noncomputable def cubicFiberEmbedding
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    cubicFiberX b ⟶ (standardProjectiveO1 5).1 :=
  Over.homMk
    (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom
        «def.parameter_space_of_cubics».2.1.ι ≫ universalAmbientProjection)
    (by
      let C := «def.parameter_space_of_cubics»
      let U := «def.parameter_space_of_cubics.universal_hypersurface»
      let a := pullback.fst C.2.2.2 b.left
      let s := pullback.snd C.2.2.2 b.left
      let j : C.2.2.1 ⟶ U.left := pullback.fst U.hom C.2.1.ι
      let p : U.left ⟶ C.1.left := U.hom
      let q : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ⟶ Spec (.of ℂ) :=
        (standardProjectiveO1 5).1.hom
      have hAmbient : universalAmbientProjection ≫ q = p ≫ C.1.hom :=
        (congrArg (fun f => universalAmbientProjection ≫ f)
          (standardProjectiveO1_hom_eq_projToSpec 5)).trans
          universalAmbientProjection_comp_projToSpec
      have hFamily : j ≫ p = C.2.2.2 ≫ C.2.1.ι :=
        cubicParameterFamily_isPullback.w
      have hPoint : b.left ≫ (C.2.1.ι ≫ C.1.hom) = 𝟙 _ := Over.w b
      change (a ≫ j ≫ universalAmbientProjection) ≫ q = s
      calc
        _ = a ≫ j ≫ (universalAmbientProjection ≫ q) := by
          simp only [Category.assoc]
        _ = a ≫ j ≫ (p ≫ C.1.hom) := congrArg (fun f => a ≫ j ≫ f) hAmbient
        _ = a ≫ (j ≫ p) ≫ C.1.hom := by simp only [Category.assoc]
        _ = (a ≫ C.2.2.2) ≫ (C.2.1.ι ≫ C.1.hom) := by
          rw [hFamily]
          simp only [Category.assoc]
        _ = (s ≫ b.left) ≫ (C.2.1.ι ≫ C.1.hom) :=
          congrArg (fun f => f ≫ (C.2.1.ι ≫ C.1.hom)) pullback.condition
        _ = s := by simp only [Category.assoc, hPoint, Category.comp_id])

/-- On schemes, the canonical fiber inclusion is the composite of the two pullback
projections with the universal ambient projection. -/
theorem cubicFiberEmbedding_left
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    (cubicFiberEmbedding b).left =
      pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left ≫
        pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom
          «def.parameter_space_of_cubics».2.1.ι ≫ universalAmbientProjection := by
  rfl

end HodgeAtoms
