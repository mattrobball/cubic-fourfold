module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Topology.CWComplex.Classical.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Topology
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Base step for the stage-2 Borel fibration of the standard projective line:
the second finite Borel model of a point carries a CW structure on its whole
underlying set, is Hausdorff, and its integral singular homology in degrees 1
and 3 vanishes. -/
@[blueprint "borel_stage2_base_cw_homology_vanishing"]
theorem borelStage2BaseCWAndHomologyVanishing :
    Nonempty (Topology.CWComplex (Set.univ : Set ↑(borelApproximation PUnit.{1} 2))) ∧
      T2Space ↑(borelApproximation PUnit.{1} 2) ∧
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 1) ∧
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 3) := by
  -- (1) Homeomorphism with CP^2 via the finite-model projective projection.
  let e : ↑(borelApproximation PUnit.{1} 2) ≃ₜ TauCeti.ComplexProjectiveSpace 2 :=
    (finiteModelProjectiveProjection_point_isHomeomorph (n := 2)).homeomorph
  -- (2) CW structure by closed-embedding transport of the standard CW structure on CP^2.
  have hCW :
      Nonempty (Topology.CWComplex (Set.univ : Set ↑(borelApproximation PUnit.{1} 2))) := by
    let _ : Topology.CWComplex (Set.univ : Set (TauCeti.ComplexProjectiveSpace 2)) :=
      TauCeti.ComplexProjectiveSpace.cwComplex 2
    have hf : Topology.IsClosedEmbedding
        (e.symm : TauCeti.ComplexProjectiveSpace 2 → ↑(borelApproximation PUnit.{1} 2)) :=
      e.symm.isClosedEmbedding
    have hC :
        (e.symm : TauCeti.ComplexProjectiveSpace 2 → ↑(borelApproximation PUnit.{1} 2)) ''
            Set.univ =
          Set.univ :=
      Set.image_univ_of_surjective e.symm.surjective
    have hD :
        (e.symm : TauCeti.ComplexProjectiveSpace 2 → ↑(borelApproximation PUnit.{1} 2)) ''
            (∅ : Set (TauCeti.ComplexProjectiveSpace 2)) =
          ∅ :=
      Set.image_empty _
    let _ : Topology.RelCWComplex (Set.univ : Set ↑(borelApproximation PUnit.{1} 2)) ∅ :=
      hf.relCWComplex hC hD
    exact ⟨Topology.RelCWComplex.toCWComplex Set.univ⟩
  -- (2') Hausdorff by transport along the homeomorphism.
  have hT2 : T2Space ↑(borelApproximation PUnit.{1} 2) :=
    Homeomorph.t2Space e.symm
  -- (3) Odd-degree integral singular homology vanishes on CP^2; transport to the Borel model.
  have hOdd (k : ℕ) (hk : Odd k) :
      IsZero (AlgebraicTopology.Singular.Homology ℤ (borelApproximation PUnit.{1} 2) k) := by
    have hCP :
        IsZero
          (((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of (TauCeti.ComplexProjectiveSpace 2))) :=
      TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := 2)
        (R := ModuleCat.of ℤ ℤ) hk
    have iso :
        ((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of ↑(borelApproximation PUnit.{1} 2)) ≅
          ((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) :=
      e.toHomotopyEquiv.singularHomologyIso (R := ModuleCat.of ℤ ℤ) k
    have hBorel :
        IsZero
          (((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of ↑(borelApproximation PUnit.{1} 2))) :=
      IsZero.of_iso hCP iso
    convert hBorel
  refine ⟨hCW, hT2, ?_, ?_⟩
  · exact (ModuleCat.isZero_iff_subsingleton).1 (hOdd 1 (by decide))
  · exact (ModuleCat.isZero_iff_subsingleton).1 (hOdd 3 (by decide))

end HodgeAtoms
