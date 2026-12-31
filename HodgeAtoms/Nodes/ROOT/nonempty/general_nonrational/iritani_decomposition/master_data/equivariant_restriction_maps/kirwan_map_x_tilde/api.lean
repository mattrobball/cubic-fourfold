module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- The Kirwan map is restriction along the special inclusion followed by the
specialization map defined by the Künneth evaluation at the ordinary divisor class. -/
theorem kirwanMapXTilde_eq_borelRestriction_comp_espec {X : Over S} {I : X.left.IdealSheafData}
    {g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}
    (h : DegenerationHyperplaneClasses g) (k : ℕ) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryAmbientSecondCountable
    ∀ (hf : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x),
      let D : H[ComplexPoint Bl[X,I],2] :=
        complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
          (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
            g.ordinaryCartier.toInvertibleSheaf.dual)
      let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val
      let K := (kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose k k
      let eval := DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Bl[X,I],k]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
          (by have hj := j.2.2; omega)).flip (power j.1))
      kirwanMapXTilde h k =
        borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hf k ≫
          ModuleCat.ofHom (eval.comp K.symm.toLinearMap) := by
  intro hf
  exact rfl

end HodgeAtoms
