module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.smooth_finite_type_clopen_constant_relative_dimension
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_moves_point
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_glue
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_piece
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.log_radius_spread

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- A fixed neighborhood for the log-radius product, before taking cohomology. -/
@[blueprint "borel_fixed_tubular_stages"]
theorem borelFixedTubularStages
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    [MulAction ℂˣ ℝ] [ContinuousSMul ℂˣ ℝ]
    (hact : ∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r)
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (i : C(F, ComplexPoint Y)) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    ∀ (hi : ∀ (t : ℂˣ) (x : F), i (t • x) = t • i x)
    (_hemb : Topology.IsEmbedding i)
    (_hfixed : Set.range i = MulAction.fixedPoints ℂˣ (ComplexPoint Y)),
      ∃ U : SubMulAction ℂˣ (ℝ × ComplexPoint Y), IsOpen (U : Set (ℝ × ComplexPoint Y)) ∧
        ∃ hiU : ∀ x : ℝ × F, (x.1, i x.2) ∈ U,
          ∀ k, ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation (ℝ × F) k)
              (borelApproximation U k),
            TopCat.ofHom e.toFun =
              borelApproximationMap
                (⟨fun x => ⟨(x.1, i x.2), hiU x⟩,
                  (continuous_fst.prodMk (i.continuous.comp continuous_snd)).subtype_mk _⟩ :
                  C(ℝ × F, U)) (fun t x => Subtype.ext (Prod.ext rfl (hi t x.2))) k := by
  let _ := a
  let _ : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let _ : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have _ : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  let _ : MulAction Circle (ComplexPoint Y) := MulAction.compHom _ Circle.toUnits
  intro hi hemb hfixed
  obtain ⟨n, U, d, hU, hdisj, hcover, hd⟩ :=
    generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension Y.left Y.hom
  have hcircle (t : ℂˣ) (ht : ‖(t : ℂ)‖ = 1) : ∃ c : Circle, Circle.toUnits c = t :=
    ⟨⟨t, mem_sphere_zero_iff_norm.2 ht⟩, Units.ext rfl⟩
  have hfix : MulAction.fixedPoints Circle (ComplexPoint Y) = Set.range i := by
    rw [hfixed]
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨t, ht, hty⟩ := exists_unit_norm_smul_ne_of_not_fixed_point Y a y hn
      obtain ⟨c, rfl⟩ := hcircle t ht
      exact hty (hy c)
    · exact fun hy c => hy (Circle.toUnits c)
  let _ : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk Y.hom) := a
  let _ : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk Y.hom) := a
  have key := equivariantNeighborhoodRetraction_iUnion (K := Circle) (N := ComplexPoint Y)
    (fun k => MulAction.fixedPoints Circle (ComplexPoint Y) ∩ Point.overOpen (U k))
    (fun k => Point.overOpen (U k))
    (fun k l hkl => Set.disjoint_left.2 fun y hk hl =>
      Set.disjoint_left.1 (hdisj hkl) hk hl)
    (fun k => equivariantNeighborhoodRetraction_openPiece Y.hom (U k) (hU k) (d k) (hd k))
  have hS : (⋃ k, MulAction.fixedPoints Circle (ComplexPoint Y) ∩ Point.overOpen (U k)) =
      Set.range i := by
    rw [← hfix, ← Set.inter_iUnion, Set.inter_eq_left]
    intro y _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ y.underlying :
      y.underlying ∈ ⋃ i, (U i).carrier)
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  rw [hS] at key
  obtain ⟨V, h, hV, -, hiV, hh, hVs, hm, h0, h1, hf, hs⟩ := key
  refine borelLogRadiusStages_of_circleRetraction hact i hi hemb hfixed V hV
    (fun x => hiV ⟨x, rfl⟩) h hh ?_ hm h0 h1 (fun s x => hf s _ ⟨x, rfl⟩) ?_
  · intro t ht y hy
    obtain ⟨c, rfl⟩ := hcircle t ht
    exact hVs c y hy
  · intro t ht s y hy
    obtain ⟨c, rfl⟩ := hcircle t ht
    exact hs c s y hy

end HodgeAtoms
