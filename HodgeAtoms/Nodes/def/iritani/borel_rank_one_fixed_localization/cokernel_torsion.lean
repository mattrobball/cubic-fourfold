module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.CategoryTheory.Groupoid.Discrete
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.fixed_cover
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.mv_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The cokernel of fixed-point pullback on Borel cohomology is killed by a power of `λ`. -/
@[blueprint "borel_rank_one_fixed_localization_cokernel_torsion"]
theorem borelRankOneFixedLocalization_cokernel_torsion
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    (K : Type) [Field K] [CharZero K]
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
      ∃ N : ℕ, ∀ y : BorelCohomologyRing F K, ∃ x : BorelCohomologyRing (ComplexPoint Y) K,
        borelCohomologyRingPullback (R := K) i hi x = borelLambda F K ^ N * y := by
  let _ := a
  let : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  intro hi hemb hfixed
  obtain ⟨act, hact⟩ := borelRankOneFixedLocalization_fixed_cover Y a K F i hi hemb hfixed
  letI := act
  obtain ⟨ct, hct⟩ := hact
  letI := ct
  obtain ⟨_, hY, hF, U, V, W, hU, hV, hUV, hW, hiU, hbij, N, hNV, hNW⟩ := hct
  let py : C(ℝ × ComplexPoint Y, ComplexPoint Y) := ContinuousMap.snd
  let pf : C(ℝ × F, F) := ContinuousMap.snd
  let j : C(U, ℝ × ComplexPoint Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  let l : C(ℝ × F, U) := ⟨fun x => ⟨(x.1, i x.2), hiU x⟩,
    (continuous_fst.prodMk (i.continuous.comp continuous_snd)).subtype_mk _⟩
  have hl : ∀ (t : ℂˣ) (x : ℝ × F), l (t • x) = t • l x :=
    fun t x => Subtype.ext (Prod.ext rfl (hi t x.2))
  let Ypull := borelCohomologyRingPullback (R := K) py (fun _ _ => rfl)
  let Fpull := borelCohomologyRingPullback (R := K) pf (fun _ _ => rfl)
  let Upull := borelCohomologyRingPullback (R := K) j (fun _ _ => rfl)
  let Lpull := borelCohomologyRingPullback (R := K) l hl
  have hcomp (x : BorelCohomologyRing (ComplexPoint Y) K) :
      Fpull (borelCohomologyRingPullback (R := K) i hi x) = Lpull (Upull (Ypull x)) := by
    have eq₁ := borelCohomologyRingPullback_comp (R := K) i hi pf
      (fun _ _ => rfl) (fun t z => hi t z.2) x
    have eq₂ := borelCohomologyRingPullback_comp (R := K) (py.comp j)
      (fun _ _ => rfl) l hl (fun t z => hi t z.2) x
    have eq₃ := borelCohomologyRingPullback_comp (R := K) py (fun _ _ => rfl)
      j (fun _ _ => rfl) (fun _ _ => rfl) x
    rw [eq₃] at eq₂
    exact eq₁.symm.trans eq₂
  refine ⟨N, fun y => ?_⟩
  obtain ⟨b, hb⟩ := hbij.2 (Fpull y)
  obtain ⟨z, hz⟩ := borelMayerVietoris_lambda_lift K (ℝ × ComplexPoint Y)
    U V W hU hV hUV hW N hNW b
  obtain ⟨x, hx⟩ := hY.2 z
  refine ⟨x, hF.1 ?_⟩
  change Lpull b = Fpull y at hb
  change Upull z = borelLambda U K ^ N * b at hz
  change Ypull x = z at hx
  have hLambda : Lpull (borelLambda U K) = borelLambda (ℝ × F) K :=
    borelCohomologyRingPullback_lambda l hl
  have hLambda' : Fpull (borelLambda F K) = borelLambda (ℝ × F) K :=
    borelCohomologyRingPullback_lambda pf (fun _ _ => rfl)
  change Fpull (borelCohomologyRingPullback (R := K) i hi x) = Fpull (borelLambda F K ^ N * y)
  rw [hcomp, hx, hz, map_mul, map_pow, hLambda, hb, map_mul, map_pow, hLambda']

end HodgeAtoms
