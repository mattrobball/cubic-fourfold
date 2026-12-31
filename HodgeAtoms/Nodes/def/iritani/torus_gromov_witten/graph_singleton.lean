module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_cartesian
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.action
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.loopIso
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.graph_vectors.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.retraction.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_point
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

set_option backward.isDefEq.respectTransparency false in
/-- At a single finite level, the primary coefficient for one homology class pulls
back to its rank-one coefficient along the graphs of nonnegative powers. The
test class supplies just the specified homogeneous component on the point. -/
theorem rankTwo_graph_singleton
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [act : MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [cont : ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over))
    (a b c d : ℤ) (φ : T₂ ⟶ T₂) (ψ : (Bool → ℂˣ) →* (Bool → ℂˣ)) (hψ : Continuous ψ)
    (hφ : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T₂).X)
      (i : Bool), TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (p ≫ φ.hom.hom) ⟨i⟩ =
        ψ (fun j => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p ⟨j⟩) i)
    (hcomp : ∀ i j : ℤ, ψ.comp (loopCocharacter i j) =
      loopCocharacter (a*i+c*j) (b*i+d*j))
    (β : representedStableMapNumericalFiber V δ) (s : ℕ) :
    let hsmul : Continuous (fun p : (Bool → ℂˣ) × ComplexPoint V.over => ψ p.1 • p.2) :=
      (hψ.comp continuous_fst).smul continuous_snd
    let newAct := MulAction.compHom (ComplexPoint V.over) ψ
    let newCont : @ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over) newAct.toSMul _ _ :=
      ⟨hsmul⟩
    let w := fun l : Fin n => @torusBorelPullback Bool Bool (ComplexPoint V.over) (ComplexPoint V.over)
      _ newAct _ act _ _ newCont cont ψ hψ (ContinuousMap.id _) (fun _ _ => rfl) (v l)
    letI : MulAction (Bool → ℂˣ) (ComplexPoint V.over) := newAct
    ∃ D : FiniteBorelDescendantStage PUnit.{1} n (2*s) (4*s)
        (torusBorelApproximation Bool (ComplexPoint V.over) s) (torusBorelApproximation Bool PUnit.{1} s),
      D.v PUnit.unit = gwVirtualDimension V n β.val.2 ∧
      (0 ≤ gwVirtualDimension V n β.val.2 + s →
      ∀ i j : ℕ, i = 1 ∨ j = 1 →
      letI : MulAction (Bool → ℂˣ) (ComplexPoint V.over) := act
      let u := a*i+c*j
      let t := b*i+d*j
      letI : ModObj (T₁).X V.over := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
      letI := loopCocharacterAction u t (ComplexPoint V.over)
      letI := loopCocharacterAction_continuousSMul u t (ComplexPoint V.over)
      ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint V.over) s) (borelApproximation PUnit s),
        IsGeometricStableMapBorelStage V n β.val.2 s A →
        ∀ (q : ℕ) (hq : q ≤ s) (z : torusBorelCohomology Bool PUnit.{1}),
          (z.val s) q =
            (HomologicalComplex.homologyMap
              ((betti_hc_cochain_comparison ℂ).choose (torusBorelApproximation Bool PUnit.{1} s)).inv q).hom
              (finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
                (fun _ => δ) (fun _ => True) (by intro l; simp)
                (D.reindex Subtype.val) (fun l => (w l).val s) (fun _ => 0) q) →
          (torusBorelOneParameterRestriction i j PUnit.{1} z) q =
            borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s hq
              ((HomologicalComplex.homologyMap
                ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv q).hom
                (finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
                  (fun _ => δ) (fun _ => True) (by intro l; simp)
                  (A.reindex Subtype.val)
                  (fun l => borelStageRestriction (ComplexPoint V.over) s
                    (torusBorelOneParameterRestriction u t (ComplexPoint V.over) (v l)))
                  (fun _ => 0) q))) := by
  intro hsmul newAct newCont w
  obtain ⟨e, he⟩ := standardPairLoopTorusIso
  let hT : IsSplitTorusOver T₂ :=
    ⟨ULift Bool, inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  have : Smooth (G₂).X.hom := splitTorus_smooth 2
  have : IsAffineHom (G₂).X.hom := splitTorus_isAffineHom 2
  have : IsIso e.inv.hom.hom.left := by infer_instance
  have : Smooth (T₂).X.hom := by rw [← Over.w e.inv.hom.hom]; infer_instance
  have : IsAffineHom (T₂).X.hom := by rw [← Over.w e.inv.hom.hom]; infer_instance
  have compat := @rankTwoCoordinateAction e he φ ψ hφ V _ act action
  letI := newAct
  letI := newCont
  obtain ⟨D, hv, hd⟩ := exists_geometricRankTwoStage V T₂ hT (e.hom ≫ φ) n s β.val.2 compat
  rw [show 4*s = 2*(2*s) by omega]
  refine ⟨D, hv, ?_⟩
  intro hk i j hij u t
  have hc := loopCocharacter_comp_scheme e he φ ψ hφ i j u t (hcomp i j)
  obtain ⟨F, hF, hsplit, heq⟩ := torusPowerGraph s i j
  let L : C(TorusVectors Unit s, TorusVectors Bool s) := F.comp ⟨fun x => x (), continuous_apply ()⟩
  have hL : ∀ (r : Unit → ℂˣ) x, L (r • x) = loopCocharacter i j (r ()) • L x :=
    fun r x => heq (r ()) (x ())
  letI := act
  letI := cont
  letI := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
  letI := loopCocharacterAction u t (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul u t (ComplexPoint V.over)
  intro A hA q hq z hz
  letI := newAct
  have hgeom := rankTwo_graph_cartesian V hT (e.hom ≫ φ) n s β.val.2 hk D hd i j hij
    e he F hF heq u t hc A hA
  obtain ⟨l,g,hl,hg,comp⟩ := hgeom
  obtain ⟨b₀,hb⟩ : ∃ b₀ : Bool, ∀ x, F x b₀ = x := by
    rcases hij with hi|hj
    · exact ⟨true, hsplit true hi⟩
    · exact ⟨false, hsplit false hj⟩
  have hinj := torusGraph_homology_injective ℂ PUnit.{1} s b₀ (fun _ _ => rfl) F hb l hl
  have h₁ := hA.v_eq PUnit.unit
  have hc' := IsPrimaryCartesianComparison.coefficient δ A D l g comp (by omega) hinj
    (h₁.trans hv.symm) (by rw [h₁]; exact hk)
  refine (torusBorelOneParameterRestriction_stage_point i j s q hq L hL l
    (fun x y => hl (x ()) y) z _ hz).trans ?_
  letI := act
  have hp := hc' (fun k => (w k).val s)
    (fun k => borelStageRestriction (ComplexPoint V.over) s
      (torusBorelOneParameterRestriction u t (ComplexPoint V.over) (v k)))
    (fun k => @torusBorelOneParameterRestriction_stage (ComplexPoint V.over) (ComplexPoint V.over)
      _ _ newAct newCont act cont u t i j ψ hψ (hcomp i j)
      (ContinuousMap.id _) (fun _ _ => rfl) (ContinuousMap.id _)
      (fun r x => by
        change loopCocharacter u t r • x = ψ (loopCocharacter i j r) • x
        exact congrArg (fun y : Bool → ℂˣ => y • x) (DFunLike.congr_fun (hcomp i j).symm r))
      (fun _ => rfl) s L hL (v k) g (fun x y => hg (x ()) y)) q
  rw [hp]

end HodgeAtoms
