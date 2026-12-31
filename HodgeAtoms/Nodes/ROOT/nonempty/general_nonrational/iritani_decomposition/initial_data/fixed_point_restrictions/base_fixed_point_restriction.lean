module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import Mathlib.Topology.Algebra.Group.Units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Equivariant restriction of each base slice class `c_i` along the fixed-point inclusion
`i_Z : Z → W` equals the canonical equivariant lift of `ι^* φ_{X,i}` in `H_T^*(Z; ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.base_fixed_point_restriction"]
theorem baseFixedPointRestriction
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    let hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z :=
      masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
    let inclZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (q : ℕ) (i : ιX q),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ q).hom
        (c.1 q i) =
        pull (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q
          (pull (TopCat.ofHom (Point.continuousMap inclZ)) q (bX q i)) := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  intro hZ inclZ c q i
  let φhat : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φ : W[X,I] ⟶ X := φhat ≫ fst X Pline
  have hcomp : g.centerComponent ≫ φ = inclZ := by
    apply Over.OverMorphism.ext
    change (g.centerComponent.left ≫ (masterBlowupBlowdown X I).left) ≫ (fst X Pline).left = I.subschemeι
    rw [g.center_over, Category.assoc]
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    rw [he, Category.comp_id]
  let F := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φ (t • w) = t • Point.continuousMap φ w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φ (t • w) = Point.map φ w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
      φhat ≫ fst X Pline = w ≫ φhat ≫ fst X Pline
    have he : g.action.smul ≫ φhat = ((T).X ◁ φhat) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline = snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhat) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hmap :
      borelApproximationMap (Point.continuousMap g.centerComponent) hZ q ≫
        (borelApproximationMap (Point.continuousMap φ) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) =
      finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q ≫
        TopCat.ofHom (Point.continuousMap inclZ) := by
    apply TopCat.ext
    intro x
    refine Quotient.inductionOn x fun p => ?_
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (borelApproximationMap (Point.continuousMap φ) hφ q
          (borelApproximationMap (Point.continuousMap g.centerComponent) hZ q
            (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2))) =
      Point.continuousMap inclZ
        (TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
          (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2))
    rw [borelApproximationMap_mk, borelApproximationMap_mk]
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (Quotient.mk (MulAction.orbitRel ℂˣ _) _) =
      Point.continuousMap inclZ
        (TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
          (Quotient.mk (MulAction.orbitRel ℂˣ _) _))
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk]
    change (p.2 ≫ g.centerComponent) ≫ φ = p.2 ≫ inclZ
    rw [Category.assoc, hcomp]
  have hL :
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ q).hom
        (c.1 q i) =
      (F.map (borelApproximationMap (Point.continuousMap g.centerComponent) hZ q ≫
        (borelApproximationMap (Point.continuousMap φ) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q)).op).hom (bX q i) := by
    rw [op_comp, F.map_comp]
    rfl
  have hR :
      pull (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q
        (pull (TopCat.ofHom (Point.continuousMap inclZ)) q (bX q i)) =
      (F.map (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q ≫
        TopCat.ofHom (Point.continuousMap inclZ)).op).hom (bX q i) := by
    rw [op_comp, F.map_comp]
    rfl
  rw [hL, hR, hmap]

end HodgeAtoms
