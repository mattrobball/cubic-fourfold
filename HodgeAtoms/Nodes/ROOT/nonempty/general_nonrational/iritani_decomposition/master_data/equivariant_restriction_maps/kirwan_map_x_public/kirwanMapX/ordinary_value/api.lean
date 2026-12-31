module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Setting `λ = 0` sends the degree-two class `x + c λ` to `x`. -/
private theorem setLambdaZero_degree_two (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          y =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ) :
    (setLambdaZero F htriv 2).hom y = x := by
  let e : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) :=
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (2 + 1) → ℂ); simp⟩
  let s : TopCat.of F ⟶ borelApproximation F 2 := TopCat.ofHom
    { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) e x
      continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id) }
  have hc : ∀ (t : ℂˣ) (a : F), ContinuousMap.const F PUnit.unit.{1} (t • a) =
      t • ContinuousMap.const F PUnit.unit.{1} a := fun _ _ => Subsingleton.elim _ _
  let q := borelApproximationMap (ContinuousMap.const F PUnit.unit.{1}) hc 2
  have hsp : s ≫ finiteModelProjection F htriv 2 = 𝟙 (TopCat.of F) := by
    ext a
    exact finiteModelProjection_mk F htriv 2 e a
  have h1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (s ≫ finiteModelProjection F htriv 2) 2).hom x = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((congrArg (fun q =>
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) q 2)
        hsp).trans (TopCat.singularCohomologyMap_id (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.of F) 2))) x
  let o : borelApproximation PUnit.{1} 2 := TauCeti.BalancedProduct.mk ℂˣ
    (E := Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) e PUnit.unit
  have hsq : s ≫ q = TopCat.const o := by
    ext b
    exact borelApproximationMap_mk (ContinuousMap.const F PUnit.unit.{1}) hc 2 e b
  have h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) s 2).hom (borelLambda F ℂ 2) = 0 := by
    refine (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) s 2).hom (borelRestriction_borelLambda_two _ hc).symm).trans ?_
    have hconst : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (s ≫ q) 2 = 0 := by
      rw [hsq]
      exact TopCat.singularCohomologyMap_const_eq_zero (Y := TopCat.of F) o two_ne_zero
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) s q 2).symm.trans hconst)) (borelLambda PUnit.{1} ℂ 2)
  refine (singularCohomologyMap_trivial_degree_two F htriv y x c h s).trans ?_
  exact (congrArg₂ (· + ·) h1 ((congrArg (c • ·) h2).trans (smul_zero c))).trans (add_zero x)

/-- The base Kirwan map sends a degree-two class whose restriction to `X` is `x + c λ` to `x`. -/
@[blueprint "kirwan_map_x_degree_two"]
theorem kirwanMapX_of_restriction
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (hf : ∀ (t : ℂˣ) (a : ComplexPoint X), Point.continuousMap g.infinityComponent (t • a) =
        t • Point.continuousMap g.infinityComponent a)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (x : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2) (c : ℂ),
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent) hf 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda (ComplexPoint X) ℂ →
      (kirwanMapX g 2).hom ξ = x := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  refine fun hf ξ x c h => ?_
  have hk : (kirwanMapX g 2).hom ξ = (setLambdaZero (ComplexPoint X) (fun _ _ => rfl) 2).hom
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hf 2).hom
        ξ) := by
    unfold kirwanMapX
    rfl
  exact hk.trans (setLambdaZero_degree_two (ComplexPoint X) (fun _ _ => rfl) _ x c h)

end HodgeAtoms
