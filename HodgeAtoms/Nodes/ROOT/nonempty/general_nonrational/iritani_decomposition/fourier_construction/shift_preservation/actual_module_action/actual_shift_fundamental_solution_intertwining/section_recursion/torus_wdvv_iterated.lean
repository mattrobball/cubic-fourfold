module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_smul
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.Compactness.LocallyCompact
import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

variable {Y : Type} [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]

/-- The first coordinate subgroup `s ↦ (s, 1)` of `Bool → ℂˣ`. -/
theorem loopCocharacter_one_zero_apply (t : ℂˣ) :
    loopCocharacter 1 0 t = fun i => if i then t else 1 := by
  funext i
  cases i <;> simp [loopCocharacter]

/-- The second coordinate subgroup `s ↦ (1, s)` of `Bool → ℂˣ`. -/
theorem loopCocharacter_zero_one_apply (t : ℂˣ) :
    loopCocharacter 0 1 t = fun i => if i then 1 else t := by
  funext i
  cases i <;> simp [loopCocharacter]

/-- Every element of `Bool → ℂˣ` is the product of its two coordinate subgroups. -/
theorem bool_units_eq_mul (g : Bool → ℂˣ) :
    g = loopCocharacter 1 0 (g true) * loopCocharacter 0 1 (g false) := by
  funext i
  cases i <;> simp [loopCocharacter_one_zero_apply, loopCocharacter_zero_one_apply]

/-- The two coordinate circle actions on a space with a `Bool → ℂˣ` action commute. -/
theorem coord_smul_comm (s t : ℂˣ) (y : Y) :
    (loopCocharacter 1 0 s) • ((loopCocharacter 0 1 t) • y) =
      (loopCocharacter 0 1 t) • ((loopCocharacter 1 0 s) • y) := by
  rw [← mul_smul, ← mul_smul]
  congr 1
  funext i
  cases i <;>
    simp [loopCocharacter_one_zero_apply, loopCocharacter_zero_one_apply, mul_comm]

/-- The residual action of the second circle on the finite Borel model for the first
circle: it acts on the labels of the balanced product. -/
@[instance_reducible]
def torusBorelResidualMulAction (k : ℕ) :
    MulAction ℂˣ ↥(@borelApproximation Y _ (loopCocharacterAction 1 0 Y) k) where
  smul t := by
    letI := loopCocharacterAction 1 0 Y
    exact TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 t) • y)
      (fun g y => (coord_smul_comm g t y).symm)
  one_smul z := by
    obtain ⟨⟨v,y⟩, rfl⟩ := Quotient.exists_rep z
    letI := loopCocharacterAction 1 0 Y
    show TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 (1 : ℂˣ)) • y)
        (fun g y => (coord_smul_comm g 1 y).symm) (TauCeti.BalancedProduct.mk ℂˣ v y) = _
    simp only [TauCeti.BalancedProduct.mapRight_mk, map_one, one_smul]
  mul_smul s t z := by
    obtain ⟨⟨v,y⟩, rfl⟩ := Quotient.exists_rep z
    letI := loopCocharacterAction 1 0 Y
    show TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 (s * t)) • y)
        (fun g y => (coord_smul_comm g (s * t) y).symm) (TauCeti.BalancedProduct.mk ℂˣ v y) =
      TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 s) • y)
        (fun g y => (coord_smul_comm g s y).symm)
        (TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 t) • y)
          (fun g y => (coord_smul_comm g t y).symm) (TauCeti.BalancedProduct.mk ℂˣ v y))
    simp only [TauCeti.BalancedProduct.mapRight_mk, map_mul, mul_smul]

/-- The residual action on a representative of the balanced product. -/
theorem torusBorelResidual_smul_mk (k : ℕ) (t : ℂˣ)
    (v : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) (y : Y) :
    letI := loopCocharacterAction 1 0 Y
    @SMul.smul ℂˣ _ (torusBorelResidualMulAction (Y := Y) k).toSMul t
        (TauCeti.BalancedProduct.mk ℂˣ v y) =
      TauCeti.BalancedProduct.mk ℂˣ v ((loopCocharacter 0 1 t) • y) := by
  letI := loopCocharacterAction 1 0 Y
  show TauCeti.BalancedProduct.mapRight (fun y => (loopCocharacter 0 1 t) • y)
      (fun g y => (coord_smul_comm g t y).symm) (TauCeti.BalancedProduct.mk ℂˣ v y) = _
  rw [TauCeti.BalancedProduct.mapRight_mk]

/-- The residual action of the second circle on a finite Borel model is continuous. -/
theorem torusBorelResidual_continuousSMul [ContinuousSMul (Bool → ℂˣ) Y] (k : ℕ) :
    letI := torusBorelResidualMulAction (Y := Y) k
    ContinuousSMul ℂˣ ↥(@borelApproximation Y _ (loopCocharacterAction 1 0 Y) k) := by
  letI := torusBorelResidualMulAction (Y := Y) k
  letI := loopCocharacterAction_continuousSMul 0 1 Y
  letI := loopCocharacterAction 1 0 Y
  refine ⟨?_⟩
  refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quotient_mk' ?_
  have hcont : Continuous (fun p : ℂˣ × (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × Y) =>
      @TauCeti.BalancedProduct.mk _ Y ℂˣ _ _ (loopCocharacterAction 1 0 Y) p.2.1
        (@SMul.smul ℂˣ Y (loopCocharacterAction 0 1 Y).toSMul p.1 p.2.2)) :=
    continuous_quotient_mk'.comp
      ((continuous_snd.fst).prodMk (continuous_smul.comp (continuous_fst.prodMk continuous_snd.snd)))
  exact hcont.congr fun ⟨t, v, y⟩ => by
    show TauCeti.BalancedProduct.mk ℂˣ v ((loopCocharacter 0 1 t) • y) =
      @SMul.smul ℂˣ _ (torusBorelResidualMulAction (Y := Y) k).toSMul t
        (TauCeti.BalancedProduct.mk ℂˣ v y)
    exact (torusBorelResidual_smul_mk k t v y).symm

/-- A `Bool → ℂˣ` action is the composite of its two coordinate circle actions. -/
theorem bool_smul_eq_coord (g : Bool → ℂˣ) (y : Y) :
    g • y = (loopCocharacter 1 0 (g true)) •
      ((loopCocharacter 0 1 (g false)) • y) := by
  conv_lhs => rw [bool_units_eq_mul g]
  rw [mul_smul]

/-- The identification of the iterated finite Borel model
`(E_k ×_{ℂˣ} (E_k ×_{ℂˣ} Y))` for the two coordinate circles with the rank-two finite
Borel model `E_k ×_{(ℂˣ)²} Y`, as a map of balanced products. -/
def torusBorelIteratedMap (k : ℕ) :
    ↥(@borelApproximation ↥(@borelApproximation Y _ (loopCocharacterAction 1 0 Y) k) _
        (torusBorelResidualMulAction (Y := Y) k) k) →
      ↥(torusBorelApproximation Bool Y k) := by
  letI := loopCocharacterAction 1 0 Y
  letI := torusBorelResidualMulAction (Y := Y) k
  exact Quotient.lift (fun p : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) ×
        ↥(borelApproximation Y k) =>
      Quotient.lift (fun q : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × Y =>
        TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          ((fun i : Bool => if i then q.1 else p.1) : TorusVectors Bool k) q.2)
        (fun q₁ q₂ hq => by
          obtain ⟨v₁, y₁⟩ := q₁
          obtain ⟨v₂, y₂⟩ := q₂
          obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hq
          have hv : t • v₂ = v₁ := congrArg Prod.fst ht
          have hy : t • y₂ = y₁ := congrArg Prod.snd ht
          exact (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr
            ⟨loopCocharacter 1 0 t, by
              funext i
              cases i
              · change (1 : ℂˣ) • p.1 = p.1
                exact one_smul ℂˣ p.1
              · change (t ^ (1 : ℤ)) • v₂ = v₁
                rw [zpow_one]
                exact hv, hy⟩) p.2)
    (fun p₁ p₂ hp => by
      obtain ⟨w, z⟩ := p₁
      obtain ⟨w', z'⟩ := p₂
      obtain ⟨s, hs⟩ := MulAction.orbitRel_apply.mp hp
      have hw : w = s • w' := (congrArg Prod.fst hs).symm
      have hz : z = s • z' := (congrArg Prod.snd hs).symm
      obtain ⟨⟨v', y'⟩, rfl⟩ := Quotient.exists_rep z'
      have hz2 : z = TauCeti.BalancedProduct.mk ℂˣ v' ((loopCocharacter 0 1 s) • y') := by
        rw [hz]
        exact torusBorelResidual_smul_mk k s v' y'
      subst hw
      subst hz2
      show TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          ((fun i : Bool => if i then v' else s • w') : TorusVectors Bool k)
            ((loopCocharacter 0 1 s) • y') =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          ((fun i : Bool => if i then v' else w') : TorusVectors Bool k) y'
      exact (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr
        ⟨loopCocharacter 0 1 s, by
          funext i
          cases i
          · change (s ^ (1 : ℤ)) • w' = s • w'
            rw [zpow_one]
          · change (1 : ℂˣ) • v' = v'
            exact one_smul ℂˣ v', rfl⟩)

/-- The inverse identification of the rank-two finite Borel model with the iterated
model for the two coordinate circles. -/
def torusBorelIteratedMapInv (k : ℕ) :
    ↥(torusBorelApproximation Bool Y k) →
      ↥(@borelApproximation ↥(@borelApproximation Y _ (loopCocharacterAction 1 0 Y) k) _
        (torusBorelResidualMulAction (Y := Y) k) k) := by
  letI := loopCocharacterAction 1 0 Y
  letI := torusBorelResidualMulAction (Y := Y) k
  exact Quotient.lift (fun p : TorusVectors Bool k × Y =>
      TauCeti.BalancedProduct.mk ℂˣ (p.1 false)
        (TauCeti.BalancedProduct.mk ℂˣ (p.1 true) p.2))
    (fun p₁ p₂ hp => by
      obtain ⟨vec, x⟩ := p₁
      obtain ⟨vec', x'⟩ := p₂
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hp
      have hvec : vec = g • vec' := (congrArg Prod.fst hg).symm
      have hx : x = g • x' := (congrArg Prod.snd hg).symm
      have hvec_t : vec true = g true • vec' true := by
        have h := congrFun hvec true
        exact h
      have hvec_f : vec false = g false • vec' false := by
        have h := congrFun hvec false
        exact h
      have hinner : TauCeti.BalancedProduct.mk ℂˣ (vec true) x =
          @SMul.smul ℂˣ _ (torusBorelResidualMulAction (Y := Y) k).toSMul (g false)
            (TauCeti.BalancedProduct.mk ℂˣ (vec' true) x') := by
        rw [torusBorelResidual_smul_mk, hvec_t, hx, bool_smul_eq_coord,
          TauCeti.BalancedProduct.mk_smul_left]
        congr 1
        exact inv_smul_smul (g true) ((loopCocharacter 0 1 (g false)) • x')
      exact (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr ⟨g false, hvec_f.symm, hinner.symm⟩)

/-- The iterated finite Borel model for the two coordinate circles is homeomorphic to
the rank-two finite Borel model, by regrouping the balanced products. -/
def torusBorelIteratedHomeomorph (k : ℕ) :
    ↥(@borelApproximation ↥(@borelApproximation Y _ (loopCocharacterAction 1 0 Y) k) _
        (torusBorelResidualMulAction (Y := Y) k) k) ≃ₜ
      ↥(torusBorelApproximation Bool Y k) where
  toFun := torusBorelIteratedMap k
  invFun := torusBorelIteratedMapInv k
  left_inv z := by
    obtain ⟨⟨w, z'⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep z'
    rfl
  right_inv z := by
    obtain ⟨⟨vec, y⟩, rfl⟩ := Quotient.exists_rep z
    letI := loopCocharacterAction 1 0 Y
    letI := torusBorelResidualMulAction (Y := Y) k
    change TauCeti.BalancedProduct.mk (Bool → ℂˣ) ((fun i => if i then vec true else vec false) : TorusVectors Bool k) y = TauCeti.BalancedProduct.mk (Bool → ℂˣ) vec y
    congr 1
    funext i
    cases i <;> rfl
  continuous_toFun := by
    haveI : LocallyCompactSpace (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) :=
      Subtype.instLocallyCompactSpaceNe
    unfold torusBorelIteratedMap
    refine Continuous.quotient_lift ?_ _
    refine Topology.IsQuotientMap.continuous_lift_prod_right
      isQuotientMap_quotient_mk' ?_
    have hcont : Continuous
        (fun p : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) ×
          (Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) × Y) =>
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) ((fun i : Bool => if i then p.2.1 else p.1) : TorusVectors Bool k) p.2.2) :=
      continuous_quotient_mk'.comp
        ((continuous_pi_iff.mpr fun i => by
          cases i
          · exact continuous_fst
          · exact continuous_snd.fst).prodMk continuous_snd.snd)
    exact hcont.congr fun p => rfl
  continuous_invFun := by
    letI := loopCocharacterAction 1 0 Y
    letI := torusBorelResidualMulAction (Y := Y) k
    refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
    have inner : Continuous (fun p : TorusVectors Bool k × Y =>
        (TauCeti.BalancedProduct.mk ℂˣ (p.1 true) p.2 : ↥(borelApproximation Y k))) :=
      continuous_quotient_mk'.comp (((continuous_apply true).comp continuous_fst).prodMk continuous_snd)
    have outer : Continuous (fun p : Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ) ×
        ↥(borelApproximation Y k) =>
        (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 :
          ↥(borelApproximation ↥(borelApproximation Y k) k))) := continuous_quotient_mk'
    exact outer.comp (((continuous_apply false).comp continuous_fst).prodMk inner)

/-- The iterated identification sends the iterated fibre inclusion to the constant
fibre inclusion of the rank-two model. -/
theorem torusBorelIteratedHomeomorph_fibre (k : ℕ) (y : Y) :
    letI := loopCocharacterAction 1 0 Y
    letI := torusBorelResidualMulAction (Y := Y) k
    torusBorelIteratedHomeomorph (Y := Y) k
        (borelFibreInclusion ↥(borelApproximation Y k) k (borelFibreInclusion Y k y)) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ)
        (fun _ => ⟨Pi.single 0 1, by
          change Pi.single (0 : Fin (k + 1)) 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩) y := by
  letI := loopCocharacterAction 1 0 Y
  letI := torusBorelResidualMulAction (Y := Y) k
  rw [borelFibreInclusion_apply, borelFibreInclusion_apply]
  show TauCeti.BalancedProduct.mk (Bool → ℂˣ)
      (fun i : Bool => if i then
        (⟨Pi.single 0 1, by
          change Pi.single (0 : Fin (k + 1)) 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ :
          Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)) else
        (⟨Pi.single 0 1, by
          change Pi.single (0 : Fin (k + 1)) 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ :
          Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) y = _
  congr 1
  funext i
  cases i <;> rfl

/-- The one-parameter subgroup action of a loop cocharacter on complex points is the
rank-one algebraic action: this is the compatibility used for the Lefschetz class. -/
theorem isRankOneTorusAction_loopCocharacter (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (u v : ℤ) :
    letI : ModObj (T).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
    letI := loopCocharacterAction u v (ComplexPoint V.over)
    IsRankOneTorusAction V := by
  letI : ModObj (T).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
  letI := loopCocharacterAction u v (ComplexPoint V.over)
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint V.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint V.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  intro g x
  have hscalar : g • x = (g ≫ (loopTorusCocharacter u v).hom.hom) • x := by
    change CategoryStruct.comp (lift g x)
        (CategoryStruct.comp ((loopTorusCocharacter u v).hom.hom ▷ V.over)
          (ModObj.smul (M := (T₂).X) (X := V.over))) =
      CategoryStruct.comp (lift (g ≫ (loopTorusCocharacter u v).hom.hom) x)
        (ModObj.smul (M := (T₂).X) (X := V.over))
    rw [← Category.assoc, lift_whiskerRight]
  have hpoint : ∀ i : Bool, TauCeti.SplitTorus.schemePointsMulEquiv
        (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom)) ⟨i⟩ =
      loopCocharacter u v (TauCeti.SplitTorus.schemePointsMulEquiv
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) i := by
    intro i
    have hcomp : ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom) =
        ((ClosedPointAction.baseIso.hom ≫ g) ≫
          (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))).hom.hom) ≫
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
          (AddMonoidHom.toMultiplicative
            (u • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
              v • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))).hom.hom := by
      rw [loopTorusCocharacter_eq]
      simp only [Category.assoc]
      rfl
    rw [hcomp, TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap,
      TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
    cases i <;>
      simp [loopCocharacter, Finsupp.prod_single_index,
        TauCeti.SplitTorus.cocharEquiv_apply, AddMonoidHom.smul_apply,
        Finsupp.applyAddHom_apply, toAdd_ofAdd]
  have h2 := action (g ≫ (loopTorusCocharacter u v).hom.hom) x
  calc (TauCeti.SplitTorus.schemePointsMulEquiv
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x =
        (loopCocharacter u v (TauCeti.SplitTorus.schemePointsMulEquiv
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩)) • x := rfl
    _ = (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv
          (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom))
          ⟨i⟩) • x := by
        congr 1
        funext i
        exact (hpoint i).symm
    _ = (g ≫ (loopTorusCocharacter u v).hom.hom) • x := h2
    _ = g • x := hscalar.symm

/-- Multiplication by the equivariant parameter for a loop cocharacter action is
injective, by the Lefschetz class of the underlying variety. -/
theorem borelLambda_injective_loopCocharacter (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (u v : ℤ) :
    letI : ModObj (T).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
    letI := loopCocharacterAction u v (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul u v (ComplexPoint V.over)
    Function.Injective (fun w : BorelCohomologyRing (ComplexPoint V.over) ℂ =>
      borelLambda (ComplexPoint V.over) ℂ * w) := by
  letI : ModObj (T).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
  letI := loopCocharacterAction u v (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul u v (ComplexPoint V.over)
  have hact1 : IsRankOneTorusAction V := isRankOneTorusAction_loopCocharacter V action u v
  let n := TopologicalSpace.dim V.over.left
  have hdim : SmoothOfRelativeDimension n V.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral V.over.hom
  obtain ⟨a, ha⟩ := exists_borel_lefschetz_class V hact1 n
  exact borelLambda_injective_of_lefschetz_class (ComplexPoint V.over) a n
    (ordinaryCohomologyRing_vanish_above_dimension V n) ha

/-- The finite Borel model for the first circle at stage `k` is the space of complex
points of a smooth projective variety: the associated bundle of the stage torsor. -/
theorem exists_torusBorelStageVariety (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (k : ℕ) :
    letI : ModObj (T).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter 1 0).hom.hom V.over
    letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
    ∃ (B U : Over S) (_instU : ModObj (T).X U),
      letI := _instU
      ∃ (π : U ⟶ B) (Y : Over B.left)
        (cover : U ⊗ V.over ⟶ (Over.map B.hom).obj Y)
        (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
        (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} k)
        (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ
          borelApproximation (ComplexPoint V.over) k),
        BorelAssociatedBundleChart k U V.over B Y π cover coordinates eB eY ∧
        IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
          (ModObj.smul (M := (T).X) (X := V.over)) π Y cover ∧
        HodgeAtoms.Stack.IsFppfGTorsor (G := (T).X) π ∧
        IsIntegral ((Over.map B.hom).obj Y).left ∧
        IsProjective ((Over.map B.hom).obj Y).hom ∧
        SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left + k)
          ((Over.map B.hom).obj Y).hom := by
  letI : ModObj (T).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter 1 0).hom.hom V.over
  letI := loopCocharacterAction 1 0 (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul 1 0 (ComplexPoint V.over)
  have hact : IsRankOneTorusAction V := isRankOneTorusAction_loopCocharacter V action 1 0
  obtain ⟨-, pairing, correlator, hinputs⟩ := geometricBorelFundamentalSolutionRealization V hact
  obtain ⟨stage, hstage⟩ :=
    geometricInputs_one_mark_stage V k pairing correlator hinputs
  obtain ⟨v, d, a, Y, eB, eY, coordinates, labels, cover, _hcoords, hchart, hassoc, hint,
    hproj, _hsmooth1, hsmooth2⟩ :=
    geometricStage_associated_variety V k stage hstage
  have hassoc' : IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X)
        (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (T).X) (X := V.over)) a.pair.torsorObject.π Y cover := by
    simpa using hassoc
  refine ⟨a.pair.quotient, a.pair.torsorObject.E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a.pair.torsorObject.act
  · exact a.pair.torsorObject.π
  · exact Y
  · exact cover
  · exact coordinates
  · exact eB
  · exact eY
  · exact hchart
  · exact hassoc'
  · exact a.pair.torsorObject.isTorsor
  · exact ⟨hint, hproj, hsmooth2⟩

end HodgeAtoms
