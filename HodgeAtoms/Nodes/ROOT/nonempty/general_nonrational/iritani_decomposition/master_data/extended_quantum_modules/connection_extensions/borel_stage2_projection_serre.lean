module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Algebra.Group.Units
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_trivialization
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open Set Topology

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Evec" => (Units.nonZeroSubMul ℂ (Fin 3 → ℂ) : Type)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

omit [TopologicalSpace Y] [ContinuousSMul ℂˣ Y] in
/-- Fibre coordinate after applying the inverse gauge. -/
private theorem fib_mk {U : Set Evec} (τ : Evec → ℂˣ)
    (hτs : ∀ g : ℂˣ, ∀ e ∈ U, τ (g • e) = g * τ e) {e : Evec} (he : e ∈ U) (y : Y) :
    (τ (TauCeti.BalancedProduct.mk ℂˣ e y).out.1)⁻¹ •
      (TauCeti.BalancedProduct.mk ℂˣ e y).out.2 = (τ e)⁻¹ • y := by
  obtain ⟨g, hg⟩ := balancedProduct_out_rep (G := ℂˣ) (A := Y) e y
  have h1 : (TauCeti.BalancedProduct.mk ℂˣ e y).out.1 = g • e := congrArg Prod.fst hg
  have h2 : (TauCeti.BalancedProduct.mk ℂˣ e y).out.2 = g • y := congrArg Prod.snd hg
  calc
    (τ (TauCeti.BalancedProduct.mk ℂˣ e y).out.1)⁻¹ •
        (TauCeti.BalancedProduct.mk ℂˣ e y).out.2
      = (τ (g • e))⁻¹ • (g • y) := by rw [h1, h2]
    _ = (g * τ e)⁻¹ • (g • y) := by rw [hτs g e he]
    _ = (τ e)⁻¹ • g⁻¹ • g • y := by rw [mul_inv_rev, mul_smul]
    _ = (τ e)⁻¹ • y := by rw [inv_smul_smul]

omit [TopologicalSpace Y] [ContinuousSMul ℂˣ Y] in
/-- Reassembling a class from a base representative and a fibre after applying the gauge. -/
private theorem inv_mk {U : Set Evec} (τ : Evec → ℂˣ)
    (hτs : ∀ g : ℂˣ, ∀ e ∈ U, τ (g • e) = g * τ e) {e : Evec} (he : e ∈ U) (y : Y) :
    TauCeti.BalancedProduct.mk ℂˣ (TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1})).out.1
      (τ (TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1})).out.1 • y) =
      TauCeti.BalancedProduct.mk ℂˣ e (τ e • y) := by
  obtain ⟨g, hg⟩ := balancedProduct_out_rep (G := ℂˣ) (A := PUnit.{1}) e (PUnit.unit : PUnit.{1})
  have h1 : (TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1})).out.1 = g • e :=
    congrArg Prod.fst hg
  calc
    TauCeti.BalancedProduct.mk ℂˣ
        (TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1})).out.1
        (τ (TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1})).out.1 • y)
      = TauCeti.BalancedProduct.mk ℂˣ (g • e) (τ (g • e) • y) := by rw [h1]
    _ = TauCeti.BalancedProduct.mk ℂˣ (g • e) ((g * τ e) • y) := by rw [hτs g e he]
    _ = TauCeti.BalancedProduct.mk ℂˣ (g • e) (g • (τ e • y)) := by rw [mul_smul]
    _ = TauCeti.BalancedProduct.mk ℂˣ e (τ e • y) :=
      TauCeti.BalancedProduct.mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩

private theorem isOpen_base {A : Type} [MulAction ℂˣ A] [TopologicalSpace A]
    {U : Set Evec} (hU : IsOpen U) (hUs : ∀ (g : ℂˣ) e, e ∈ U → g • e ∈ U) :
    IsOpen {b : TauCeti.BalancedProduct ℂˣ Evec A | b.out.1 ∈ U} := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have : (Quotient.mk (MulAction.orbitRel ℂˣ (Evec × A))) ⁻¹'
      {b | b.out.1 ∈ U} = U ×ˢ univ := by
    ext ⟨e, a⟩
    exact (balancedProduct_mem_out_iff hUs e a).trans ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  change IsOpen (Quotient.mk (MulAction.orbitRel ℂˣ (Evec × A)) ⁻¹' {b | b.out.1 ∈ U})
  rw [this]
  exact hU.prod isOpen_univ

omit [TopologicalSpace Y] [ContinuousSMul ℂˣ Y] in
private theorem hfPUnit : ∀ (t : ℂˣ) (y : Y),
    (fun _ : Y => (PUnit.unit : PUnit.{1})) (t • y) =
      t • (fun _ : Y => (PUnit.unit : PUnit.{1})) y := fun _ _ => Subsingleton.elim _ _

private noncomputable abbrev pConst :
    TauCeti.BalancedProduct ℂˣ Evec Y → TauCeti.BalancedProduct ℂˣ Evec PUnit.{1} :=
  TauCeti.BalancedProduct.mapRight (G := ℂˣ) (E := Evec)
    (fun _ : Y => (PUnit.unit : PUnit.{1})) hfPUnit

omit [ContinuousSMul ℂˣ Y] in
private theorem continuous_pConst : Continuous (pConst (Y := Y)) :=
  TauCeti.BalancedProduct.continuous_mapRight _ hfPUnit continuous_const

omit [TopologicalSpace Y] [ContinuousSMul ℂˣ Y] in
private theorem pConst_mk (e : Evec) (y : Y) :
    pConst (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ e (PUnit.unit : PUnit.{1}) :=
  TauCeti.BalancedProduct.mapRight_mk _ hfPUnit e y

/-- Local trivialization of the constant-map projection over a saturated open with gauge. -/
private noncomputable def gaugeTriv (U : Set Evec) (hU : IsOpen U)
    (hUs : ∀ (g : ℂˣ) e, e ∈ U → g • e ∈ U) (τ : Evec → ℂˣ) (hτ : ContinuousOn τ U)
    (hτs : ∀ g : ℂˣ, ∀ e ∈ U, τ (g • e) = g * τ e) :
    Bundle.Trivialization Y (pConst (Y := Y)) where
  toFun z := (pConst z, (τ z.out.1)⁻¹ • z.out.2)
  invFun q := TauCeti.BalancedProduct.mk ℂˣ q.1.out.1 (τ q.1.out.1 • q.2)
  source := pConst ⁻¹' {b | b.out.1 ∈ U}
  target := {b : TauCeti.BalancedProduct ℂˣ Evec PUnit.{1} | b.out.1 ∈ U} ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' q hq := by
    change (pConst (TauCeti.BalancedProduct.mk ℂˣ q.1.out.1 (τ q.1.out.1 • q.2))).out.1 ∈ U
    rw [pConst_mk]
    have : TauCeti.BalancedProduct.mk ℂˣ q.1.out.1 (PUnit.unit : PUnit.{1}) = q.1 := by
      rw [Subsingleton.elim (PUnit.unit : PUnit.{1}) q.1.out.2]
      exact Quotient.out_eq q.1
    rw [this]
    exact hq.1
  left_inv' z hz := by
    induction z using TauCeti.BalancedProduct.ind with
    | h e y =>
      change (pConst (TauCeti.BalancedProduct.mk ℂˣ e y)).out.1 ∈ U at hz
      rw [pConst_mk, balancedProduct_mem_out_iff hUs] at hz
      change TauCeti.BalancedProduct.mk ℂˣ (pConst (TauCeti.BalancedProduct.mk ℂˣ e y)).out.1
        (τ (pConst (TauCeti.BalancedProduct.mk ℂˣ e y)).out.1 •
          (τ (TauCeti.BalancedProduct.mk ℂˣ e y).out.1)⁻¹ •
            (TauCeti.BalancedProduct.mk ℂˣ e y).out.2) = _
      rw [fib_mk τ hτs hz, pConst_mk, inv_mk τ hτs hz, smul_inv_smul]
  right_inv' q hq := by
    obtain ⟨b, y⟩ := q
    have hb : b.out.1 ∈ U := hq.1
    change (pConst (TauCeti.BalancedProduct.mk ℂˣ b.out.1 (τ b.out.1 • y)),
      (τ (TauCeti.BalancedProduct.mk ℂˣ b.out.1 (τ b.out.1 • y)).out.1)⁻¹ •
        (TauCeti.BalancedProduct.mk ℂˣ b.out.1 (τ b.out.1 • y)).out.2) = (b, y)
    rw [fib_mk τ hτs hb, pConst_mk, inv_smul_smul]
    refine Prod.ext ?_ rfl
    have : TauCeti.BalancedProduct.mk ℂˣ b.out.1 (PUnit.unit : PUnit.{1}) = b := by
      rw [Subsingleton.elim (PUnit.unit : PUnit.{1}) b.out.2]
      exact Quotient.out_eq b
    exact this
  open_source := (isOpen_base (A := PUnit.{1}) hU hUs).preimage continuous_pConst
  open_target := (isOpen_base (A := PUnit.{1}) hU hUs).prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_pConst.continuousOn.prodMk ?_
    rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
      ((isOpen_base (A := PUnit.{1}) hU hUs).preimage continuous_pConst)]
    have hmaps : MapsTo (fun r : Evec × Y => r.1)
        ((Quotient.mk (MulAction.orbitRel ℂˣ (Evec × Y))) ⁻¹'
          (pConst ⁻¹' {b | b.out.1 ∈ U})) U := by
      rintro ⟨e, y⟩ hr
      change (pConst (TauCeti.BalancedProduct.mk ℂˣ e y)).out.1 ∈ U at hr
      rwa [pConst_mk, balancedProduct_mem_out_iff hUs] at hr
    refine (((hτ.comp continuous_fst.continuousOn hmaps).inv).smul
      continuous_snd.continuousOn).congr fun r hr => ?_
    obtain ⟨e, y⟩ := r
    exact fib_mk τ hτs (hmaps hr) y
  continuousOn_invFun := by
    have hq := (IsOpenQuotientMap.prodMap
      (MulAction.isOpenQuotientMap_quotientMk (Γ := ℂˣ) (T := Evec × PUnit.{1}))
      (IsOpenQuotientMap.id (X := Y))).isQuotientMap
    rw [hq.continuousOn_isOpen_iff ((isOpen_base (A := PUnit.{1}) hU hUs).prod isOpen_univ)]
    have hmaps : MapsTo (fun r : (Evec × PUnit.{1}) × Y => r.1.1)
        (Prod.map (Quotient.mk (MulAction.orbitRel ℂˣ (Evec × PUnit.{1}))) id ⁻¹'
          ({b : TauCeti.BalancedProduct ℂˣ Evec PUnit.{1} | b.out.1 ∈ U} ×ˢ univ)) U := by
      rintro ⟨⟨e, _⟩, y⟩ hr
      exact (balancedProduct_mem_out_iff hUs e (PUnit.unit : PUnit.{1})).1 hr.1
    refine (continuous_quot_mk.comp_continuousOn (continuous_fst.fst.continuousOn.prodMk
      ((hτ.comp continuous_fst.fst.continuousOn hmaps).smul continuous_snd.continuousOn))).congr
      fun r hr => ?_
    obtain ⟨⟨e, _⟩, y⟩ := r
    exact inv_mk τ hτs (hmaps hr) y
  baseSet := {b | b.out.1 ∈ U}
  open_baseSet := isOpen_base (A := PUnit.{1}) hU hUs
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- Coordinate gauge on the open where the `i`-th homogeneous coordinate is nonzero. -/
private noncomputable def gauge (i : Fin 3) (v : Evec) : ℂˣ :=
  borelUnit (v.1 i)

private theorem isOpen_chartOpen (i : Fin 3) :
    IsOpen (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec) :=
  ComplexProjectiveSpace.isOpen_nonzeroVectorChart (n := 2) i

private theorem chartOpen_smul (i : Fin 3) (g : ℂˣ) (v : Evec)
    (hv : v ∈ (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec)) :
    g • v ∈ (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec) := by
  change ((g : ℂ) * v.1 i) ≠ 0
  exact mul_ne_zero g.ne_zero hv

private theorem gauge_val (i : Fin 3) {v : Evec}
    (hv : v ∈ (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec)) :
    (↑(gauge i v) : ℂ) = v.1 i :=
  borelUnit_val hv

private theorem continuousOn_gauge (i : Fin 3) :
    ContinuousOn (gauge i) (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec) :=
  Units.isEmbedding_val₀.continuousOn_iff.2 <|
    ((continuous_apply i).comp continuous_subtypeVal).continuousOn.congr fun v hv =>
      gauge_val i hv

private theorem gauge_smul (i : Fin 3) (g : ℂˣ) (v : Evec)
    (hv : v ∈ (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec)) :
    gauge i (g • v) = g * gauge i v := by
  apply Units.ext
  have hv' : g • v ∈ (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec) :=
    chartOpen_smul i g v hv
  calc
    (↑(gauge i (g • v)) : ℂ) = (g • v).1 i := gauge_val i hv'
    _ = (g : ℂ) * v.1 i := rfl
    _ = (g : ℂ) * ↑(gauge i v) := by rw [gauge_val i hv]
    _ = ↑(g * gauge i v) := by rw [Units.val_mul]

/-- Every point of `E_2 ×_T pt` lies in a local trivialization of the constant-map projection. -/
private theorem exists_trivialization :
    ∀ b : TauCeti.BalancedProduct ℂˣ Evec PUnit.{1},
      ∃ e : Bundle.Trivialization Y (pConst (Y := Y)), b ∈ e.baseSet := by
  intro b
  have hne : ∃ i, b.out.1.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact b.out.1.2 (funext h)
  obtain ⟨i, hi⟩ := hne
  refine ⟨gaugeTriv (ComplexProjectiveSpace.nonzeroVectorChart (n := 2) i : Set Evec)
    (isOpen_chartOpen i) (chartOpen_smul i)
    (gauge i) (continuousOn_gauge i) (gauge_smul i), ?_⟩
  exact hi

/-- The constant-map projection on stage-2 balanced products is a Serre fibration. -/
private theorem mapRight_const_mem_serreFibrations :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom
        { toFun := pConst (Y := Y)
          continuous_toFun := continuous_pConst } :
        TopCat.of (TauCeti.BalancedProduct ℂˣ Evec Y) ⟶
          TopCat.of (TauCeti.BalancedProduct ℂˣ Evec PUnit.{1})) :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (F := Y)
    (exists_trivialization (Y := Y))

set_option linter.style.haveILetI false in
/-- Stage-2 Borel projection step for the standard projective line: the Borel
projection from the second finite Borel model of `Pline(ℂ)` to the second
finite Borel model of a point, induced by the constant map, is a Serre
fibration. -/
@[blueprint "borel_stage2_projection_serre"]
theorem borelStage2ProjectionMemSerreFibrations :
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    TauCeti.TopCat.serreFibrations
      (borelApproximationMap (ContinuousMap.const (ComplexPoint Pline) PUnit.unit)
        (fun _ _ => Subsingleton.elim _ _) 2) := by
  letI : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  haveI : ContinuousSMul ℂˣ (ComplexPoint Pline) := complexPoint_continuousSMul Pline
  rw [borelApproximationMap_eq_ofHom_mapRight]
  exact mapRight_const_mem_serreFibrations (Y := ComplexPoint Pline)

end HodgeAtoms
