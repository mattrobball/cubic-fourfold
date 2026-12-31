module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator
public import HodgeAtoms.Nodes.«def».iritani.degeneration_cocharacter_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.Nagata

@[expose] public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "Tℂ" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I


/-- Components used to name fixed loci of a one-parameter subgroup of the master torus.
`whole` is the whole master space, which occurs only for the trivial cocharacter. -/
inductive MasterFixedComponent where
  | X
  | Z
  | Xt
  | whole
  deriving DecidableEq

/-- The maximal fixed component of the master degeneration for the cocharacter `t`, with its
map to the master blowup `W`: the infinity component `X` for `t > 0`, `W` itself for `t = 0`,
and the strict transform `Bl[X,I]` for `t < 0` (Iritani, Section 3, after the section classes). -/
@[blueprint "HodgeAtoms.masterMaximalComponent"]
noncomputable def masterMaximalComponent {S : Scheme} {X : Over S} {I : X.left.IdealSheafData}
    {model : (Σ T : Grp (Over S), ModObj T.X Pline[S])}
    (geometry : degenerationGeometry X I model) (t : ℤ) :
    Σ Y : Over S, Y ⟶ masterBlowup X I :=
  if 0 < t then ⟨X, geometry.infinityComponent⟩
  else if t = 0 then ⟨masterBlowup X I, 𝟙 _⟩
  else ⟨Bl[X,I], geometry.special⟩

/-- The section class in `EquivariantNumericalCurveGroup W` obtained by pushing forward a
point Borel homology class `σ ∈ H_2(E_2 ×_T pt; ℤ)` along a `T`-fixed complex point `p` of `W`. -/
@[no_expose] noncomputable def masterFixedPointSectionClass (W : Over Sℂ)
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (p : ComplexPoint W) (hp : ∀ u : ℂˣ, u • p = p)
    (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)) :
    EquivariantNumericalCurveGroup W := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let secMap : borelApproximation PUnit.{1} 2 ⟶ borelApproximation (ComplexPoint W) 2 :=
    borelApproximationMap (ContinuousMap.const PUnit.{1} p) (fun u _ => (hp u).symm) 2
  let β := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map secMap).hom σ
  have hβ : β ∈ borelGeneratedCurveSubgroup W := by
    apply AddSubgroup.subset_closure
    right
    exact ⟨p, hp, σ, rfl⟩
  exact QuotientAddGroup.mk ⟨β, hβ⟩

/-- Geometric section classes in `EquivariantNumericalCurveGroup W[X,I]`, their images under
`masterCurveCoordinates`, the geometric maximal component `masterMaximalComponent g t`, and
its auxiliary component label. -/
structure MasterGeometricSectionData
    (X : Over Sℂ) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (t : ℤ) where
  sigmaXGroup :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    EquivariantNumericalCurveGroup W[X,I]
  sigmaZGroup :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    EquivariantNumericalCurveGroup W[X,I]
  sigmaXtGroup :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    EquivariantNumericalCurveGroup W[X,I]
  maximalComponent : Σ Y : Over Sℂ, Y ⟶ W[X,I]
  maximalLabel : MasterFixedComponent
  sigmaMaxGroup :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    EquivariantNumericalCurveGroup W[X,I]
  sigmaXGroup_is_pushforward :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∃ x : ComplexPoint X, ∃ hp : ∀ u : ℂˣ,
      u • Point.map g.infinityComponent x = Point.map g.infinityComponent x,
      sigmaXGroup = masterFixedPointSectionClass W[X,I]
        (Point.map g.infinityComponent x) hp (t • Classical.choose borel_point_cocharacter_generator)
  sigmaZGroup_is_pushforward :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∃ z : ComplexPoint Z[X,I], ∃ hp : ∀ u : ℂˣ,
      u • Point.map g.centerComponent z = Point.map g.centerComponent z,
      sigmaZGroup = masterFixedPointSectionClass W[X,I]
        (Point.map g.centerComponent z) hp (t • Classical.choose borel_point_cocharacter_generator)
  sigmaXtGroup_is_pushforward :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∃ xt : ComplexPoint (Bl[X,I]), ∃ hp : ∀ u : ℂˣ,
      u • Point.map g.special xt = Point.map g.special xt,
      sigmaXtGroup = masterFixedPointSectionClass W[X,I]
        (Point.map g.special xt) hp (t • Classical.choose borel_point_cocharacter_generator)
  sigmaX : MasterCurveCoordinate (oneCycleGroup X.left ⧸
    (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
  sigmaZ : MasterCurveCoordinate (oneCycleGroup X.left ⧸
    (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
  sigmaXt : MasterCurveCoordinate (oneCycleGroup X.left ⧸
    (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
  sigmaMax : MasterCurveCoordinate (oneCycleGroup X.left ⧸
    (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker))
  maximalComponent_eq : maximalComponent = masterMaximalComponent g t
  maximalLabel_eq : maximalLabel =
    (if 0 < t then .X else if t = 0 then .whole else .Xt)
  sigmaMaxGroup_eq : sigmaMaxGroup =
    (if 0 < t then sigmaXGroup else if t = 0 then 0 else sigmaXtGroup)
  sigmaX_eq : sigmaX = masterCurveCoordinates X I r hr hcodim g sigmaXGroup
  sigmaZ_eq : sigmaZ = masterCurveCoordinates X I r hr hcodim g sigmaZGroup
  sigmaXt_eq : sigmaXt = masterCurveCoordinates X I r hr hcodim g sigmaXtGroup
  sigmaMax_eq : sigmaMax = masterCurveCoordinates X I r hr hcodim g sigmaMaxGroup

/-- A positive coheight gap between a nonempty closed center and its ambient scheme
rules out the center immersion being an isomorphism. -/
theorem masterCenter_notIso {Y : Scheme} (I : Y.IdealSheafData) [Nonempty I.subscheme]
    {r : ℕ} (hr : 0 < r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ¬ IsIso I.subschemeι := by
  intro hiso
  obtain ⟨z⟩ := (inferInstance : Nonempty I.subscheme)
  obtain ⟨m, hm1, hm2⟩ := hcodim z
  have hco : Order.coheight (I.subschemeι z) = Order.coheight z := by
    let eTop : I.subscheme ≃ₜ Y :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso I.subschemeι))
    let eOrd : I.subscheme ≃o Y :=
      { toEquiv := eTop.toEquiv
        map_rel_iff' := by
          intro a b
          exact eTop.isInducing.specializes_iff }
    apply le_antisymm
    · rw [Order.coheight_le_iff]
      intro q hq
      let p := q.map eOrd.symm eOrd.symm.strictMono
      have hp : z ≤ p.head := (eOrd.le_symm_apply).mpr hq
      exact (Order.coheight_eq z).symm ▸ le_iSup₂_of_le p hp le_rfl
    · rw [Order.coheight_le_iff]
      intro p hp
      let q := p.map eOrd eOrd.strictMono
      have hq : I.subschemeι z ≤ q.head := eOrd.monotone hp
      exact (Order.coheight_eq (I.subschemeι z)).symm ▸ le_iSup₂_of_le q hq le_rfl
  rw [hco, ← hm1] at hm2
  have : m + r = m := by exact_mod_cast hm2
  omega

/-- Section classes of the three `T`-fixed components `X`, `Z`, `X̃` in the equivariant
numerical curve group `N_1^T(W)`, their coordinates under `masterCurveCoordinates`, the
geometric maximal component `masterMaximalComponent g t`, and its maximal section class. -/
@[blueprint "master_section_and_maximal_component", no_expose]
noncomputable def masterSectionAndMaximalComponent
    (X : Over Sℂ) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (t : ℤ) :
    MasterGeometricSectionData X I r hr hcodim g t := by
  letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have hXne : Nonempty (ComplexPoint X) := inferInstance
  have hZLft : LocallyOfFiniteType (Z[X,I]).hom := by
    change LocallyOfFiniteType (I.subschemeι ≫ X.hom)
    infer_instance
  have hZne : Nonempty (ComplexPoint Z[X,I]) :=
    @AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Z[X,I]
      (by change AlgebraicGeometry.IsIntegral I.subscheme; infer_instance) hZLft
  have hBlInt : AlgebraicGeometry.IsIntegral (Bl[X,I]).left := by
    have hproper := masterCenter_notIso I (by omega : 0 < r) hcodim
    have hconn : ConnectedSpace X.left := inferInstance
    have hsep : IsSeparated X.hom := inferInstance
    have hlft : LocallyOfFiniteType X.hom := inferInstance
    have hqc : QuasiCompact X.hom := inferInstance
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
      X.left X.hom I hproper
  have hBlLft : LocallyOfFiniteType (Bl[X,I]).hom := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hXtne : Nonempty (ComplexPoint Bl[X,I]) :=
    @AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint Bl[X,I] hBlInt hBlLft
  let x₀ : ComplexPoint X := Classical.choice hXne
  let z₀ : ComplexPoint Z[X,I] := Classical.choice hZne
  let xt₀ : ComplexPoint Bl[X,I] := Classical.choice hXtne
  let pX : ComplexPoint W[X,I] := Point.map g.infinityComponent x₀
  let pZ : ComplexPoint W[X,I] := Point.map g.centerComponent z₀
  let pXt : ComplexPoint W[X,I] := Point.map g.special xt₀
  have hMonoFixed : Mono (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent) := by
    have : IsClosedImmersion
        (coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent).left :=
      g.fixed_closed
    constructor
    intro Q f₁ f₂ hf
    apply Over.OverMorphism.ext
    exact (cancel_mono _).mp (congrArg CommaMorphism.left hf)
  have hFixedOfLift : ∀ (p : ComplexPoint W[X,I])
      (h : 𝟙_ (Over Sℂ) ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I]),
      h ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent = p →
      ∀ u : ℂˣ, u • p = p := by
    intro p h hh u
    have hmem : p ∈ (fixedPointFunctor (Grp.X Tℂ) W[X,I]).obj (Opposite.op (𝟙_ (Over Sℂ))) := by
      rw [g.fixed_universal (𝟙_ (Over Sℂ)) p]
      exact ⟨h, hh, fun h' hh' => (cancel_mono _).mp (hh'.trans hh.symm)⟩
    change MonoidalCategory.whiskerLeft (Grp.X Tℂ) p ≫ g.action.smul =
      snd (Grp.X Tℂ) (𝟙_ (Over Sℂ)) ≫ p at hmem
    let gu : 𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ := ClosedPointAction.pointsEquiv.symm u
    change lift gu p ≫ g.action.smul = p
    calc
      lift gu p ≫ g.action.smul
          = (lift gu (𝟙 (𝟙_ (Over Sℂ))) ≫ MonoidalCategory.whiskerLeft (Grp.X Tℂ) p) ≫
              g.action.smul := by
            congr 1
            rw [lift_whiskerLeft, Category.id_comp]
      _ = lift gu (𝟙 (𝟙_ (Over Sℂ))) ≫ (snd (Grp.X Tℂ) (𝟙_ (Over Sℂ)) ≫ p) := by
            rw [Category.assoc, hmem]
      _ = p := by
            rw [← Category.assoc, lift_snd, Category.id_comp]
  have hpX : ∀ u : ℂˣ, u • pX = pX :=
    hFixedOfLift pX (x₀ ≫ coprod.inl ≫ coprod.inl) (by simp [pX, Point.map])
  have hpZ : ∀ u : ℂˣ, u • pZ = pZ :=
    hFixedOfLift pZ (z₀ ≫ coprod.inr) (by simp [pZ, Point.map])
  have hpXt : ∀ u : ℂˣ, u • pXt = pXt :=
    hFixedOfLift pXt (xt₀ ≫ coprod.inr ≫ coprod.inl) (by simp [pXt, Point.map])
  let σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2) :=
    Classical.choose borel_point_cocharacter_generator
  let σt : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2) := t • σ₁
  let sX : EquivariantNumericalCurveGroup W[X,I] :=
    masterFixedPointSectionClass W[X,I] pX hpX σt
  let sZ : EquivariantNumericalCurveGroup W[X,I] :=
    masterFixedPointSectionClass W[X,I] pZ hpZ σt
  let sXt : EquivariantNumericalCurveGroup W[X,I] :=
    masterFixedPointSectionClass W[X,I] pXt hpXt σt
  let sMax : EquivariantNumericalCurveGroup W[X,I] :=
    if 0 < t then sX else if t = 0 then 0 else sXt
  let e := masterCurveCoordinates X I r hr hcodim g
  exact
    { sigmaXGroup := sX
      sigmaZGroup := sZ
      sigmaXtGroup := sXt
      maximalComponent := masterMaximalComponent g t
      maximalLabel := if 0 < t then .X else if t = 0 then .whole else .Xt
      sigmaMaxGroup := sMax
      sigmaXGroup_is_pushforward := ⟨x₀, hpX, rfl⟩
      sigmaZGroup_is_pushforward := ⟨z₀, hpZ, rfl⟩
      sigmaXtGroup_is_pushforward := ⟨xt₀, hpXt, rfl⟩
      sigmaX := e sX
      sigmaZ := e sZ
      sigmaXt := e sXt
      sigmaMax := e sMax
      maximalComponent_eq := rfl
      maximalLabel_eq := rfl
      sigmaMaxGroup_eq := rfl
      sigmaX_eq := rfl
      sigmaZ_eq := rfl
      sigmaXt_eq := rfl
      sigmaMax_eq := rfl }






end HodgeAtoms
