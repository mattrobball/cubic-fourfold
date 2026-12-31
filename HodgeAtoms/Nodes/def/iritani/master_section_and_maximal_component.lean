module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData
import HodgeAtoms.Nodes.«def».iritani.master_maximal_component.api

public section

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
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- On complex points, a nonzero cocharacter fixes exactly the torus-fixed points, while
the zero cocharacter fixes all points of the master blowup. -/
theorem masterCocharacterFixedPoints {X : Over Sℂ} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (t : ℤ) :
    letI : ModObj (Grp.X Tℂ) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Sℂ) ⟶ Grp.X Tℂ) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Sℂ))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    {p : ComplexPoint W[X,I] | ∀ u : ℂˣ, u ^ t • p = p} =
      if t = 0 then Set.univ else MulAction.fixedPoints ℂˣ (ComplexPoint W[X,I]) := by
  by_cases ht : t = 0
  · subst t
    simp
  · let : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj ℂˣ ℕ fun {n} hn u => by
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Nat.pos_of_ne_zero hn)
      have hv₀ : v ≠ 0 := fun hz => u.ne_zero (by simpa [hz, hn] using hv.symm)
      exact ⟨Units.mk0 v hv₀, Units.ext hv⟩
    let : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
    have hpow := RootableBy.surjective_pow ℂˣ ℤ ht
    rw [ite_eq_right ht]
    ext p
    exact ⟨fun hp u => by
      obtain ⟨v, rfl⟩ := hpow u
      exact hp v, fun hp u => hp (u ^ t)⟩



/-- The maximal component has the sign-dependent values stated by Iritani, up to isomorphism over
the master blowup: `X` when `t > 0`, the whole master blowup `W` when `t = 0`, and the strict
transform `Bl[X,I]` when `t < 0`. -/
theorem masterMaximalComponent_identification {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    {model : (Σ T : Grp (Over S), ModObj T.X Pline[S])}
    (geometry : degenerationGeometry X I model) (t : ℤ) :
    let mc := masterMaximalComponent geometry t
    if 0 < t then
      ∃ e : mc.1 ≅ X, e.hom ≫ geometry.infinityComponent = mc.2
    else if t = 0 then
      ∃ e : mc.1 ≅ masterBlowup X I, e.hom = mc.2
    else
      ∃ e : mc.1 ≅ Bl[X,I], e.hom ≫ geometry.special = mc.2 := by
  dsimp only
  split_ifs with hpos hzero
  · rw [masterMaximalComponent_of_pos geometry hpos]
    exact ⟨Iso.refl _, Category.id_comp _⟩
  · subst hzero
    rw [masterMaximalComponent_zero]
    exact ⟨Iso.refl _, rfl⟩
  · rw [masterMaximalComponent_of_neg geometry (lt_of_le_of_ne (not_lt.mp hpos) hzero)]
    exact ⟨Iso.refl _, Category.id_comp _⟩

/-- Totalized coordinate assignment for section classes in master curve coordinates.
For the three `T`-fixed components this is Iritani's `σ_F(t)`. For `whole`, the value is
`0`: it is the section class at the trivial cocharacter `t = 0`, and is only a totalizing
value when `t ≠ 0`, where `whole` is not a fixed component. -/
def masterSectionClass {N1 : Type u} [Zero N1] (F : MasterFixedComponent) (t : ℤ) :
    MasterCurveCoordinate N1 :=
  match F with
  | .X => MasterCurveCoordinate.mk 0 (-t) 0 t
  | .Z => MasterCurveCoordinate.mk 0 0 (-t) t
  | .Xt => MasterCurveCoordinate.mk 0 0 0 t
  | .whole => MasterCurveCoordinate.mk 0 0 0 0

/-- Section classes of the three `T`-fixed components, the maximal component of `t(ℂˣ)`,
and its section class `σ_max(t)`. -/
structure MasterSectionData (N1 : Type u) where
  sigmaX : MasterCurveCoordinate N1
  sigmaZ : MasterCurveCoordinate N1
  sigmaXt : MasterCurveCoordinate N1
  maximal : MasterFixedComponent
  sigmaMax : MasterCurveCoordinate N1





/-- Under the master section hypotheses, the recorded maximal component is the infinity
component for positive cocharacters, the entire blowup for zero, and the strict transform
for negative cocharacters, up to isomorphism over the master blowup. -/
theorem masterSectionAndMaximalComponent_identification
    (X : Over Sℂ) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Tℂ, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (t : ℤ) :
    let mc := (masterSectionAndMaximalComponent X I r hr hcodim g t).maximalComponent
    if 0 < t then
      ∃ e : mc.1 ≅ X, e.hom ≫ g.infinityComponent = mc.2
    else if t = 0 then
      ∃ e : mc.1 ≅ W[X,I], e.hom = mc.2
    else
      ∃ e : mc.1 ≅ Bl[X,I], e.hom ≫ g.special = mc.2 := by
  dsimp only
  rw [MasterGeometricSectionData.maximalComponent_eq]
  exact masterMaximalComponent_identification g t


theorem masterSectionClass_cocharacter {N1 : Type u} [Zero N1]
    (F : MasterFixedComponent) (t : ℤ) (hF : F ≠ MasterFixedComponent.whole) :
    masterCocharacter (masterSectionClass (N1 := N1) F t) = t := by
  cases F with
  | X => rfl
  | Z => rfl
  | Xt => rfl
  | whole => exact (hF rfl).elim

theorem masterMaximalComponent_eq_whole {t : ℤ} :
    (if 0 < t then MasterFixedComponent.X else
      if t = 0 then MasterFixedComponent.whole else MasterFixedComponent.Xt) = .whole ↔ t = 0 := by
  by_cases hpos : 0 < t
  · have hnz : t ≠ 0 := by omega
    simp [hpos, hnz]
  · by_cases hz : t = 0
    · simp [hz]
    · simp [hpos, hz]

theorem masterMaximalSection_eq {N1 : Type u} [Zero N1] (t : ℤ) :
    masterSectionClass (N1 := N1)
      (if 0 < t then .X else if t = 0 then .whole else .Xt) t = MasterCurveCoordinate.mk 0 (min (-t) 0) 0 t := by
  by_cases hpos : 0 < t
  · have hmin : min (-t) 0 = -t := by omega
    simp [hpos, hmin, masterSectionClass]
  · by_cases hzero : t = 0
    · subst hzero
      simp [masterSectionClass]
    · have hmin : min (-t) 0 = 0 := by omega
      simp [hpos, hzero, hmin, masterSectionClass]

end HodgeAtoms
