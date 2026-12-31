module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.fixed_variety_properties
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.componentValues
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.specialAction
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_divisor
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_outside_special_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_special_fibre_step

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
local notation "z₀" => scalingActionEndpoint (B := S) (0 : Fin 2)

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])

include hr hcodim in
/-- The special component lies over zero, and a vertical section of the
master projection meets it there. -/
theorem seidelSpecial_transverseSection :
    let ψ := masterBlowupBlowdown X I ≫ snd X Pline
    g.special.left ≫ ψ.left = Bl[X,I].hom ≫ (z₀).left ∧
    ∃ (f : Pline ⟶ W[X,I]) (x : 𝟙_ (Over S) ⟶ Bl[X,I]),
      f ≫ ψ = 𝟙 Pline ∧ z₀ ≫ f = x ≫ g.special := by
  intro ψ
  constructor
  · have he : g.special ≫ ψ = toUnit Bl[X,I] ≫ z₀ := by
      dsimp only [ψ]
      rw [← Category.assoc, g.special_over, Category.assoc, lift_snd, ← Category.assoc]
      congr 1
    have ht : (toUnit Bl[X,I]).left = Bl[X,I].hom := by
      simp
    rw [← ht]
    exact congrArg CommaMorphism.left he
  · obtain ⟨x, x', ex, hx⟩ := masterOutsideSpecialPoint X I r hr hcodim
    rw [← ex] at hx
    obtain ⟨f, hf, _, _, _, hz, _⟩ := masterSpecialVerticalFibre X I g x' hx
    refine ⟨f, x', ?_, hz⟩
    dsimp only [ψ]
    rw [← Category.assoc, hf, lift_snd]

/-- The actual section index on the strict transform is one because
its only normal weight is positive one. -/
theorem seidelSpecialIndex :
    letI := g.action
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let properties := seidelFixedVarietyProperties X I r hr hcodim
    letI : AlgebraicGeometry.IsIntegral Bl[X,I].left := properties.2.1
    letI : Smooth Bl[X,I].hom := properties.2.2.1
    letI : IsProjective Bl[X,I].hom := properties.2.2.2
    let normal := seidelMasterFixedNormalData X I r hr hcodim g
    (seidelSectionInverseEuler Bl[X,I] W[X,I] g.special normal.2.2).val.val = 1 := by
  let := g.action
  let properties := seidelFixedVarietyProperties X I r hr hcodim
  let : AlgebraicGeometry.IsIntegral Bl[X,I].left := properties.2.1
  let : Smooth Bl[X,I].hom := properties.2.2.1
  let : IsProjective Bl[X,I].hom := properties.2.2.2
  let normal := seidelMasterFixedNormalData X I r hr hcodim g
  let : ModObj (Grp.X T) Bl[X,I] := ModObj.trivialAction _ _
  let : IsClosedImmersion g.special.left := normal.2.2.choose
  let : IsModHom (Grp.X T) g.special := normal.2.2.choose_spec.1
  obtain ⟨d, _, _, _, _, _, hxt, _, hw, _⟩ := masterBorelSupportCharts X I r hr hcodim g
  have : SmoothOfRelativeDimension (d + r) (g.special.left ≫ W[X,I].hom) := by
    rw [Over.w]
    exact hxt
  have hc := (isSmoothDivisor_ker_of_smoothOfRelativeDimension W[X,I].hom (d + r) g.special.left).2
  obtain ⟨c, f, x, hf, hx⟩ := seidelSpecial_transverseSection X I r hr hcodim g
  let ψ := masterBlowupBlowdown X I ≫ snd X Pline
  obtain ⟨V, he, hz, _⟩ := seidelSectionIndex_pure Bl[X,I] W[X,I] g.special normal.2.2 (-1)
    (by
      intro flat
      exact specialDivisor_inverseConormal g.special hc ψ c f x hf hx (masterProjection_scaling X I g))
  dsimp only
  erw [he]
  exact seidelWeightSplitInverseEulerIndex_val_eq_one_of_isZero
    { scheme := Bl[X,I].left, structureMap := Bl[X,I].hom } V
    (fun α ha => hz α (by
      intro h
      have : α = 1 := by omega
      norm_num [this] at ha)) (hz (-1) (by norm_num))

end HodgeAtoms
