module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive_witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero_witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_moving_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_from_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
open IsLocalRing

open HodgeAtoms.BigJAssembly
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- The class comparison for every positive number of moving branches, together with the two
cap comparisons for every stage construction, gives the stable shape formula. -/
theorem bigJFixed_shapeStable_of_matching
    (positive_class : ∀ q, PositiveWitness q (@Split.ClassInput))
    (cap_geometry : StageConstruction →
      (∀ q, PositiveWitness q (@Split.CapData)) ∧ ZeroWitness (@Split.CapData)) :
    bigJFixed_shapeStable := by
  refine bigJFixed_stable_from_components ?_
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun F i _ hfix {Wt} hw V hv {ν} _ _ φ deg hdeg => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom

  intro b δ bd hb hbd Γ D hinv E emb j res p hp c hcp m₀ d₀ hstable Centre coord
    s e σ d w k I C fin selected fixed hC good hd n u free last hl slots ord stable
  have caps := cap_geometry movingStages
  have casesDone : ∀ q, MatchCases q := by
    intro q
    cases q with
    | zero => exact matchZero zeroClass caps.2
    | succ q => exact matchPositive q (positive_class q) (caps.1 q)
  have inputs := (casesDone n).out Y F i hfix hw V hv φ deg hdeg heq b δ bd hb hbd
    D hinv j p hp c hcp m₀ d₀ hstable s e σ d w k C selected fixed hC hd u free last hl stable
  intro Param pack m₁ J hT
  -- Keep the same local definitions on both sides of the matching comparison.
  -- Expanding the marked evaluation inside the tuple index repeats a large conversion.
  extract_lets -descend at inputs
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K good ft inc nil H' goodInv X f hit num U idx Y₁ map endpt proper fac src dual leg P inv Tuple ev count
  let g₀ := fun z : ↥(representedStableMapNumericalFiber F e) =>
    show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) z.val.2
  have fixed₀ : i ∈ (fixedPointFunctor (T').X Y.over).obj (op F.over) := by
    have equiv := ((isTorusFixedComponent_iff Y F i).mp hfix).2.1
    have hi₀ : i ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over) := equiv.smul_hom.symm
    change i ∈ (@fixedPointFunctor _ (T').X _ Y.over (liftedTorusModObj Y.over)).obj _
    rw [liftedTorusModObj_def]
    exact bigJFixed_fixed_restrict _ i hi₀
  have choices := fun a : I => frameOfShape Y F i hfix b (∑ l, c l • b l) m₀ a.val.2
    e σ d w (Fin.snoc (α := fun _ => ℕ) k j) (C a) (selected a) (fixed a) (hC a)
  let refineBy := fun a => (choices a).choose
  let frames := fun a => (choices a).choose_spec.choose
  with_reducible_and_instances
    specialize inputs ρ
    extract_lets -descend at inputs
    specialize inputs R
    extract_lets -descend at inputs
    specialize inputs ft inc nil H' goodInv
    extract_lets -descend at inputs
    specialize inputs endpt proper fac
    extract_lets -descend at inputs
    have endData := inputs refineBy frames (fun a => (choices a).choose_spec.choose_spec.1)
      (fun a => (choices a).choose_spec.choose_spec.2)
    refine @fromPieces
      Y F m₀ s n e d₀ σ d u free stable U (fun l => inferInstanceAs (Fintype (U l))) g₀
      (fun _ x => x.1.val.2) C fin selected fixed
      (fun i => ∑ a ∈ slots i, k a) j (Finset.univ.map u)ᶜ ev
      ?_
    have invMotion := bigJFixed_inverse_motion Y F i b
    extract_lets -descend at invMotion
    specialize invMotion ρ
    extract_lets -descend at invMotion
    specialize invMotion R
    extract_lets -descend at invMotion
    have mov := invMotion ft inc nil H' goodInv
    extract_lets -descend at mov
    have finish := compareConstruction Y F i hfix fixed₀
    extract_lets -descend at finish
    specialize finish ρ
    extract_lets -descend at finish
    specialize finish R ft inc nil
    extract_lets -descend at finish
    specialize finish mov.1 mov.2.1 mov.2.2 endpt fac u σ e d free stable
    extract_lets -descend at finish
    exact finish d₀ C selected fixed (fun i => ∑ a ∈ slots i, k a) j ev refineBy frames endData

end HodgeAtoms
