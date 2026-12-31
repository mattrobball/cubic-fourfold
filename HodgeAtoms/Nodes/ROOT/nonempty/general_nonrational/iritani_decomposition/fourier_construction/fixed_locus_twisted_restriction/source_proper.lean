module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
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
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
/-- The source of a split over a marked component is proper over the ground field. -/
theorem DegreeFrame.sourceProper
    {Y : SmoothProjectiveComplexVariety} [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {hT : IsSplitTorusOver T'} [IsFiltered (TorusReparametrizations T')]
    {F₀ : SmoothProjectiveComplexVariety} {i₀ : F₀.over ⟶ Y.over}
    {m₀ : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s₀ : ℕ} {e₀ : effectiveNumericalCurveClasses F₀.over.hom} {σ₀ : Fin m₀ → Fin s₀}
    {d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom}
    {B : Type} {useC : B → Prop} {valC : B → Laur}
    (fr : DegreeFrame Y hT F₀ i₀ m₀ β e₀ σ₀ d₁ B useC valC)
    {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ)
    (hm : fr.IsMarked basis z idx₀ k₀) {r : Request} (t : Tower r)
    (a : B) (g : _) {π : StackOver.Hom (OnBase t.X) fr.R.stackOver}
    {p : Part t (fr.f a g) π} (b : Split p) :
    dmFiniteTypeProperStacks.IsProperStack (p.D.toStackOver (OnBase t.X)) := by
  have data := (fr.isMarked_iff basis z idx₀ k₀).mp hm
  refine data.2.2.elim fun actS d => ?_
  refine d.elim fun hs d => ?_
  refine d.elim fun m d => ?_
  refine d.elim fun E d => ?_
  refine d.elim fun r₁ d => ?_
  refine d.elim fun r₀ d => ?_
  refine d.2.2.2.elim fun x ex => ?_
  refine ex.elim fun hx ex => ?_
  refine ex.elim fun summand ex => ?_
  have ev := ex.2
  refine (ev a).elim fun proper _ => ?_
  have hp : dmFiniteTypeProperStacks.IsProperStack (fr.f a g).Z := by
    rw [(fr.inc a g).1]
    exact proper
  have hS := baseStackL_dm ℂ
  have pc := dmStackProperComposition p.hB (fr.f a g).hZ hS b.q
    (toBaseHomL (fr.f a g).Z) b.proper (properDMStack_hom_isProper _ _ hp _)
  refine isProperStack_of_isProperMorphismDMStacks_toBase p.hB hS pc ?_
  rw [Over.comp_left, toBaseHomL_left]
  exact Over.w b.q

end HodgeAtoms.BigJAssembly
