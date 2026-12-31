module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
public import HodgeAtoms.Nodes.Concepts.absolute_fixed_component_contribution
public import HodgeAtoms.Nodes.change.localized_virtual_borel_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
set_option quotPrecheck false in
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
variable {A : Type} [CommRing A] [Algebra ℚ A]

local notation "LocH(" X ")" => A ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

attribute [local instance] smallEtaleHasDerivedCategory

variable (r : ℕ) {G : FppfSliceStack S} (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M F : AS} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A)
variable (b n : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
variable (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
variable (ev : M ⟶ F)

variable {X : StackOver S} (i : StackOver.Hom (Base(G)) X)
variable (hX : IsDeligneMumford X.X) (hS : IsAlgebraicStack (schemeStack S))
variable (act : DmStackGroupAction (G := (GTor(r)).X) X.X X.toBase)
variable (hTX : IsDeligneMumford (groupSchemeActionProduct (GTor(r)).X X).X)
variable (P : RelativeDmCotangentPresentation X.toBase)
variable {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ P.cotangentObject hX hS)
variable (term : Σ δ, {x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG r) //
  AbsoluteFixedComponentContribution (k := ℂ) r G hG (M := X) i hX hS act hTX P
    (K := K) φ δ (trivialEquivariantDMStack G hG r) x})

/-- One compact fixed-component term. The Künneth presentation for the trivial
action puts the character and descendant parameters in the scalar factor.
Multiply the pulled-back marked insertions by the pullback of the target normal
Euler class and the inverse descendant factor. Cap with the rational Betti class
of the Euler-corrected virtual cycle, then push along the distinguished evaluation
and take Poincaré duality. -/
@[blueprint "fixed_component_borel_descendant_pushforward"]
def fixedComponentBorelDescendantPushforward
    (pulledInsertions : Fin n → LocH(M))
    (normalEuler : LocH(F)) (ψ : LocH(M)) (zParam : A) (atInfinity : Bool) :
    let pole := (if atInfinity then -zParam else zParam) ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing (An(M)) ℚ) - ψ
    IsUnit pole → A ⊗[ℚ] DirectSum ℕ (fun j => (Cohomology ℚ (An(F)) j : Type)) := by
  classical
  intro pole hPole
  let pullback {V : AS} (f : M ⟶ V) : LocH(V) →ₗ[A] LocH(M) :=
    (ordinaryCohomologyPullback ℚ (complexAlgebraicSpaceRealization.map f).hom).toLinearMap.baseChange A
  let insertions := (List.ofFn pulledInsertions).prod
  let capClass := insertions * pullback ev normalEuler * ↑(hPole.unit⁻¹)
  let betti := localizedTrivialActionBettiCycleClass r G hG hproper π hcoarse coefficients term.2.val
  exact ∑ v ∈ betti.support,
    localizedVirtualBorelPushforward b v o (complexAlgebraicSpaceRealization.map ev) A (betti v) capClass

end HodgeAtoms
