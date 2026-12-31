module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_step
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_power
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms

open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)

/-- A projective generator tested against a pulled back coarse class and a
power of a Chern class pairs on the coarse space after the iterated cap. -/
theorem bigJFixed_coarse_pairing_cap
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 M.left π.left)
    (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (d m : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X (m : ℤ))
    (r k : ℕ) (hk : (m : ℤ) - r = k)
    (f : StackOver.Hom Rep(Z) G) (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ M)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification (f.left.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
    (w : OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    let X := TopCat.of (ComplexPoint Z)
    let c := algebraicLineBundleFirstChernClass Z d L
    let a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ :=
      DirectSum.of (fun j => (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
        2 (complexIntegralClass X 2 c)
    let hp := properDMStack_hom_isProper (schemeStackOver_dm_ft Z) hG (schemeStackOver_isProper Z) f
    mixedKroneckerPairing ℂ X (2*m)
      ((a ^ r * ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom w) (2*m))
      (cl m x) =
    mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj M) (2*k) (w (2*k))
      (properDMStackBettiCycleClass hG hproper π hcoarse k
        (chowProperPushforward ℂ k (schemeStackOver_dm_ft Z) hG f hp
          (rationalChowReindex hk
            (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
              hZ (stackFiniteLocallyFree_toEtale B) r m x)))) := by
  intro cl X c a hp
  let u := rationalChowReindex hk
    (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      hZ (stackFiniteLocallyFree_toEtale B) r m x)
  let eG := complexAlgebraicSpaceSchemeMap Z g
  refine (bigJFixed_pairing_power Z d m hZ B hB L e x r k hk
    (ordinaryCohomologyPullback ℂ eG.hom w)).trans ?_
  have hn := mixedKroneckerPairing_naturality ℂ eG (2*k) (w (2*k)) (cl k u)
  rw [← ordinaryCohomologyPullback_apply ℂ eG w (2*k)] at hn
  refine hn.trans (congrArg (mixedKroneckerPairing ℂ _ (2*k) (w (2*k))) ?_)
  have hval := properDMStackBettiCycleClass_pushforward hG hproper π hcoarse k Z f g hg u
  let : Z.left.Over S := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ S) := hZft
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom] at hval
  exact hval.symm

end HodgeAtoms
