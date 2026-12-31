module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

/-! # The finitely many nonzero weight projectors of a moving linearized bundle -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Orthogonal idempotents whose images have a coproduct isomorphic to the object sum to the
identity when only finitely many of them are nonzero. -/
theorem sum_eq_id_of_isIso_sigmaDesc {C : Type*} [Category* C] [Preadditive C] [HasImages C]
    [HasEqualizers C] {I : Type*} [DecidableEq I] {J : Type*} (g : J ≃ I) {H : C} (e : I → (H ⟶ H))
    (ho : ∀ i j, e i ≫ e j = if i = j then e i else 0) (s : Finset I) (hs : ∀ i ∉ s, e i = 0)
    [HasCoproduct fun j : J => image (e (g j))]
    [IsIso (Sigma.desc fun j : J => image.ι (e (g j)))] : ∑ i ∈ s, e i = 𝟙 H := by
  apply (cancel_epi (Sigma.desc fun j : J => image.ι (e (g j)))).mp
  refine Sigma.hom_ext _ _ fun j => ?_
  simp only [← Category.assoc, Sigma.ι_comp_desc]
  apply (cancel_epi (factorThruImage (e (g j)))).mp
  rw [← Category.assoc, ← Category.assoc, image.fac, Category.comp_id,
    Preadditive.comp_sum]
  have hsum : ∑ i ∈ s, e (g j) ≫ e i = ∑ i ∈ s, (if g j = i then e (g j) else 0) :=
    Finset.sum_congr rfl fun i _ => ho (g j) i
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hs (g j) h).symm

open scoped Classical in
/-- A linearized finite locally free module without zero weight for the trivial action of a split
torus has orthogonal weight projectors, only finitely many of which are nonzero, all of nonzero
characters, and these sum to the identity. -/
theorem exists_moving_weightProjector_sum {k : Type u} [Field k] {r : ℕ}
    {F : FppfSliceStack (Spec (CommRingCat.of k))} (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H)
    (h0 : IsZero (moduleWeightSubsheaf r F hF.1 H hH lin 1)) :
    ∃ s : Finset (TauCeti.SplitTorus.characterGroup (Fin r)), 1 ∉ s ∧
      (∀ i j, moduleWeightProjector r F hF.1 H hH lin i ≫ moduleWeightProjector r F hF.1 H hH lin j =
        if i = j then moduleWeightProjector r F hF.1 H hH lin i else 0) ∧
      (∀ i ∉ s, moduleWeightProjector r F hF.1 H hH lin i = 0) ∧
      ∑ i ∈ s, moduleWeightProjector r F hF.1 H hH lin i = 𝟙 H := by
  classical
  have ho (i j) : moduleWeightProjector r F hF.1 H hH lin i ≫
      moduleWeightProjector r F hF.1 H hH lin j =
      if i = j then moduleWeightProjector r F hF.1 H hH lin i else 0 := by
    rw [moduleWeightProjector_comp r F hF.1 H hH lin i j]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hz (i) (h : IsZero (moduleWeightSubsheaf r F hF.1 H hH lin i)) :
      moduleWeightProjector r F hF.1 H hH lin i = 0 := by
    rw [← image.fac (moduleWeightProjector r F hF.1 H hH lin i)]
    exact (congrArg (factorThruImage (moduleWeightProjector r F hF.1 H hH lin i) ≫ ·)
      ((show IsZero (image (moduleWeightProjector r F hF.1 H hH lin i)) from h).eq_of_src
        (image.ι (moduleWeightProjector r F hF.1 H hH lin i)) 0)).trans comp_zero
  obtain ⟨S, hS⟩ := exists_finset_isZero_moduleWeightSubsheaf hF H hLF hH lin
  let s₀ : Finset (TauCeti.SplitTorus.characterGroup (Fin r)) :=
    S.image fun χ => (Multiplicative.ofAdd χ : Multiplicative (Fin r →₀ ℤ))
  let s := s₀.erase 1
  have hs (i) (hi : i ∉ s) : moduleWeightProjector r F hF.1 H hH lin i = 0 := by
    by_cases h1 : i = 1
    · rw [h1]
      exact hz 1 h0
    · refine hz i (hS (Multiplicative.toAdd (show Multiplicative (Fin r →₀ ℤ) from i)) fun h => ?_)
      exact hi (Finset.mem_erase.mpr ⟨h1, Finset.mem_image.mpr ⟨_, h, rfl⟩⟩)
  have hsum : ∑ i ∈ s, moduleWeightProjector r F hF.1 H hH lin i = 𝟙 H := by
    have : IsIso (Sigma.desc fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        image.ι (moduleWeightProjector r F hF.1 H hH lin (Equiv.ulift χ))) :=
      (splitTorus_moduleWeightProjectors r F hF.1).2.2.2.1 H hH lin
    exact sum_eq_id_of_isIso_sigmaDesc Equiv.ulift
      (fun i => moduleWeightProjector r F hF.1 H hH lin i) ho s hs
  exact ⟨s, Finset.notMem_erase _ _, ho, hs, hsum⟩

end HodgeAtoms
