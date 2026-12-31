module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.descended_weight_factor
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.weight_image_family
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.atlas_weight_factors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_restriction.projection_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_projectors_detection_apply
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A linearized bundle is the sum of its weight images twisted by any operation
whose restriction is the identity and whose cell is the indicated character. -/
theorem exists_weight_splitting_of_scalar {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      H)
    (h0 : IsZero (moduleWeightSubsheaf 1 F hF.1 H hH lin 1)) :
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
    let hP := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF.1
    let P := (groupSchemeActionProduct (T).X (OnBase F)).X
    let pr : StackInGroupoids.Hom P (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor (T).X (OnBase F)
    ∀ {Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom (OnBase F).X Q)
      (_ : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
        ∃ (y : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
          (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
          Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
      (B : StackFiniteLocallyFreeModule Q)
      (eps : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B)) ≅ H)
      (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t)
      (_ : IsTwoCartesianWithCell (F := (OnBase F).X) (X := Q) (F' := P) (X' := (OnBase F).X)
        t t pr pr cell)
      (_ : IsQuotientModuleLinearization t pr pr hF.1 hP B H eps cell
        (lin.lin ≪≫ (dmModulePullbackCongr hF.1 hP
          (trivialDmStackGroupAction_smul_eq_proj T F)).app H))
      (W : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X → StackFiniteLocallyFreeModule Q)
      (_ : ∀ i (E : StackFiniteLocallyFreeModule (OnBase F).X), Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback t (W i E)).carrier))
      (_ : ∀ (i : Fin 1 →₀ ℤ) E (x : P.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_pullback pr
          (stackFiniteLocallyFree_pullback t (W i E))).carrier.val.obj (op x)),
        gammaSmul' (stackFiniteLocallyFree_pullback pr (stackFiniteLocallyFree_pullback t (W i E)))
          (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op
            (splitTorusMonomial (Spec (CommRingCat.of k)) (fun m => i m)))
          ((stackModuleCellMap (W := P) (F := (OnBase F).X) (Z := (OnBase F).X) (X := Q)
            pr t pr t cell (W i E)).val.app (op x) m) = m)
      (l : List (Fin 1 →₀ ℤ)) (_ : l.Nodup)
      (_ : ∀ χ, χ ≠ 0 → χ ∉ l → IsZero
        (moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd χ))),
      ∃ E : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X,
        (∀ χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
          (stackFiniteLocallyFree_toEtale (E χ)) ≅
          moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd χ))) ∧
        Nonempty (B.carrier ≅
          ((l.map fun i => W i (E i)).foldr stackFiniteLocallyFree_biprod
            (stackFiniteLocallyFree_zero Q)).carrier) := by
  classical
  dsimp only
  intro Q t cover B eps cell cart hq W hW hscalar l hn hc
  refine (exists_weight_image_family F hF H hLF hH lin h0
    (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B) eps l hc).elim fun E hh =>
    hh.elim fun r hh => hh.elim fun hor hh => hh.elim fun hr hh => hh.elim fun hfe hE => ?_
  refine ⟨E, hE, ?_⟩
  refine exists_iso_of_atlas_factors (F := (OnBase F).X) (Q := Q) t cover B l hn
    (fun i => W i (E i)) E r hor
    ((List.sum_toFinset (fun i => (r i).r ≫ (r i).i) hn).symm.trans hr)
    (fun i => (hW i (E i)).some) ?_
  intro i
  let a : TauCeti.SplitTorus.characterGroup (Fin 1) :=
    (Multiplicative.ofAdd : (Fin 1 →₀ ℤ) ≃ Multiplicative (Fin 1 →₀ ℤ)) i
  refine exists_descended_weight_factor (r := 1) (Q := Q) (OnBase F) t hF.1
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
    B H eps cell _ hq (⇑(Multiplicative.toAdd (show Multiplicative (Fin 1 →₀ ℤ) from a)))
    (moduleWeightProjector 1 F hF.1 H hH lin a)
    ?_ ?_ ((r i).r ≫ (r i).i) (hfe i) cart cover (W i (E i))
    ((r i).r ≫ (hW i (E i)).some.hom) ((hW i (E i)).some.inv ≫ (r i).i) ?_
  · with_reducible exact moving_weight_detection_apply hF H hH lin a
  · rw [Iso.trans_hom]
    exact moduleWeightProjector_comm_projection H hH lin a
  · exact hscalar i (E i)

end HodgeAtoms
