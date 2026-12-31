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
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.padding_retraction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.foldr_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_projectors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_list
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A moving bundle is a summand of twists of a single constant rank bundle.
Pad the entire pullback once and descend the weight projectors through its twists. -/
theorem exists_uniform_twist_retract {k : Type} [Field k]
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
            pr t pr t cell (W i E)).val.app (op x) m) = m),
      ∃ (l : List (Fin 1 →₀ ℤ)) (n : ℕ) (E : StackFiniteLocallyFreeModule (OnBase F).X),
        (∀ χ ∈ l, χ ≠ 0) ∧ (∀ x, ∀ t : x.base, (E.pullback x).rank t = n) ∧
        ∃ C : StackFiniteLocallyFreeModule Q,
          Nonempty ((stackFiniteLocallyFree_biprod B C).carrier ≅
            ((l.map fun i => W i E).foldr stackFiniteLocallyFree_biprod
              (stackFiniteLocallyFree_zero Q)).carrier) := by
  classical
  dsimp only
  intro Q t cover B eps cell cart hq W hW hscalar
  refine (exists_moving_weightProjectors hF H hLF hH lin h0).elim fun s hh => hh.elim fun e hh =>
    hh.elim fun hs1 hh => hh.elim fun he hh => hh.elim fun hsum hh => hh.elim fun hα hα' => ?_
  refine (exists_carrier_projectors (OnBase F) hF.1 hF.2.2 (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B) H eps s e he hsum).elim fun f hh =>
    hh.elim fun hff hh => hh.elim fun hfs hfe => ?_
  refine (stackFiniteLocallyFree_rank_bounded_of_finiteType (OnBase F) hF.2.2 (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B)).elim fun n hn => ?_
  let E := stackPadding (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B) n
  refine (exists_stackPadding_retraction (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B) n).elim fun j hh => hh.elim fun r hjr => ?_
  let a (i : TauCeti.SplitTorus.characterGroup (Fin 1)) : Fin 1 →₀ ℤ := Multiplicative.toAdd (show Multiplicative (Fin 1 →₀ ℤ) from i)
  let K (i : TauCeti.SplitTorus.characterGroup (Fin 1)) := W (a i) E
  let κ (i : TauCeti.SplitTorus.characterGroup (Fin 1)) := (hW (a i) E).some
  have hfac (i : TauCeti.SplitTorus.characterGroup (Fin 1)) : ∃ (u : B.carrier ⟶ (K i).carrier) (v : (K i).carrier ⟶ B.carrier),
      stackFiniteLocallyFree_pullbackMap t u = f i ≫ j ≫ (κ i).hom ∧
      stackFiniteLocallyFree_pullbackMap t v = ((κ i).inv ≫ r) ≫ f i := by
    refine exists_descended_weight_factor (r := 1) (Q := Q) (OnBase F) t hF.1
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      B H eps cell _ hq (⇑(a i)) (e i) (hα i) (hα' i) (f i) (hfe i) cart cover (K i)
      (j ≫ (κ i).hom) ((κ i).inv ≫ r) ?_
    exact hscalar (a i) E
  choose u v hu hv using hfac
  refine (exists_foldr_biprod_factor B (stackFiniteLocallyFree_zero Q) s.toList K u v).elim fun U hh =>
    hh.elim fun V hUV => ?_
  have hone : U ≫ V = 𝟙 B.carrier := by
    apply carrierMap_ext_of_atlas t cover
    rw [hUV, stackFiniteLocallyFree_pullbackMap_list_sum, stackFiniteLocallyFree_pullbackMap_id,
      ← hfs, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stackFiniteLocallyFree_pullbackMap_comp, hu, hv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc j, hjr, Category.id_comp]
    exact hff i
  refine (exists_biprod_iso_of_retract B _ U V hone).elim fun C hC => hC.elim fun iso => ?_
  refine ⟨s.toList.map a, n, E, ?_, stackPadding_rank_of_bound (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B) n hn, C, ?_⟩
  · intro χ hχ h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hχ
    apply hs1
    have hi1 : i = 1 := Multiplicative.toAdd.injective h
    exact hi1 ▸ Finset.mem_toList.mp hi
  · rw [List.map_map]
    exact ⟨iso⟩

end HodgeAtoms
