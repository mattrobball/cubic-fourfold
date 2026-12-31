module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.padding_retraction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.atlas_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.moving_atlas_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_projector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_twist_scalar
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.descended_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.foldr_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_projectors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id


import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.uniform_twist_retract
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_list
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.constant_twist_sum
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.labelled_projection_cell
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

attribute [local instance high] instIsDomain instIsNoetherianRingOfIsArtinianRing FiniteDimensional.finiteDimensional_self
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Let `B` be a bundle on the quotient of a trivial action of a torus of rank one on a stack of
finite type, inducing a linearization without weight zero part. Then `B` is a direct summand of a
finite sum of twists of one bundle of constant rank from the stack by lines of nonzero
characters. -/
theorem exists_movingWeightBundle_summand {k : Type} [Field k]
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
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let Q := (stackActionQuotient G F A).X
    let t : StackInGroupoids.Hom (OnBase F).X Q := (stackActionQuotientAtlasMap G F A).left
    let hP := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF.1
    ∀ (B : StackFiniteLocallyFreeModule Q)
      (eps : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅ H)
      (_ : IsLabelledQuotientModuleLinearization G F T (splitTorusOverSpecIso k (ULift.{0} (Fin 1)))
        hF.1 hP B H eps lin.lin)
      (desc : (stackActionQuotientSlicePresentation G F
        (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ F.val)
      (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F A (𝟙 _) desc),
      ∃ (l : List (Fin 1 →₀ ℤ)) (n : ℕ) (E : StackFiniteLocallyFreeModule (OnBase F).X),
        (∀ χ ∈ l, χ ≠ 0) ∧ (∀ x, ∀ t : x.base, (E.pullback x).rank t = n) ∧
        ∃ C : StackFiniteLocallyFreeModule Q,
          Nonempty ((stackFiniteLocallyFree_biprod B C).carrier ≅
            (movingWeightBundle (⟨F, A, hF⟩ : AffineEquivariantDMStack k 1)
              (trivialActionQuotientProjection G F desc hd).left l fun _ => E).carrier) := by
  dsimp only
  intro B eps h desc hd
  refine (exists_labelled_projection_cell (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (splitTorusOverSpecIso k (ULift.{0} (Fin 1)))
    hF.1 (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1) B H eps lin.lin h).elim fun w hh => hh.elim fun cell hh =>
      hh.elim fun hcell hh => hh.elim fun cart hq => ?_
  refine exists_movingWeightBundle_const_neg (⟨F, (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val), hF⟩ : AffineEquivariantDMStack k 1)
    (Z := (OnBase F).X) (trivialActionQuotientProjection (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F desc hd).left B ?_
  refine exists_uniform_twist_retract F hF H hLF hH lin h0 (Q := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).X)
    (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).left (quotientAtlas_fppf_cover_with_instance (k := k) (r := 1) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)) B eps cell cart hq
    (fun i E => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback (Y := (OnBase F).X) (Z := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).X) (trivialActionQuotientProjection (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F desc hd).left E)
      (stackFiniteLocallyFree_pullback (Y := (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X) (Z := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).X) (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).left (torusCharacterLine (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i)))) ?_ ?_
  · refine (exists_trivialQuotient_atlas_isos (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F desc hd).elim fun z hh =>
      hh.elim fun he ht => he.elim fun eta => ht.elim fun theta => ?_
    intro i E
    exact (bigJFixed_section_iso (A := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).X) (B := (OnBase F).X)
      (C := (quotientStackOver (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X) (p := (trivialActionQuotientProjection (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F desc hd).left) (q := (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).left) (j := (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))) F.val)).left)
      (OnBase F).toBase z eta theta E (torusCharacterLine (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i)) (fun y x => torusCharacterLine_rank (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i) y x)).2
  · intro i E
    exact twistedBundle_cell_scalar F (splitTorusOverSpecIso k (ULift.{0} (Fin 1))) w desc hd E
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i) (fun m => i m) (funext fun m => Finsupp.embDomain_apply_self
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i m) cell hcell
end HodgeAtoms
