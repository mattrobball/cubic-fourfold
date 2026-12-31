module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.atlas_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_projector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_twist_scalar
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.descended_weight_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_iso
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.weight_splitting_of_scalar
import HodgeAtoms.Nodes.def.chow.virtual_localization.resolved_pot_localization.moving_atlas_cover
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

-- Use notation so the stack endpoints expand identically in the scalar and splitting lemmas.
local notation "Group₁" k:max => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "Torus₁" k:max => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Action₁" k:max F:max => trivialCoherentAction (yonedaGrp.obj (Group₁ k)) (F).val
local notation "Quotient₁" k:max F:max => (stackActionQuotient (Group₁ k) F (Action₁ k F)).X
local notation "Class₁" k:max => (quotientStackOver (Group₁ k).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X
local notation "Lift₁" i:max => Finsupp.embDomain
  (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i
local notation "Line₁" k:max i:max => torusCharacterLine
  (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm (Lift₁ i)

/-- On a trivial quotient the labelled bundle splits as the sum of the twists of its
weight modules for any duplicate-free list containing their support. -/
theorem exists_nonzero_weight_splitting {k : Type} [Field k]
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
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (Y := Q) (Z := (OnBase F).X) t B)) ≅ H)
      (_ : IsLabelledQuotientModuleLinearization G F T (splitTorusOverSpecIso k (ULift.{0} (Fin 1)))
        hF.1 hP B H eps lin.lin)
      (desc : (stackActionQuotientSlicePresentation G F
        (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ F.val)
      (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F A (𝟙 _) desc)
      (l : List (Fin 1 →₀ ℤ)) (_ : l.Nodup)
      (_ : ∀ χ, χ ≠ 0 → χ ∉ l → IsZero
        (moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd χ))),
      ∃ E : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X,
        (∀ χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
          (stackFiniteLocallyFree_toEtale (E χ)) ≅
          moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd χ))) ∧
        Nonempty (B.carrier ≅
          ((l.map fun χ => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G F desc hd).left (E χ))
            (stackFiniteLocallyFree_pullback (stackActionQuotientForget G F A).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm
                (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) χ)))).foldr
              stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero Q)).carrier) := by
  dsimp only
  intro B eps h desc hd l hn hc
  refine ((isLabelledQuotientModuleLinearization_iff (Group₁ k) F (Torus₁ k)
    (splitTorusOverSpecIso k (ULift.{0} (Fin 1))) hF.1
    (groupSchemeActionProduct_isDeligneMumford (Torus₁ k) (OnBase F) hF.1)
    B H eps lin.lin).mp h).elim fun w hw => ?_
  refine (exists_projection_linearization (F := (OnBase F).X) (Q := Quotient₁ k F)
    (P := (groupSchemeActionProduct (Torus₁ k).X (OnBase F)).X)
    (stackActionQuotientAtlasMap (Group₁ k) F (Action₁ k F)).left
    (groupSchemeActionProjectionPseudofunctor (Torus₁ k).X (OnBase F))
    (trivialDmStackGroupAction (Torus₁ k) F).smul
    (trivialDmStackGroupAction_smul_eq_proj (Torus₁ k) F) hF.1
    (groupSchemeActionProduct_isDeligneMumford (Torus₁ k) (OnBase F) hF.1)
    B H eps w.cell lin.lin hw).elim fun cell hh => hh.elim fun hcell hh =>
      hh.elim fun cart hq => ?_
  refine exists_weight_splitting_of_scalar F hF H hLF hH lin h0 (Q := (Quotient₁ k F))
    (stackActionQuotientAtlasMap (Group₁ k) F (Action₁ k F)).left
    (quotientAtlas_fppf_cover_with_instance (k := k) (r := 1) F (Action₁ k F)) B eps cell cart hq
    (fun i E => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback (Y := (OnBase F).X) (Z := (Quotient₁ k F))
        (trivialActionQuotientProjection (Group₁ k) F desc hd).left E)
      (stackFiniteLocallyFree_pullback (Y := (Class₁ k)) (Z := (Quotient₁ k F))
        (stackActionQuotientForget (Group₁ k) F (Action₁ k F)).left (Line₁ k i))) ?_ ?_ l hn hc
  · refine (exists_trivialQuotient_atlas_isos (Group₁ k) F desc hd).elim fun z hh =>
      hh.elim fun he ht => he.elim fun eta => ht.elim fun theta => ?_
    intro i E
    exact (bigJFixed_section_iso (A := (Quotient₁ k F)) (B := (OnBase F).X)
      (C := (Class₁ k)) (p :=
        (trivialActionQuotientProjection (Group₁ k) F desc hd).left) (q :=
        (stackActionQuotientForget (Group₁ k) F (Action₁ k F)).left)
      (j := (stackActionQuotientAtlasMap (Group₁ k) F (Action₁ k F)).left)
      (OnBase F).toBase z eta theta E (Line₁ k i) (fun y x => torusCharacterLine_rank (Lift₁ i) y x)).2
  · intro i E
    exact twistedBundle_cell_scalar F (splitTorusOverSpecIso k (ULift.{0} (Fin 1))) w desc hd E
      (Lift₁ i) (fun m => i m) (funext fun m => Finsupp.embDomain_apply_self
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i m) cell hcell
end HodgeAtoms
