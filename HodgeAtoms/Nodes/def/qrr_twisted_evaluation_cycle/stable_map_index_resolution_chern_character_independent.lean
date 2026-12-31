module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_finite_locally_free
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.curve
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
import Mathlib.Algebra.Category.Grp.Zero

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

private theorem universalCurve_fibre_cohomology (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K] [IsAlgClosed K]
    (s : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X) :
    ∃ (T : SpaceRep U.proj s) (D : Scheme.{0}) (d : D ⟶ Spec (.of K))
      (e : T.space ≅ yoneda.obj D),
      e.hom ≫ yoneda.map d = T.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
        CategoryTheory.Limits.IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
          (SheafOfModules.unit D.ringCatSheaf)) := by
  obtain ⟨T, D, d, e, he, hpre, hgen⟩ := U.geometricFibre K s
  have : PrestableFamily d := hpre
  have : CompactSpace D := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace d
  have : QuasiSeparatedSpace D :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated d
  refine ⟨T, D, d, e, he, inferInstance,
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily d).1.le, ?_⟩
  exact (AddCommGrpCat.isZero_iff_subsingleton).mpr
    (subsingleton_cohomology_one_of_genusZero d hgen)

private theorem pushPull_iso (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X)
    (N : ModEt[schemeStack Y.scheme])
    (h : Nonempty ((SheafOfModules.restrictScalars
        (structureSheafComparison (stableMapDMRealization Y n β).X).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull hM N)) :
    Nonempty ((SheafOfModules.restrictScalars
        (structureSheafComparison (stableMapDMRealization Y n β).X).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford)).obj
        ((Sheaf.modulePullback (RingEt[schemeStack Y.scheme]) (RingEt[U.curve])
          (inducedEtaleRingedToposMorphism U.f (schemeStack_isDeligneMumford Y.scheme)
            U.isDeligneMumford)).obj N)) := by
  rw [StableMapUniversalCurve.pushPull_def] at h
  exact h

private theorem chernCharacter_pushforward {M' M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (i : StackOver.Hom M' M) (hp : IsProperMorphismDMStacks hM' hM i)
    (F : StackFiniteLocallyFreeModule M.X) (r : ℕ)
    (hF : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hF' : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback i.left F).pullback x).rank t = r)
    (k : ℕ) (m : ℤ) (z : rationalChowGroup M'.X m) :
    (dmStackChernCharacter M hM).1 F r hF k m (chowProperPushforward ℂ m hM' hM i hp z) =
      chowProperPushforward ℂ (m - (k : ℤ)) hM' hM i hp
        ((dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left F) r hF' k m z) := by
  rw [(dmStackChernCharacter_def M hM).1 F r hF k m,
    (dmStackChernCharacter_def M' hM').1 (stackFiniteLocallyFree_pullback i.left F) r hF' k m]
  exact (chernPolynomialOperation_properPushforward (K := ℂ) hM' hM i hp F r hF
    (TauCeti.chernCharacterPolynomial r k) k m z).symm

private theorem chern_family_general {C M : StackOver (Spec (CommRingCat.of ℂ))}
    {Z : Over (Spec (CommRingCat.of ℂ))}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Z.left))
    (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hProper : IsProperStack π.left)
    (hFlat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of K))) M.X),
      ∃ (T : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of K))
        (e : T.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = T.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          CategoryTheory.Limits.IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)))
    (V : ModEt[schemeStack Z.left])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) V)
    (A B : Fin 2 → ModEt[schemeStack Z.left]) (a : ∀ j, V ⟶ A j) (b : ∀ j, A j ⟶ B j)
    (w : ∀ j, a j ≫ b j = 0) (hs : ∀ j, (ShortComplex.mk (a j) (b j) (w j)).ShortExact)
    (h1 : ∀ j, SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) (A j))
    (h2 : ∀ j, SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) (B j))
    (h3 : ∀ j, ∃ gen : (A j).GeneratingSections, gen.IsFiniteType)
    (h4 : ∀ j, ∃ gen : (B j).GeneratingSections, gen.IsFiniteType)
    (EA EB : Fin 2 → StackFiniteLocallyFreeModule M.X)
    (h5 : (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
      (stackFiniteLocallyFree_toEtale (EA j)) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM.1 hC)).obj
        ((Sheaf.modulePullback (RingEt[schemeStack Z.left]) (RingEt[C.X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Z.left) hC)).obj (A j)))))
    (h6 : (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
      (stackFiniteLocallyFree_toEtale (EB j)) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM.1 hC)).obj
        ((Sheaf.modulePullback (RingEt[schemeStack Z.left]) (RingEt[C.X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Z.left) hC)).obj (B j)))))
    (c : ConnectedComponents (StackPoints M.X))
    (M' : StackOver (Spec (CommRingCat.of ℂ))) (i : StackOver.Hom M' M)
    (hinc : IsStackConnectedComponentInclusion i.left c)
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M') :
    ∃ (rA rB : Fin 2 → ℕ)
      (hA : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (EA j)).pullback x).rank t = rA j)
      (hB : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (EB j)).pullback x).rank t = rB j),
      ∀ (k : ℕ) (m : ℤ),
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EA 0)) _ (hA 0) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EB 0)) _ (hB 0) k m =
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EA 1)) _ (hA 1) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EB 1)) _ (hB 1) k m := by
  have H := (indexClassIndependence π f hC hM hProper hFlat hFibre V hV).1 A B a b
    (fun j => ⟨⟨w j, hs j⟩, h1 j, h2 j, h3 j, h4 j⟩)
  obtain ⟨rA, rB, hA, hB, hch, -⟩ := H.2 EA EB h5 h6 c M' i hinc hM'
  exact ⟨rA, rB, hA, hB, hch⟩

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
  inducedEtaleRingedToposMorphism in
private theorem chern_family_of_hom {X : StackInGroupoids.{0}} {M : StackOver (Spec (CommRingCat.of ℂ))}
    {Z : Over (Spec (CommRingCat.of ℂ))}
    (p : StackInGroupoids.Hom X M.X) (f : StackInGroupoids.Hom X (schemeStack Z.left))
    (hC : IsDeligneMumford X)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hProper : IsProperStack p)
    (hFlat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) p)
    (hFibre : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of K))) M.X),
      ∃ (T : SpaceRep p s) (D : Scheme.{0}) (d : D ⟶ Spec (.of K))
        (e : T.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = T.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          CategoryTheory.Limits.IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)))
    (V : ModEt[schemeStack Z.left])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) V)
    (A B : Fin 2 → ModEt[schemeStack Z.left]) (a : ∀ j, V ⟶ A j) (b : ∀ j, A j ⟶ B j)
    (w : ∀ j, a j ≫ b j = 0) (hs : ∀ j, (ShortComplex.mk (a j) (b j) (w j)).ShortExact)
    (h1 : ∀ j, SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) (A j))
    (h2 : ∀ j, SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Z.left]) (B j))
    (h3 : ∀ j, ∃ gen : (A j).GeneratingSections, gen.IsFiniteType)
    (h4 : ∀ j, ∃ gen : (B j).GeneratingSections, gen.IsFiniteType)
    (EA EB : Fin 2 → StackFiniteLocallyFreeModule M.X)
    (h5 : (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
      (stackFiniteLocallyFree_toEtale (EA j)) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM.1 hC)).obj
        ((Sheaf.modulePullback (RingEt[schemeStack Z.left]) (RingEt[X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Z.left) hC)).obj (A j)))))
    (h6 : (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
      (stackFiniteLocallyFree_toEtale (EB j)) ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM.1 hC)).obj
        ((Sheaf.modulePullback (RingEt[schemeStack Z.left]) (RingEt[X])
          (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Z.left) hC)).obj (B j)))))
    (c : ConnectedComponents (StackPoints M.X))
    (M' : StackOver (Spec (CommRingCat.of ℂ))) (i : StackOver.Hom M' M)
    (hinc : IsStackConnectedComponentInclusion i.left c)
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M') :
    ∃ (rA rB : Fin 2 → ℕ)
      (hA : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (EA j)).pullback x).rank t = rA j)
      (hB : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (EB j)).pullback x).rank t = rB j),
      ∀ (k : ℕ) (m : ℤ),
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EA 0)) _ (hA 0) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EB 0)) _ (hB 0) k m =
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EA 1)) _ (hA 1) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (EB 1)) _ (hB 1) k m := by
  exact chern_family_general (C := ⟨X, Pseudofunctor.StrongTrans.vcomp p M.toBase⟩)
    (CategoryTheory.Over.homMk p rfl) f hC hM hProper hFlat hFibre V hV A B a b w hs h1 h2 h3 h4
    EA EB h5 h6 c M' i hinc hM'

private theorem component_chern_family (U : StableMapUniversalCurve Y n β)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (S : Fin 2 → StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V)
    (c : ConnectedComponents (StackPoints (stableMapDMRealization Y n β).X))
    (M' : StackOver (Spec (CommRingCat.of ℂ))) (i : StackOver.Hom M' (stableMapDMRealization Y n β))
    (hinc : IsStackConnectedComponentInclusion i.left c)
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M') :
    ∃ (rA rB : Fin 2 → ℕ)
      (hA : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (S j).EA).pullback x).rank t = rA j)
      (hB : ∀ j, ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left (S j).EB).pullback x).rank t = rB j),
      ∀ (k : ℕ) (m : ℤ),
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (S 0).EA) _ (hA 0) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (S 0).EB) _ (hB 0) k m =
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (S 1).EA) _ (hA 1) k m -
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left (S 1).EB) _ (hB 1) k m := by
  exact chern_family_of_hom (Z := Y.over) U.proj U.f U.isDeligneMumford (stableMapDMRealization_dm Y n β)
    U.isProper U.isFlat (universalCurve_fibre_cohomology U) V hV
    (fun j => (S j).A) (fun j => (S j).B) (fun j => (S j).a) (fun j => (S j).b)
    (fun j => (S j).w) (fun j => (S j).shortExact) (fun j => (S j).finiteLocallyFree_A)
    (fun j => (S j).finiteLocallyFree_B) (fun j => (S j).generated_A) (fun j => (S j).generated_B)
    (fun j => (S j).EA) (fun j => (S j).EB)
    (fun j => pushPull_iso U _ _ _ (S j).represents_A)
    (fun j => pushPull_iso U _ _ _ (S j).represents_B) c M' i hinc hM'

private theorem component_chern_eq (U : StableMapUniversalCurve Y n β)
    (V : ModEt[schemeStack Y.scheme])
    (R R' : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V)
    (c : ConnectedComponents (StackPoints (stableMapDMRealization Y n β).X))
    (M' : StackOver (Spec (CommRingCat.of ℂ))) (i : StackOver.Hom M' (stableMapDMRealization Y n β))
    (hinc : IsStackConnectedComponentInclusion i.left c)
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (a b a' b' : ℕ)
    (hA : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), ((stackFiniteLocallyFree_pullback i.left R.EA).pullback x).rank t = a)
    (hB : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), ((stackFiniteLocallyFree_pullback i.left R.EB).pullback x).rank t = b)
    (hA' : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), ((stackFiniteLocallyFree_pullback i.left R'.EA).pullback x).rank t = a')
    (hB' : ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), ((stackFiniteLocallyFree_pullback i.left R'.EB).pullback x).rank t = b')
    (k : ℕ) (m : ℤ) :
    (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left R.EA) a hA k m -
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left R.EB) b hB k m =
      (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left R'.EA) a' hA' k m -
        (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left R'.EB) b' hB' k m := by
  obtain ⟨rA, rB, h1, h2, h⟩ := component_chern_family U V
    (isFiniteLocallyFree_of_stableMapIndexResolution U V R) ![R, R'] c M' i hinc hM'
  obtain rfl : rA 0 = a := rank_eq_of_hasRank i c hinc _ (h1 0) hA
  obtain rfl : rB 0 = b := rank_eq_of_hasRank i c hinc _ (h2 0) hB
  obtain rfl : rA 1 = a' := rank_eq_of_hasRank i c hinc _ (h1 1) hA'
  obtain rfl : rB 1 = b' := rank_eq_of_hasRank i c hinc _ (h2 1) hB'
  exact h k m

private theorem pullback_rank {X' X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X' X)
    (F : StackFiniteLocallyFreeModule X) (r : ℕ)
    (hF : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (x : X'.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_pullback p F).pullback x).rank t = r := by
  rw [stackFiniteLocallyFree_pullback_pullback]
  exact hF ((Pseudofunctor.CoGrothendieck.map p).obj x) t

/-- The Chern character operation of a two-term resolution of the index does not depend on the
resolution: for a fixed universal curve, any two resolutions give the same operation. -/
@[blueprint "stable_map_index_resolution_chern_character_independent"]
theorem stableMapIndexResolutionChernCharacter_independent
    (U : StableMapUniversalCurve Y n β) (V : ModEt[schemeStack Y.scheme])
    (R R' : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V) (k : ℕ) (m : ℤ) :
    R.chernCharacter k m = R'.chernCharacter k m := by
  classical
  have hfin : Finite (ConnectedComponents (StackPoints (stableMapDMRealization Y n β).X)) :=
    finite_connectedComponents_of_finiteTypeStack _ (stableMapDMRealization_dm Y n β).2.2
  let _ := Fintype.ofFinite (ConnectedComponents (StackPoints (stableMapDMRealization Y n β).X))
  refine chow_eq_of_connectedComponent_pushforwards (stableMapDMRealization_dm Y n β) m _ _ ?_
  intro c M' i hinc hM' hp z
  have h := congrArg (chowProperPushforward ℂ (m - (k : ℤ)) hM' (stableMapDMRealization_dm Y n β) i hp)
    (LinearMap.congr_fun (component_chern_eq U V R R' c M' i hinc hM' _ _ _ _
      (pullback_rank i.left _ _ R.rank_A) (pullback_rank i.left _ _ R.rank_B)
      (pullback_rank i.left _ _ R'.rank_A) (pullback_rank i.left _ _ R'.rank_B) k m) z)
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub] at h
  rw [StableMapIndexResolution.chernCharacter_def, StableMapIndexResolution.chernCharacter_def,
    LinearMap.sub_apply, LinearMap.sub_apply,
    chernCharacter_pushforward hM' _ i hp _ _ R.rank_A (pullback_rank i.left _ _ R.rank_A),
    chernCharacter_pushforward hM' _ i hp _ _ R.rank_B (pullback_rank i.left _ _ R.rank_B),
    chernCharacter_pushforward hM' _ i hp _ _ R'.rank_A (pullback_rank i.left _ _ R'.rank_A),
    chernCharacter_pushforward hM' _ i hp _ _ R'.rank_B (pullback_rank i.left _ _ R'.rank_B)]
  exact h

end HodgeAtoms.Stack

