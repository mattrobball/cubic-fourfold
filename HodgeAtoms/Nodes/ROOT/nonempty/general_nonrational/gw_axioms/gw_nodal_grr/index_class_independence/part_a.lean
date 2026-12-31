module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.pushout_ses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.whitney_transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option quotPrecheck false in
/-- The small étale module of a Cartesian finite locally free module, over the ring-valued
structure sheaf used by direct images and pullbacks. -/
local notation "EtaleOf[" hX "]" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

universe u

/-- Part (a) of the node `gw_nodal_grr.index_class_independence`: for a fixed globally generated
two-term resolution data input on `Y`, the pushed forward resolution terms have Cartesian finite
locally free representatives, and their Chern character and total Chern class ratios are
independent of the resolution. -/
theorem partA_resolution_independence {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (V : ModEt[schemeStack Y.left])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) V) :
    let hY := schemeStack_isDeligneMumford Y.left
    let push {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X'] ⥤ ModEt[X] :=
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')
    let pull {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X] ⥤ ModEt[X'] :=
      Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')
    let P (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push π.left hM.1 hC).obj ((pull f hY hC).obj E)
    let IsResolution (A B : ModEt[schemeStack Y.left]) (a : V ⟶ A) (b : A ⟶ B) : Prop :=
      (∃ w : a ≫ b = 0, (ShortComplex.mk a b w).ShortExact) ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) A ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) B ∧
      (∃ gen : A.GeneratingSections, gen.IsFiniteType) ∧
      (∃ gen : B.GeneratingSections, gen.IsFiniteType)
    let Represents (E : StackFiniteLocallyFreeModule M.X) (N : ModEt[M.X]) : Prop :=
      Nonempty (EtaleOf[hM.1] E ≅ N)
    let HasRank {M' : StackOver ℂₛ} (i : StackOver.Hom M' M)
        (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) : Prop :=
      ∀ (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback i.left E).pullback x).rank t = r
    ∀ (A B : Fin 2 → ModEt[schemeStack Y.left]) (a : ∀ k, V ⟶ A k) (b : ∀ k, A k ⟶ B k),
      (∀ k, IsResolution (A k) (B k) (a k) (b k)) →
      (∀ k, (∃ E, Represents E (P (A k))) ∧ ∃ E, Represents E (P (B k))) ∧
      ∀ (EA EB : Fin 2 → StackFiniteLocallyFreeModule M.X),
        (∀ k, Represents (EA k) (P (A k))) → (∀ k, Represents (EB k) (P (B k))) →
      ∀ (c : ConnectedComponents (StackPoints M.X)) (M' : StackOver ℂₛ) (i : StackOver.Hom M' M)
        (_ : IsStackConnectedComponentInclusion i.left c)
        (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack M'),
      ∃ (rA rB : Fin 2 → ℕ) (hA : ∀ k, HasRank i (EA k) (rA k))
        (hB : ∀ k, HasRank i (EB k) (rB k)),
        let ch (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :=
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left E) r hE
        let ct (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :
            PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)) :=
          PowerSeries.mk
            (chernOperationTotal M' hM' (stackFiniteLocallyFree_pullback i.left E) r hE)
        (∀ (j : ℕ) (m : ℤ),
          ch _ _ (hA 0) j m - ch _ _ (hB 0) j m = ch _ _ (hA 1) j m - ch _ _ (hB 1) j m) ∧
        (∀ k, IsUnit (ct _ _ (hB k))) ∧
        ct _ _ (hA 0) * Ring.inverse (ct _ _ (hB 0)) =
          ct _ _ (hA 1) * Ring.inverse (ct _ _ (hB 1)) ∧
        -- The common value is the Chern character of the complex `[P_A ⟶ P_B]`.
        ∀ (k : Fin 2) (K : CochainComplex (SheafOfModules.{0}
            (ringCatSheaf (StackBigFlatSite.structureSheaf M'.X.toSchPseudofunctor
              M'.X.isGroupoid))) ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
          (E : ℤ → StackFiniteLocallyFreeModule M'.X) (e : ∀ n, (E n).carrier ≅ K.X n)
          (r : ℤ → ℕ)
          (hr : ∀ (n : ℤ) (x : M'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            ((E n).pullback x).rank t = r n),
          E 0 = stackFiniteLocallyFree_pullback i.left (EA k) →
          E 1 = stackFiniteLocallyFree_pullback i.left (EB k) →
          ∀ (j : ℕ) (m : ℤ), (dmStackChernCharacter M' hM').2.2 K 0 1 E e r hr j m =
            ch _ _ (hA k) j m - ch _ _ (hB k) j m := by
  intro hY push pull P IsResolution Represents HasRank
  intro A B a b hres
  obtain ⟨⟨w0, hS0⟩, hA0, hB0, ⟨genA0, hgenA0⟩, ⟨genB0, hgenB0⟩⟩ := hres 0
  obtain ⟨⟨w1, hS1⟩, hA1, hB1, ⟨genA1, hgenA1⟩, ⟨genB1, hgenB1⟩⟩ := hres 1
  let S0 : ShortComplex (ModEt[schemeStack Y.left]) :=
    ShortComplex.mk (a 0) (b 0) w0
  let S1 : ShortComplex (ModEt[schemeStack Y.left]) :=
    ShortComplex.mk (a 1) (b 1) w1
  obtain ⟨hTermsS0, -⟩ :=
    twoTermIndexComplex π f hC hM.1 hProper hFlatFP hFibre S0 hS0 hV hA0 hB0
      genA0 hgenA0 genB0 hgenB0
  obtain ⟨hTermsS1, -⟩ :=
    twoTermIndexComplex π f hC hM.1 hProper hFlatFP hFibre S1 hS1 hV hA1 hB1
      genA1 hgenA1 genB1 hgenB1
  have hmemA0 : A 0 ∈ ({S0.X₂, S0.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    rfl
  have hmemB0 : B 0 ∈ ({S0.X₂, S0.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right
    rfl
  have hmemA1 : A 1 ∈ ({S1.X₂, S1.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    rfl
  have hmemB1 : B 1 ∈ ({S1.X₂, S1.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right
    rfl
  have hPA0 : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P (A 0)) :=
    (hTermsS0 (A 0) hmemA0).1
  have hPB0 : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P (B 0)) :=
    (hTermsS0 (B 0) hmemB0).1
  have hPA1 : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P (A 1)) :=
    (hTermsS1 (A 1) hmemA1).1
  have hPB1 : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P (B 1)) :=
    (hTermsS1 (B 1) hmemB1).1
  have hRep : ∀ k : Fin 2,
      (∃ E, Represents E (P (A k))) ∧ ∃ E, Represents E (P (B k)) := by
    intro k
    fin_cases k
    · obtain ⟨EA, ⟨eA⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P (A 0)) hPA0
      obtain ⟨EB, ⟨eB⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P (B 0)) hPB0
      exact ⟨⟨EA, ⟨eA⟩⟩, ⟨EB, ⟨eB⟩⟩⟩
    · obtain ⟨EA, ⟨eA⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P (A 1)) hPA1
      obtain ⟨EB, ⟨eB⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P (B 1)) hPB1
      exact ⟨⟨EA, ⟨eA⟩⟩, ⟨EB, ⟨eB⟩⟩⟩
  refine ⟨hRep, ?_⟩
  intro EA EB hEA hEB c M' i hinc hM'
  choose rA hA using fun k => exists_hasRank i.left c hinc (EA k)
  choose rB hB using fun k => exists_hasRank i.left c hinc (EB k)
  let Cpush : ModEt[schemeStack Y.left] := pushout (a 0) (a 1)
  obtain ⟨g0, g1, z0, z1, hS0C, hS1C⟩ :=
    pushout_shortExact_pair (a 0) (b 0) (a 1) (b 1) w0 w1 hS0 hS1
  let C0 : ShortComplex (ModEt[schemeStack Y.left]) :=
    ShortComplex.mk (pushout.inl (a 0) (a 1)) g0 z0
  let C1 : ShortComplex (ModEt[schemeStack Y.left]) :=
    ShortComplex.mk (pushout.inr (a 0) (a 1)) g1 z1
  have hC0exact : C0.ShortExact := hS0C
  have hC1exact : C1.ShortExact := hS1C
  have hCpush_fl : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) Cpush :=
    HodgeAtoms.isFiniteLocallyFree_of_shortExact (RingEt[schemeStack Y.left]) hC0exact hA0 hB1
  let q : A 0 ⊞ A 1 ⟶ Cpush :=
    biprod.desc (pushout.inl (a 0) (a 1)) (pushout.inr (a 0) (a 1))
  have hq_epi : Epi q := by
    refine ⟨fun {Z} f g hfg => ?_⟩
    apply pushout.hom_ext
    · have h := congrArg (fun t : (A 0 ⊞ A 1) ⟶ Z => biprod.inl ≫ t) hfg
      dsimp only [q] at h
      simpa only [← Category.assoc, biprod.inl_desc] using h
    · have h := congrArg (fun t : (A 0 ⊞ A 1) ⟶ Z => biprod.inr ≫ t) hfg
      dsimp only [q] at h
      simpa only [← Category.assoc, biprod.inr_desc] using h
  letI : Epi q := hq_epi
  let genC : Cpush.GeneratingSections := (genA0.biprod genA1).ofEpi q
  haveI : genA0.IsFiniteType := hgenA0
  haveI : genA1.IsFiniteType := hgenA1
  have hgenC : genC.IsFiniteType := inferInstance
  obtain ⟨hTerms0, -⟩ :=
    twoTermIndexComplex π f hC hM.1 hProper hFlatFP hFibre C0 hC0exact hA0 hCpush_fl hB1
      genC hgenC genB1 hgenB1
  have hmemC0 : Cpush ∈ ({C0.X₂, C0.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; left; rfl
  have hPC : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P Cpush) :=
    (hTerms0 Cpush hmemC0).1
  obtain ⟨EC, ⟨eC⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P Cpush) hPC
  obtain ⟨rC, hCrank⟩ := exists_hasRank i.left c hinc EC
  obtain ⟨wT0, hT0exact⟩ :=
    twoTermResolution_pushforward_shortExact π f hC hM.1 hProper hFlatFP hFibre
      C0 hC0exact hA0 hCpush_fl hB1 genA0 hgenA0 genC hgenC genB1 hgenB1
  obtain ⟨wT1, hT1exact⟩ :=
    twoTermResolution_pushforward_shortExact π f hC hM.1 hProper hFlatFP hFibre
      C1 hC1exact hA1 hCpush_fl hB0 genA1 hgenA1 genC hgenC genB0 hgenB0
  let T0 : ShortComplex (ModEt[M.X]) :=
    ShortComplex.mk
      ((push π.left hM.1 hC).map ((pull f hY hC).map (pushout.inl (a 0) (a 1))))
      ((push π.left hM.1 hC).map ((pull f hY hC).map g0)) wT0
  let T1 : ShortComplex (ModEt[M.X]) :=
    ShortComplex.mk
      ((push π.left hM.1 hC).map ((pull f hY hC).map (pushout.inr (a 0) (a 1))))
      ((push π.left hM.1 hC).map ((pull f hY hC).map g1)) wT1
  have hT0 : T0.ShortExact := hT0exact
  have hT1 : T1.ShortExact := hT1exact
  obtain ⟨eA0⟩ := hEA 0
  obtain ⟨eA1⟩ := hEA 1
  obtain ⟨eB0⟩ := hEB 0
  obtain ⟨eB1⟩ := hEB 1
  obtain ⟨f0w, g0w, w0w, hseq0⟩ :=
    whitney_transport i hM.1 hM' T0 hT0 hPA0 hPC hPB1 (EA 0) EC (EB 1)
      eA0 eC eB1
  obtain ⟨f1w, g1w, w1w, hseq1⟩ :=
    whitney_transport i hM.1 hM' T1 hT1 hPA1 hPC hPB0 (EA 1) EC (EB 0)
      eA1 eC eB0
  have hwhit0 := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left (EA 0))
    (stackFiniteLocallyFree_pullback i.left EC)
    (stackFiniteLocallyFree_pullback i.left (EB 1))
    (rA 0) rC (rB 1) (hA 0) hCrank (hB 1) f0w g0w w0w hseq0
  have hwhit1 := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left (EA 1))
    (stackFiniteLocallyFree_pullback i.left EC)
    (stackFiniteLocallyFree_pullback i.left (EB 0))
    (rA 1) rC (rB 0) (hA 1) hCrank (hB 0) f1w g1w w1w hseq1
  refine ⟨rA, rB, hA, hB, ?_, ?_, ?_, ?_⟩
  · intro j m
    exact sub_eq_sub_of_add_eq_add
      ((hwhit0.2 j m).symm.trans (hwhit1.2 j m))
  · intro k
    exact chernTotalSeries_isUnit M' hM' _ _ _
  · exact chernTotalVirtual_cancel M' hM'
      (stackFiniteLocallyFree_pullback i.left (EA 0))
      (stackFiniteLocallyFree_pullback i.left (EA 1))
      (stackFiniteLocallyFree_pullback i.left (EB 0))
      (stackFiniteLocallyFree_pullback i.left (EB 1))
      (stackFiniteLocallyFree_pullback i.left EC)
      (rA 0) (rA 1) (rB 0) (rB 1) rC
      (hA 0) (hA 1) (hB 0) (hB 1) hCrank
      f0w g0w w0w hseq0 f1w g1w w1w hseq1
  · intro k K _ _ E e r hr hE0 hE1 j m
    have hr0 : r 0 = rA k :=
      rank_eq_of_hasRank i c hinc (E 0) (hr 0) (by rw [hE0]; exact hA k)
    have hr1 : r 1 = rB k :=
      rank_eq_of_hasRank i c hinc (E 1) (hr 1) (by rw [hE1]; exact hB k)
    exact complexChernCharacter_twoTerm hM' K E e r hr
      (stackFiniteLocallyFree_pullback i.left (EA k))
      (stackFiniteLocallyFree_pullback i.left (EB k))
      (rA k) (rB k) (hA k) (hB k) hE0 hE1 hr0 hr1 j m

end HodgeAtoms.Stack
