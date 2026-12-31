module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.gluing_ses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.push_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.section_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.series_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.whitney_transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.short_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating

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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false in
/-- The small étale module of a Cartesian finite locally free module, over the ring-valued
structure sheaf used by direct images and pullbacks. -/
local notation "EtaleOf[" hX "]" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

universe u

/-- Part (b) of the node `gw_nodal_grr.index_class_independence`: gluing at a node. If the
curve family is obtained by gluing two families along sections with an exact gluing sequence,
then for a resolution of `V` the pushed-forward Chern character satisfies the additive gluing
formula and the total Chern class satisfies the corresponding multiplicative formula. -/
theorem partB_gluing_independence
    {C M : StackOver ℂₛ} {Y : Over ℂₛ}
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
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) V)
    (C' : Fin 2 → StackOver ℂₛ) (π' : ∀ l, StackOver.Hom (C' l) M)
    (hC' : ∀ l, IsDeligneMumford (C' l).X)
    (hProper' : ∀ l, IsProperStack (π' l).left)
    (hFlatFP' : ∀ l, IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (π' l).left)
    (hFibre' : ∀ (l : Fin 2) (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep (π' l).left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)))
    (ν : ∀ l, StackInGroupoids.Hom (C' l).X C.X)
    (aCell : ∀ l, Cell((C' l).X,M.X;(ν l).vcomp π.left,(π' l).left))
    (σ' : ∀ l, StackInGroupoids.Hom M.X (C' l).X)
    (bCell : ∀ l, Cell(M.X,M.X;(σ' l).vcomp (π' l).left,
      Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor))
    (σ : StackInGroupoids.Hom M.X C.X)
    (θ : ∀ l, Cell(M.X,C.X;(σ' l).vcomp (ν l),σ))
    (T : ShortComplex (ModEt[C.X])) (hT : T.ShortExact)
    (i1 : T.X₁ ≅ 𝟙_ (ModEt[C.X]))
    (i2 : T.X₂ ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 0) hC (hC' 0))).obj
          (𝟙_ (ModEt[(C' 0).X])) ⊞
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (ν 1) hC (hC' 1))).obj
          (𝟙_ (ModEt[(C' 1).X])))
    (i3 : T.X₃ ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism σ hC hM.1)).obj
        (𝟙_ (ModEt[M.X])))
    (A B : ModEt[schemeStack Y.left]) (a : V ⟶ A) (b : A ⟶ B)
    (hres : (∃ w : a ≫ b = 0, (ShortComplex.mk a b w).ShortExact) ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) A ∧
      SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) B ∧
      (∃ gen : A.GeneratingSections, gen.IsFiniteType) ∧
      (∃ gen : B.GeneratingSections, gen.IsFiniteType)) :
    let hY := schemeStack_isDeligneMumford Y.left
    let push {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X'] ⥤ ModEt[X] :=
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')
    let pull {X X' : StackInGroupoids.{0}} (g : StackInGroupoids.Hom X' X)
        (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ModEt[X] ⥤ ModEt[X'] :=
      Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')
    let P (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push π.left hM.1 hC).obj ((pull f hY hC).obj E)
    let P' (l : Fin 2) (E : ModEt[schemeStack Y.left]) : ModEt[M.X] :=
      (push (π' l).left hM.1 (hC' l)).obj ((pull ((ν l).vcomp f) hY (hC' l)).obj E)
    let evV : ModEt[M.X] := (pull (σ.vcomp f) hY hM.1).obj V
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
    ((∃ E, Represents E (P A)) ∧ (∃ E, Represents E (P B)) ∧
        (∀ l, (∃ E, Represents E (P' l A)) ∧ ∃ E, Represents E (P' l B)) ∧
        ∃ E, Represents E evV) ∧
      ∀ (EA EB EV : StackFiniteLocallyFreeModule M.X)
        (EA' EB' : Fin 2 → StackFiniteLocallyFreeModule M.X),
        Represents EA (P A) → Represents EB (P B) → Represents EV evV →
        (∀ l, Represents (EA' l) (P' l A)) → (∀ l, Represents (EB' l) (P' l B)) →
      ∀ (c : ConnectedComponents (StackPoints M.X)) (M' : StackOver ℂₛ) (i : StackOver.Hom M' M)
        (_ : IsStackConnectedComponentInclusion i.left c)
        (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack M'),
      ∃ (rA rB rV : ℕ) (rA' rB' : Fin 2 → ℕ) (hA : HasRank i EA rA) (hB : HasRank i EB rB)
        (hEV : HasRank i EV rV) (hA' : ∀ l, HasRank i (EA' l) (rA' l))
        (hB' : ∀ l, HasRank i (EB' l) (rB' l)),
        let ch (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :=
          (dmStackChernCharacter M' hM').1 (stackFiniteLocallyFree_pullback i.left E) r hE
        let ct (E : StackFiniteLocallyFreeModule M.X) (r : ℕ) (hE : HasRank i E r) :
            PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)) :=
          PowerSeries.mk
            (chernOperationTotal M' hM' (stackFiniteLocallyFree_pullback i.left E) r hE)
        (∀ (j : ℕ) (m : ℤ),
          ch _ _ hA j m - ch _ _ hB j m =
            (ch _ _ (hA' 0) j m - ch _ _ (hB' 0) j m) +
              (ch _ _ (hA' 1) j m - ch _ _ (hB' 1) j m) - ch _ _ hEV j m) ∧
        IsUnit (ct _ _ hB) ∧ (∀ l, IsUnit (ct _ _ (hB' l))) ∧ IsUnit (ct _ _ hEV) ∧
        ct _ _ hA * Ring.inverse (ct _ _ hB) =
          (ct _ _ (hA' 0) * Ring.inverse (ct _ _ (hB' 0))) *
            (ct _ _ (hA' 1) * Ring.inverse (ct _ _ (hB' 1))) * Ring.inverse (ct _ _ hEV) := by
  obtain ⟨⟨w, hS⟩, hAfl, hBfl, ⟨genA, hgenA⟩, ⟨genB, hgenB⟩⟩ := hres
  intro hY push pull P P' evV IsResolution Represents HasRank
  let S : ShortComplex (ModEt[schemeStack Y.left]) := ShortComplex.mk a b w
  have hSexact : S.ShortExact := hS
  have hmemA : A ∈ ({S.X₂, S.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    rfl
  have hmemB : B ∈ ({S.X₂, S.X₃} : Set (ModEt[schemeStack Y.left])) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right
    rfl
  obtain ⟨hTerms, -⟩ :=
    twoTermIndexComplex π f hC hM.1 hProper hFlatFP hFibre S hSexact hV hAfl hBfl
      genA hgenA genB hgenB
  have hPAfl : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P A) :=
    (hTerms A hmemA).1
  have hPBfl : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P B) :=
    (hTerms B hmemB).1
  have hPrimeFl : ∀ l, SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P' l A) ∧
      SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P' l B) := by
    intro l
    obtain ⟨hTermsL, -⟩ :=
      twoTermIndexComplex (π' l) ((ν l).vcomp f) (hC' l) hM.1
        (hProper' l) (hFlatFP' l) (hFibre' l) S hSexact hV hAfl hBfl
        genA hgenA genB hgenB
    exact ⟨(hTermsL A hmemA).1, (hTermsL B hmemB).1⟩
  have hEvV_fl : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) evV :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (RingEt[schemeStack Y.left]) (RingEt[M.X])
      (inducedEtaleRingedToposMorphism (σ.vcomp f) hY hM.1) hV
  have hReps : (∃ E, Represents E (P A)) ∧ (∃ E, Represents E (P B)) ∧
      (∀ l, (∃ E, Represents E (P' l A)) ∧ ∃ E, Represents E (P' l B)) ∧
      ∃ E, Represents E evV := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨E, ⟨e⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P A) hPAfl
      exact ⟨E, ⟨e⟩⟩
    · obtain ⟨E, ⟨e⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 (P B) hPBfl
      exact ⟨E, ⟨e⟩⟩
    · intro l
      refine ⟨?_, ?_⟩
      · obtain ⟨E, ⟨e⟩⟩ :=
          exists_represents_of_isFiniteLocallyFree hM.1 (P' l A) (hPrimeFl l).1
        exact ⟨E, ⟨e⟩⟩
      · obtain ⟨E, ⟨e⟩⟩ :=
          exists_represents_of_isFiniteLocallyFree hM.1 (P' l B) (hPrimeFl l).2
        exact ⟨E, ⟨e⟩⟩
    · obtain ⟨E, ⟨e⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 evV hEvV_fl
      exact ⟨E, ⟨e⟩⟩
  refine ⟨hReps, ?_⟩
  intro EA EB EV EA' EB' hEA hEB hEV hEA' hEB' c M' i hinc hM'
  obtain ⟨rA, hRankA⟩ := exists_hasRank i.left c hinc EA
  obtain ⟨rB, hRankB⟩ := exists_hasRank i.left c hinc EB
  obtain ⟨rV, hRankV⟩ := exists_hasRank i.left c hinc EV
  choose rA' hRankA' using fun l => exists_hasRank i.left c hinc (EA' l)
  choose rB' hRankB' using fun l => exists_hasRank i.left c hinc (EB' l)
  -- Extra representatives for biproducts and evaluation modules
  have hP'A_biprod_fl : SheafOfModules.isFiniteLocallyFree (Oet[M.X])
      (P' 0 A ⊞ P' 1 A) :=
    HodgeAtoms.isFiniteLocallyFree_biprod (RingEt[M.X]) (hPrimeFl 0).1 (hPrimeFl 1).1
  have hP'B_biprod_fl : SheafOfModules.isFiniteLocallyFree (Oet[M.X])
      (P' 0 B ⊞ P' 1 B) :=
    HodgeAtoms.isFiniteLocallyFree_biprod (RingEt[M.X]) (hPrimeFl 0).2 (hPrimeFl 1).2
  let evA : ModEt[M.X] := (pull (σ.vcomp f) hY hM.1).obj A
  let evB : ModEt[M.X] := (pull (σ.vcomp f) hY hM.1).obj B
  have hEvA_fl : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) evA :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (RingEt[schemeStack Y.left]) (RingEt[M.X])
      (inducedEtaleRingedToposMorphism (σ.vcomp f) hY hM.1) hAfl
  have hEvB_fl : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) evB :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (RingEt[schemeStack Y.left]) (RingEt[M.X])
      (inducedEtaleRingedToposMorphism (σ.vcomp f) hY hM.1) hBfl
  obtain ⟨XA, ⟨eXA⟩⟩ :=
    exists_represents_of_isFiniteLocallyFree hM.1 (P' 0 A ⊞ P' 1 A) hP'A_biprod_fl
  obtain ⟨XB, ⟨eXB⟩⟩ :=
    exists_represents_of_isFiniteLocallyFree hM.1 (P' 0 B ⊞ P' 1 B) hP'B_biprod_fl
  obtain ⟨WA, ⟨eWA⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 evA hEvA_fl
  obtain ⟨WB, ⟨eWB⟩⟩ := exists_represents_of_isFiniteLocallyFree hM.1 evB hEvB_fl
  obtain ⟨rXA, hRankXA⟩ := exists_hasRank i.left c hinc XA
  obtain ⟨rXB, hRankXB⟩ := exists_hasRank i.left c hinc XB
  obtain ⟨rWA, hRankWA⟩ := exists_hasRank i.left c hinc WA
  obtain ⟨rWB, hRankWB⟩ := exists_hasRank i.left c hinc WB
  obtain ⟨eEA⟩ := hEA
  obtain ⟨eEB⟩ := hEB
  obtain ⟨eEV⟩ := hEV
  obtain ⟨eEA'0⟩ := hEA' 0
  obtain ⟨eEA'1⟩ := hEA' 1
  obtain ⟨eEB'0⟩ := hEB' 0
  obtain ⟨eEB'1⟩ := hEB' 1
  -- Split short exact sequences on the biproducts
  let splitA : ShortComplex (ModEt[M.X]) :=
    ShortComplex.mk (biprod.inl : P' 0 A ⟶ P' 0 A ⊞ P' 1 A)
      (biprod.snd : P' 0 A ⊞ P' 1 A ⟶ P' 1 A) biprod.inl_snd
  have hSplitA : splitA.ShortExact :=
    ShortComplex.Splitting.shortExact
      ({ r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst,
         s_g := biprod.inr_snd, id := biprod.total } :
        (ShortComplex.mk (biprod.inl : P' 0 A ⟶ P' 0 A ⊞ P' 1 A)
          (biprod.snd : P' 0 A ⊞ P' 1 A ⟶ P' 1 A) biprod.inl_snd).Splitting)
  let splitB : ShortComplex (ModEt[M.X]) :=
    ShortComplex.mk (biprod.inl : P' 0 B ⟶ P' 0 B ⊞ P' 1 B)
      (biprod.snd : P' 0 B ⊞ P' 1 B ⟶ P' 1 B) biprod.inl_snd
  have hSplitB : splitB.ShortExact :=
    ShortComplex.Splitting.shortExact
      ({ r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst,
         s_g := biprod.inr_snd, id := biprod.total } :
        (ShortComplex.mk (biprod.inl : P' 0 B ⟶ P' 0 B ⊞ P' 1 B)
          (biprod.snd : P' 0 B ⊞ P' 1 B ⟶ P' 1 B) biprod.inl_snd).Splitting)
  obtain ⟨fAs, gAs, wAs, hSeqAs⟩ :=
    whitney_transport i hM.1 hM' splitA hSplitA (hPrimeFl 0).1 hP'A_biprod_fl (hPrimeFl 1).1
      (EA' 0) XA (EA' 1) eEA'0 eXA eEA'1
  obtain ⟨fBs, gBs, wBs, hSeqBs⟩ :=
    whitney_transport i hM.1 hM' splitB hSplitB (hPrimeFl 0).2 hP'B_biprod_fl (hPrimeFl 1).2
      (EB' 0) XB (EB' 1) eEB'0 eXB eEB'1
  have hwhitSplitA := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left (EA' 0))
    (stackFiniteLocallyFree_pullback i.left XA)
    (stackFiniteLocallyFree_pullback i.left (EA' 1))
    (rA' 0) rXA (rA' 1) (hRankA' 0) hRankXA (hRankA' 1) fAs gAs wAs hSeqAs
  have hwhitSplitB := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left (EB' 0))
    (stackFiniteLocallyFree_pullback i.left XB)
    (stackFiniteLocallyFree_pullback i.left (EB' 1))
    (rB' 0) rXB (rB' 1) (hRankB' 0) hRankXB (hRankB' 1) fBs gBs wBs hSeqBs
  -- Gluing short exact sequences for A and B
  let cellσ : Cell(M.X,M.X;σ.vcomp π.left,
      Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) :=
    sectionCellOfGluing π (π' 0) (ν 0) σ (σ' 0) (aCell 0) (bCell 0) (θ 0)
  obtain ⟨uGA, vGA, wGA, hGlueA⟩ :=
    gluing_shortExact π f hC hM.1 hProper hFlatFP hFibre C' π' hC' ν aCell σ cellσ
      T hT i1 i2 i3 A hAfl genA hgenA
  obtain ⟨uGB, vGB, wGB, hGlueB⟩ :=
    gluing_shortExact π f hC hM.1 hProper hFlatFP hFibre C' π' hC' ν aCell σ cellσ
      T hT i1 i2 i3 B hBfl genB hgenB
  obtain ⟨fGA, gGA, wGAw, hSeqGA⟩ :=
    whitney_transport i hM.1 hM' (ShortComplex.mk uGA vGA wGA) hGlueA
      hPAfl hP'A_biprod_fl hEvA_fl EA XA WA eEA eXA eWA
  obtain ⟨fGB, gGB, wGBw, hSeqGB⟩ :=
    whitney_transport i hM.1 hM' (ShortComplex.mk uGB vGB wGB) hGlueB
      hPBfl hP'B_biprod_fl hEvB_fl EB XB WB eEB eXB eWB
  have hwhitGlueA := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left EA)
    (stackFiniteLocallyFree_pullback i.left XA)
    (stackFiniteLocallyFree_pullback i.left WA)
    rA rXA rWA hRankA hRankXA hRankWA fGA gGA wGAw hSeqGA
  have hwhitGlueB := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left EB)
    (stackFiniteLocallyFree_pullback i.left XB)
    (stackFiniteLocallyFree_pullback i.left WB)
    rB rXB rWB hRankB hRankXB hRankWB fGB gGB wGBw hSeqGB
  -- Pulled-back resolution short exact sequence
  let φev := inducedEtaleRingedToposMorphism (σ.vcomp f) hY hM.1
  let pullEv : ModEt[schemeStack Y.left] ⥤ ModEt[M.X] :=
    Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[M.X]) φev
  have hPullEvAdd : (Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[M.X]) φev).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[schemeStack Y.left])
      (RingEt[M.X]) φev).choose
  haveI := hPullEvAdd
  let S_ev : ShortComplex (ModEt[M.X]) := S.map pullEv
  have hS_ev : S_ev.ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree (RingEt[schemeStack Y.left]) (RingEt[M.X])
      φev S hSexact hV hAfl hBfl
  obtain ⟨fPA, gPA, wPA, hSeqPA⟩ :=
    whitney_transport i hM.1 hM' S_ev hS_ev hEvV_fl hEvA_fl hEvB_fl
      EV WA WB eEV eWA eWB
  have hwhitPull := (chernOperations_whitney M' hM').2
    (stackFiniteLocallyFree_pullback i.left EV)
    (stackFiniteLocallyFree_pullback i.left WA)
    (stackFiniteLocallyFree_pullback i.left WB)
    rV rWA rWB hRankV hRankWA hRankWB fPA gPA wPA hSeqPA
  -- Total Chern series equations
  have mk_mul : ∀ {f g h : ℕ → Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)},
      (∀ k, h k = PowerSeries.coeff k (PowerSeries.mk f * PowerSeries.mk g)) →
      PowerSeries.mk h = PowerSeries.mk f * PowerSeries.mk g := by
    intro f g h hfg
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk]
    exact hfg k
  refine ⟨rA, rB, rV, rA', rB', hRankA, hRankB, hRankV, hRankA', hRankB', ?_⟩
  intro ch ct
  have hChSplitA : ∀ j m, ch XA rXA hRankXA j m =
      ch (EA' 0) (rA' 0) (hRankA' 0) j m + ch (EA' 1) (rA' 1) (hRankA' 1) j m :=
    fun j m => hwhitSplitA.2 j m
  have hChSplitB : ∀ j m, ch XB rXB hRankXB j m =
      ch (EB' 0) (rB' 0) (hRankB' 0) j m + ch (EB' 1) (rB' 1) (hRankB' 1) j m :=
    fun j m => hwhitSplitB.2 j m
  have hChGlueA : ∀ j m, ch XA rXA hRankXA j m =
      ch EA rA hRankA j m + ch WA rWA hRankWA j m :=
    fun j m => hwhitGlueA.2 j m
  have hChGlueB : ∀ j m, ch XB rXB hRankXB j m =
      ch EB rB hRankB j m + ch WB rWB hRankWB j m :=
    fun j m => hwhitGlueB.2 j m
  have hChPull : ∀ j m, ch WA rWA hRankWA j m =
      ch EV rV hRankV j m + ch WB rWB hRankWB j m :=
    fun j m => hwhitPull.2 j m
  have hCtSplitA : ct XA rXA hRankXA =
      ct (EA' 0) (rA' 0) (hRankA' 0) * ct (EA' 1) (rA' 1) (hRankA' 1) :=
    mk_mul (fun k => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      exact hwhitSplitA.1 k)
  have hCtSplitB : ct XB rXB hRankXB =
      ct (EB' 0) (rB' 0) (hRankB' 0) * ct (EB' 1) (rB' 1) (hRankB' 1) :=
    mk_mul (fun k => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      exact hwhitSplitB.1 k)
  have hCtGlueA : ct XA rXA hRankXA = ct EA rA hRankA * ct WA rWA hRankWA :=
    mk_mul (fun k => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      exact hwhitGlueA.1 k)
  have hCtGlueB : ct XB rXB hRankXB = ct EB rB hRankB * ct WB rWB hRankWB :=
    mk_mul (fun k => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      exact hwhitGlueB.1 k)
  have hCtPull : ct WA rWA hRankWA = ct EV rV hRankV * ct WB rWB hRankWB :=
    mk_mul (fun k => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      exact hwhitPull.1 k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j m
    have hxa : ch EA rA hRankA j m + ch WA rWA hRankWA j m =
        ch (EA' 0) (rA' 0) (hRankA' 0) j m + ch (EA' 1) (rA' 1) (hRankA' 1) j m :=
      (hChGlueA j m).symm.trans (hChSplitA j m)
    have hxb : ch EB rB hRankB j m + ch WB rWB hRankWB j m =
        ch (EB' 0) (rB' 0) (hRankB' 0) j m + ch (EB' 1) (rB' 1) (hRankB' 1) j m :=
      (hChGlueB j m).symm.trans (hChSplitB j m)
    have haeq : ch EA rA hRankA j m =
        ch (EA' 0) (rA' 0) (hRankA' 0) j m + ch (EA' 1) (rA' 1) (hRankA' 1) j m -
          ch WA rWA hRankWA j m := eq_sub_of_add_eq hxa
    have hbeq : ch EB rB hRankB j m =
        ch (EB' 0) (rB' 0) (hRankB' 0) j m + ch (EB' 1) (rB' 1) (hRankB' 1) j m -
          ch WB rWB hRankWB j m := eq_sub_of_add_eq hxb
    rw [haeq, hbeq, hChPull j m]
    abel
  · exact chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left EB) rB hRankB
  · intro l
    exact chernTotalSeries_isUnit M' hM'
      (stackFiniteLocallyFree_pullback i.left (EB' l)) (rB' l) (hRankB' l)
  · exact chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left EV) rV hRankV
  · have hax : ct (EA' 0) (rA' 0) (hRankA' 0) * ct (EA' 1) (rA' 1) (hRankA' 1) =
        ct EA rA hRankA * ct WA rWA hRankWA := hCtSplitA.symm.trans hCtGlueA
    have hby : ct (EB' 0) (rB' 0) (hRankB' 0) * ct (EB' 1) (rB' 1) (hRankB' 1) =
        ct EB rB hRankB * ct WB rWB hRankWB := hCtSplitB.symm.trans hCtGlueB
    have h_yv : Commute (ct WB rWB hRankWB) (ct EV rV hRankV) :=
      chernTotalSeries_commute M' hM'
        (stackFiniteLocallyFree_pullback i.left WB)
        (stackFiniteLocallyFree_pullback i.left EV) rWB rV hRankWB hRankV
    have h_vb : Commute (ct EV rV hRankV) (ct EB rB hRankB) :=
      chernTotalSeries_commute M' hM'
        (stackFiniteLocallyFree_pullback i.left EV)
        (stackFiniteLocallyFree_pullback i.left EB) rV rB hRankV hRankB
    have h_b0b1 : Commute (ct (EB' 0) (rB' 0) (hRankB' 0))
        (ct (EB' 1) (rB' 1) (hRankB' 1)) :=
      chernTotalSeries_commute M' hM'
        (stackFiniteLocallyFree_pullback i.left (EB' 0))
        (stackFiniteLocallyFree_pullback i.left (EB' 1))
        (rB' 0) (rB' 1) (hRankB' 0) (hRankB' 1)
    have h_b0a1 : Commute (ct (EB' 0) (rB' 0) (hRankB' 0))
        (ct (EA' 1) (rA' 1) (hRankA' 1)) :=
      chernTotalSeries_commute M' hM'
        (stackFiniteLocallyFree_pullback i.left (EB' 0))
        (stackFiniteLocallyFree_pullback i.left (EA' 1))
        (rB' 0) (rA' 1) (hRankB' 0) (hRankA' 1)
    exact ratio_inverse_eq_of_commute
      (R := PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup M'.X m)))
      h_yv h_vb h_b0b1 h_b0a1 hax hby hCtPull
      (chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left EB) rB hRankB)
      (chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left (EB' 0))
        (rB' 0) (hRankB' 0))
      (chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left (EB' 1))
        (rB' 1) (hRankB' 1))
      (chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left EV) rV hRankV)
      (chernTotalSeries_isUnit M' hM' (stackFiniteLocallyFree_pullback i.left WB) rWB hRankWB)

end HodgeAtoms.Stack

