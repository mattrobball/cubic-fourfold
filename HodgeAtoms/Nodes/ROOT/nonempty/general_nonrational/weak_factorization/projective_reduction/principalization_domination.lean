module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.BlowUpMap
public import Hironaka.Scheme.Modules.IdealSheafFinite
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Centers
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Monomial
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.CentersOverSupport
public import Hironaka.Resolution.Algebraic.Snc.SncInvertible
public import Hironaka.Scheme.Snc.EmptyFamily
public import Hironaka.Scheme.Snc.RelativeDimensionConstant
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination.principalization_output.principalization_sequence_chain_reconstruction
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.KrullDimension.Field
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUpSequence.Triple
import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
import Hironaka.Scheme.IdealSheaf.Order.Basic
import Hironaka.Scheme.BlowUp.Composite

public section

open AlgebraicGeometry CategoryTheory

universe u

/-! Local Prop obligations for the last-stage invariants and chain reconstruction. -/

/-- Terminal invariants supplied by a principalized Hironaka sequence on an integral separated
complex scheme. This isolates the stage-invariant argument from the construction of the
finite-center chain. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination.principalization_output.principalization_terminal_invariants"]
theorem principalization_terminal_invariants
    (T : Triple ℂ) (hXintegral : AlgebraicGeometry.IsIntegral T.X.left)
    (hXseparated : Scheme.IsSeparated T.X.left)
    (S : Scheme.BlowUpSequence T.X.left) (hS : T.IsPrincipalizedBy S) :
    AlgebraicGeometry.IsIntegral S.last ∧ Scheme.IsSeparated S.last ∧
      FiniteType (S.composite ≫ T.X.hom) ∧ Smooth (S.composite ≫ T.X.hom) := by
  classical
  have : AlgebraicGeometry.IsIntegral T.X.left := hXintegral
  have : Scheme.IsSeparated T.X.left := hXseparated
  have : FiniteType T.X.hom := T.X.prop.1
  have : IsLocallyNoetherian T.X.left := Scheme.Hom.isLocallyNoetherian_of_field T.X.hom
  have : IsProper S.composite := S.isProper_composite
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The last stage is nonempty: over the complement of `cosupp I ∪ Sing E` the
    -- principalization is an isomorphism, and the generic point lies in that complement.
    let η : T.X.left := genericPoint T.X.left
    have hfield : IsField (T.X.left.presheaf.stalk η) :=
      isField_stalk_of_closure_mem_irreducibleComponents T.X.left η
        (by simp [η, irreducibleComponents_eq_singleton])
    have hI : η ∉ T.I.support := by
      intro h
      have hle := (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_le_maximalIdeal
        (I := T.I) (x := η)).mp h
      rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield] at hle
      exact T.isNonzeroEverywhere η (le_bot_iff.mp hle)
    -- No component of an SNC boundary passes through the zero-dimensional generic stalk.
    have hE : ∀ i : T.E.ι, η ∉ (T.E.component i).support := by
      obtain ⟨n, z, hparams, c, _, _⟩ := T.isSnc.2 η
      have hn : n = 0 := by
        exact_mod_cast hparams.2.trans (ringKrullDim_eq_zero_of_isField hfield)
      subst hn
      exact fun i hi => Fin.elim0 (c ⟨i, hi⟩)
    let boundary : TopologicalSpace.Closeds T.X.left :=
      ⟨⋃ i, ((T.E.component i).support : Set T.X.left),
        isClosed_iUnion_of_finite fun i => (T.E.component i).support.isClosed⟩
    have hsub : T.E.singularLocus ≤ boundary := by
      refine iSup_le fun i => iSup_le fun j => iSup_le fun _ => inf_le_left.trans ?_
      intro x hx
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    have hopen : η ∈ (T.I.support ⊔ T.E.singularLocus).compl := by
      refine not_or.mpr ⟨hI, fun h => ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub h)
      exact hE i hi
    have : IsIso (S.composite ∣_ (T.I.support ⊔ T.E.singularLocus).compl) :=
      hS.isIso_restrict
    let e := asIso (S.composite ∣_ (T.I.support ⊔ T.E.singularLocus).compl)
    have hlast : Nonempty S.last := ⟨(e.inv ⟨η, hopen⟩).1⟩
    -- Nonemptiness of the last stage excludes a blow-up of any entire integral stage.
    suffices h : ∀ (Y : Scheme) (B : Scheme.BlowUpSequence Y), AlgebraicGeometry.IsIntegral Y →
        IsLocallyNoetherian Y → Nonempty B.last → AlgebraicGeometry.IsIntegral B.last from
      h T.X.left S hXintegral inferInstance hlast
    intro Y B
    induction B with
    | nil Y => exact fun hY _ _ => hY
    | cons Y D tail ih =>
      intro hY hNoetherian hnonempty
      have : AlgebraicGeometry.IsIntegral Y := hY
      have : IsLocallyNoetherian Y := hNoetherian
      have hD : D.support ≠ ⊤ := by
        intro htop
        have hzero : D = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.mp htop
        have hpoint : Nonempty D.blowUp := hnonempty.map tail.composite.base
        rw [hzero] at hpoint
        have : IsEmpty (⊥ : Y.IdealSheafData).blowUp :=
          Scheme.IdealSheafData.blowUp.isEmpty_bot
        exact IsEmpty.false hpoint.some
      have hstep : AlgebraicGeometry.IsIntegral D.blowUp :=
        Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
          (Scheme.BlowUpSequence.cons Y D (Scheme.BlowUpSequence.nil D.blowUp)) (fun i => by
            have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
            subst hi
            exact hD)
      exact ih hstep (Scheme.IdealSheafData.blowUp.isLocallyNoetherian D) hnonempty
  · constructor
    rw [← Limits.terminal.comp_from S.composite]
    infer_instance
  · infer_instance
  · have hseq : S.IsSmooth (T.X.left ↘ Spec (CommRingCat.of ℂ)) :=
      fun i => (hS.hasSmoothSncCenters i).1
    change Smooth (S.stageMap (Fin.last S.length) ≫ T.X.hom)
    exact IsSmooth.smooth_stageMap' hseq (Fin.last S.length)

/-- Convert Hironaka's principalizing sequence into the existing project blowup-chain record,
retaining its endpoint properties and center-support consequence. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination.principalization_output"]
theorem principalization_output
    (T : Triple ℂ) (hXintegral : AlgebraicGeometry.IsIntegral T.X.left)
    (hXseparated : Scheme.IsSeparated T.X.left) (V : T.X.left.Opens)
    (hV : ∀ U : T.X.left.affineOpens, U.1 ≤ V.1 → T.I.ideal U = ⊤)
    (S : Scheme.BlowUpSequence T.X.left) (hS : T.IsPrincipalizedBy S)
    (hcenterSupport : ∀ j : Fin S.length, ∀ z : S.stage j.castSucc,
      z ∈ (S.center j).support → S.stageMap j.castSucc z ∈ T.I.support) :
    ∃ (hprimeIntegral : AlgebraicGeometry.IsIntegral S.last)
      (hprimeSeparated : Scheme.IsSeparated S.last)
      (hprimeFinite : FiniteType (S.composite ≫ T.X.hom))
      (hprimeSmooth : Smooth (S.composite ≫ T.X.hom)),
      ∃ c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
          T.X.left S.last T.X.hom (S.composite ≫ T.X.hom)
          hXintegral hXseparated T.X.prop.1 (by
            rcases T.smoothOfRelativeDimension with ⟨n, hn⟩
            exact @SmoothOfRelativeDimension.smooth n T.X.left (Spec (CommRingCat.of ℂ))
              (T.X.left ↘ Spec (CommRingCat.of ℂ)) hn)
          hprimeIntegral hprimeSeparated hprimeFinite hprimeSmooth S.composite rfl V,
        ∀ j : Fin c.length,
          Disjoint (Set.range (c.center j).subschemeι.base)
            (Set.preimage (c.composite (Fin.castSucc j)).base
              ((T.I.support : Set T.X.left)ᶜ)) := by
  rcases principalization_terminal_invariants T hXintegral hXseparated S hS with
      ⟨hprimeIntegral, hprimeSeparated, hprimeFinite, hprimeSmooth⟩
  refine ⟨hprimeIntegral, hprimeSeparated, hprimeFinite, hprimeSmooth, ?_⟩
  rcases principalization_sequence_chain_reconstruction T V hV S hS
      hcenterSupport hprimeIntegral hprimeSeparated hprimeFinite hprimeSmooth with
    ⟨_hXintegral, c, havoid⟩
  exact ⟨c, havoid⟩

/-- The actual total inverse-image ideal on the principalized variety is Cartier, so the
universal property of Hironaka's blow-up gives the required morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination"]
theorem principalization_domination
    (X : Scheme) (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : AlgebraicGeometry.IsIntegral X) (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX) (hXsmooth : Smooth sX)
    (I : X.IdealSheafData) (hInonzero : I ≠ 0)
    (_hIqc : I.toModules.IsQuasicoherent)
    (_hIft : SheafOfModules.IsFiniteType I.toModules)
    (V : X.Opens)
    (hV : ∀ U : X.affineOpens, U.1 ≤ V.1 → I.ideal U = ⊤) :
    ∃ (Xprime : Scheme) (sXprime : Xprime ⟶ Spec (CommRingCat.of ℂ))
      (e : Xprime ⟶ X) (he : sXprime = e ≫ sX)
      (hprimeIntegral : AlgebraicGeometry.IsIntegral Xprime) (hprimeSeparated : Scheme.IsSeparated Xprime)
      (hprimeFinite : FiniteType sXprime) (hprimeSmooth : Smooth sXprime),
      ∃ c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
          X Xprime sX sXprime hXintegral hXseparated hXfinite hXsmooth
          hprimeIntegral hprimeSeparated hprimeFinite hprimeSmooth e he V,
        ∃ r : Xprime ⟶ I.blowUp,
          r ≫ I.blowUpπ = e ∧
          (I.comap e).IsEffectiveCartierIdeal ∧
          ∀ j : Fin c.length,
            Disjoint (Set.range (c.center j).subschemeι.base)
              (Set.preimage (c.composite (Fin.castSucc j)).base
                ((I.support : Set X)ᶜ)) := by
  let T : Triple ℂ :=
    ⟨AlgebraicGeometry.AlgScheme.ofHom sX hXfinite (by infer_instance),
      by
        -- Smoothness over the perfect field ℂ has constant relative dimension on integral X.
        have hIrr : IrreducibleSpace X :=
          @AlgebraicGeometry.irreducibleSpace_of_isIntegral (X := X) hXintegral
        have hPre : PreconnectedSpace X :=
          @PreirreducibleSpace.preconnectedSpace X inferInstance hIrr.toPreirreducibleSpace
        exact @AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace
          ℂ inferInstance X inferInstance sX hXsmooth hPre hXintegral.nonempty,
      I,
      by
        -- A nonzero ideal on an integral scheme has nonzero stalk at every point.
        have hIrr : IrreducibleSpace X :=
          @AlgebraicGeometry.irreducibleSpace_of_isIntegral (X := X) hXintegral
        let η : X := @genericPoint X inferInstance inferInstance hIrr
        have hηspec : IsGenericPoint η (Set.univ : Set X) :=
          @genericPoint_spec X inferInstance inferInstance hIrr
        have hnonzero : ∃ U : X.affineOpens, I.ideal U ≠ ⊥ := by
          by_contra h
          apply hInonzero
          apply Scheme.IdealSheafData.ext
          funext U
          exact not_not.mp (not_exists.mp h U)
        obtain ⟨U, hUideal⟩ := hnonzero
        obtain ⟨f, hf, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUideal
        have hU_nonempty : Set.Nonempty (U.1 : Set X) := by
          by_contra hU
          have hEmpty : (U.1 : Set X) = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
          have hEmptyOpen : U.1 = ⊥ := by
            ext x
            simp [hEmpty]
          have hSub : Subsingleton Γ(X, U) :=
            CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hEmptyOpen)
          exact hfne (Subsingleton.elim f 0)
        have hηU : η ∈ U.1 :=
          hηspec.mem_open_set_iff U.1.isOpen |>.mpr (by simpa using hU_nonempty)
        have hgerm : (X.presheaf.germ U.1 η hηU).hom f ≠ 0 := by
          intro hzero
          exact hfne ((@germ_injective_of_isIntegral (X := X) hXintegral U.1 η hηU)
            (by simpa only [map_zero] using hzero))
        have hmap :
            (I.ideal U).map (X.presheaf.germ U.1 η hηU).hom ≠ ⊥ := by
          intro hbot
          have hmem : (X.presheaf.germ U.1 η hηU).hom f ∈
              (I.ideal U).map (X.presheaf.germ U.1 η hηU).hom :=
            Ideal.mem_map_of_mem (X.presheaf.germ U.1 η hηU).hom hf
          rw [hbot] at hmem
          exact hgerm ((Submodule.mem_bot _).mp hmem)
        have hηI : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) η ≠ ⊥ := by
          rw [I.stalkIdeal_eq_map_germ U hηU]
          exact hmap
        intro x hx
        exact hηI (I.stalkIdeal_eq_bot_of_specializes
          (@genericPoint_specializes X inferInstance inferInstance hIrr x) hx),
      Scheme.DivisorFamily.empty X,
      AlgebraicGeometry.isSnc_empty_of_smooth sX⟩
  obtain ⟨libraryBP, library_hBP, _hSmooth, _hFields, _hClosed⟩ :=
    AlgebraicGeometry.exists_functorial_principalization
  have _hLibraryPrincipalization : T.IsPrincipalizedBy (libraryBP ℂ T) :=
    library_hBP ℂ T
  let BP : ∀ (k : Type 0) [Field k] [CharZero k], BlowUpSequenceFunctor (Triple k) :=
    fun k _ _ T => Hironaka.Sequence.BP T
  have hBP : ∀ (k : Type 0) [Field k] [CharZero k] (T : Triple k),
      T.IsPrincipalizedBy (BP k T) := by
    intro k _ _ T
    constructor
    · exact Hironaka.Sequence.BP_center_smooth_hasSncWith T
    · exact Hironaka.Sequence.BP_isIdealOfSncDivisor T
    · exact Hironaka.Sequence.BP_isIso_restrict T
  have hE : IsEmpty T.E.ι := by
    change IsEmpty (Scheme.DivisorFamily.empty X).ι
    exact inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨hprimeIntegral, hprimeSeparated, hprimeFinite,
      hprimeSmooth, c, havoid⟩ :=
    principalization_output T hXintegral hXseparated V hV (BP ℂ T) (hBP ℂ T)
      (fun j z hz =>
        Hironaka.Resolution.stageMap_mem_support_of_mem_center_BP T hE j hz)
  let J := T.I.comap (BP ℂ T).composite
  have hSnc : J.IsIdealOfSncDivisor :=
    (hBP ℂ T).isIdealOfSncDivisor
  have hcartierInvertible : J.IsInvertible :=
    @AlgebraicGeometry.Scheme.IdealSheafData.IsIdealOfSncDivisor.isInvertible
      (BP ℂ T).last ℂ inferInstance ((BP ℂ T).composite ≫ T.X.hom)
      hprimeSmooth J hSnc
  have hcartier : J.IsEffectiveCartierIdeal :=
    J.isEffectiveCartier_iff_isInvertible.mpr hcartierInvertible
  let Xprime := (BP ℂ T).last
  let sXprime := (BP ℂ T).composite ≫ sX
  let e := (BP ℂ T).composite
  have he : sXprime = e ≫ sX := rfl
  let hinv : (I.comap e).IsInvertible :=
    (I.comap e).isEffectiveCartier_iff_isInvertible.mp hcartier
  refine ⟨Xprime, sXprime, e, he, hprimeIntegral, hprimeSeparated, hprimeFinite,
    hprimeSmooth, c, ?_⟩
  refine ⟨Scheme.IdealSheafData.blowUp.lift I e hinv, ?_, hcartier, havoid⟩
  exact Scheme.IdealSheafData.blowUp.lift_π I e hinv
