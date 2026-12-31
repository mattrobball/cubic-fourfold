module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseBlowUp
public import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctor
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_inherits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.isomorphism_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular
public import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedRegWindow
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Collapse
public import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransport
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic
import Hironaka.Scheme.BlowUp.Composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.generic_point_off_center
import Mathlib.Analysis.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- The canonical blowup of a complete nonsingular integral complex variety along a smooth proper
closed center is integral, separated, of finite type, proper and smooth over `ℂ`, projective over
the base, and is an isomorphism away from the center. Its dense complement gives the partial
isomorphism representing the blowup's birational rational map. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.canonical_blowup_data"]
theorem canonical_blowup_data
    (Y : Scheme) [Y.Over (Spec (CommRingCat.of ℂ))]
    [AlgebraicGeometry.IsIntegral Y] [ConnectedSpace Y]
    [IsProper (Y ↘ Spec (CommRingCat.of ℂ))]
    [Smooth (Y ↘ Spec (CommRingCat.of ℂ))]
    [NoetherianSpace Y]
    (I : Y.IdealSheafData)
    [Smooth (I.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
    (hI : I ≠ ⊥) :
    AlgebraicGeometry.IsIntegral I.blowUp ∧
      IsSeparated (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      FiniteType (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsProper (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      Smooth (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsGrothendieckProjective I.blowUpπ ∧
      IsIso (I.blowUpπ ∣_ I.support.compl) ∧
      ∃ ψ : I.blowUp.PartialIso Y,
        ψ.IsOver (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ))
          (Y ↘ Spec (CommRingCat.of ℂ)) ∧
        ψ.toRationalMap = I.blowUpπ.toRationalMap ∧
        I.blowUpπ ⁻¹ᵁ I.support.compl ≤ ψ.source ∧
        ψ.target.ι ''ᵁ
          (ψ.iso.hom ''ᵁ (ψ.source.ι ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ I.support.compl))) =
            I.support.compl ∧
        I.support.compl ≤ ψ.symm.source ∧
        ψ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ))
          (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := by
  classical
  have hcenter : ¬ IsIso I.subschemeι := by
    intro hiso
    have hbot : I.subschemeι.ker = ⊥ :=
      @Scheme.Hom.ker_eq_bot_of_isIso I.subscheme Y I.subschemeι hiso
    rw [I.ker_subschemeι] at hbot
    exact hI hbot
  have hln : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of ℂ))
  have hP : IsGrothendieckProjective I.blowUpπ :=
    Scheme.IdealSheafData.isProjective_blowUpπ I
  let := hP
  have hR : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  let := hR
  have hProperπ : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  let := hProperπ
  have hSmoothπ : Smooth (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' (Y ↘ Spec (CommRingCat.of ℂ)) I
  let := hSmoothπ
  have hBI : AlgebraicGeometry.IsIntegral I.blowUp :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
      Y (Y ↘ Spec (CommRingCat.of ℂ)) I hcenter
  let := hBI
  have hBS : IsSeparated (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  let := hBS
  have hBFT : FiniteType (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  let := hBFT
  have hBP : IsProper (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  let := hBP
  have hBSm : Smooth (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  let := hBSm
  let hOver : OverClass I.blowUp (Spec (CommRingCat.of ℂ)) :=
    ⟨I.blowUpπ ≫ (Y ↘ Spec (CommRingCat.of ℂ))⟩
  have hHom : HomIsOver I.blowUpπ (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩
  let := hHom
  have hU : (I.support.compl : Set Y).Nonempty := by
    by_contra h
    have htop : I.support = ⊤ := by
      simpa using (Set.not_nonempty_iff_eq_empty.mp h)
    exact hI (Scheme.IdealSheafData.support_eq_top_iff.mp htop)
  have hUd : Dense (I.support.compl : Set Y) := I.support.compl.2.dense hU
  have hVd : Dense ((I.blowUpπ ⁻¹ᵁ I.support.compl) : Set I.blowUp) := by
    have hVne : ((I.blowUpπ ⁻¹ᵁ I.support.compl) : Set I.blowUp).Nonempty := by
      obtain ⟨y, hy⟩ := hU
      obtain ⟨x, _⟩ := (I.blowUpπ ∣_ I.support.compl).surjective ⟨y, hy⟩
      exact ⟨x.1, x.2⟩
    exact (I.blowUpπ ⁻¹ᵁ I.support.compl).2.dense hVne
  let ψ : I.blowUp.PartialIso Y :=
    { source := I.blowUpπ ⁻¹ᵁ I.support.compl
      dense_source := hVd
      target := I.support.compl
      dense_target := hUd
      iso := asIso (I.blowUpπ ∣_ I.support.compl) }
  have hψ : ψ.IsOver (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ))
      (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change (I.blowUpπ ∣_ I.support.compl) ≫ (Scheme.Opens.ι I.support.compl) ≫
      (Y ↘ Spec (CommRingCat.of ℂ)) = _
    rw [morphismRestrict_ι_assoc, HomIsOver.comp_over]
  have hρeq : ψ.toRationalMap = I.blowUpπ.toRationalMap := by
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    refine ⟨I.blowUpπ ⁻¹ᵁ I.support.compl, hVd, le_rfl, le_top, ?_⟩
    simp [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap, ψ,
      Scheme.Hom.toPartialMap, morphismRestrict_ι]
  have hψinv : ψ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ))
      (I.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) := hψ.symm
  have himg : ψ.target.ι ''ᵁ
      (ψ.iso.hom ''ᵁ (ψ.source.ι ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ I.support.compl))) =
        I.support.compl := by
    change (Scheme.Opens.ι I.support.compl) ''ᵁ
      ((I.blowUpπ ∣_ I.support.compl) ''ᵁ
        ((I.blowUpπ ⁻¹ᵁ I.support.compl).ι ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ I.support.compl))) =
          I.support.compl
    simp [Scheme.Hom.opensRange_of_isIso]
  exact ⟨hBI, hBS, hBFT, hBP, hBSm, hP, hR, ψ, hψ, hρeq, le_rfl, himg, le_rfl, hψinv⟩

/-- A nonempty smooth blowup center can be blown up one connected component at a time: there is a
blowup sequence of complete nonsingular varieties whose `j`-th center is the scheme-theoretic
preimage of the `j`-th connected component, mapped isomorphically onto it, avoiding the preimage of
any open set the center misses, and whose composite is a blowup along the whole center. Every blowup of the center inherits the
projectivity, smoothness, properness and birational behavior of the canonical blowup, and these
properties transport across isomorphisms of the base and source. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps"]
theorem blowup_steps
    (Y : Scheme) [Y.Over (Spec (CommRingCat.of ℂ))]
    [AlgebraicGeometry.IsIntegral Y] [ConnectedSpace Y]
    [IsProper (Y ↘ Spec (CommRingCat.of ℂ))]
    [Smooth (Y ↘ Spec (CommRingCat.of ℂ))]
    (I : Y.IdealSheafData)
    [Smooth (I.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
    (hI : I ≠ ⊥) :
    (∀ {W : Scheme} [W.Over (Spec (CommRingCat.of ℂ))]
        (g : W ⟶ Y) [g.IsOver (Spec (CommRingCat.of ℂ))],
        IsBlowUp I g →
        AlgebraicGeometry.IsIntegral W ∧ W.IsSeparated ∧
        IsSeparated (W ↘ Spec (CommRingCat.of ℂ)) ∧
        FiniteType (W ↘ Spec (CommRingCat.of ℂ)) ∧
        IsProper (W ↘ Spec (CommRingCat.of ℂ)) ∧
        Smooth (W ↘ Spec (CommRingCat.of ℂ)) ∧
        IsGrothendieckProjective g ∧
        IsIso (g ∣_ I.support.compl) ∧
        g.toRationalMap.IsOver (W ↘ Spec (CommRingCat.of ℂ)) (Y ↘ Spec (CommRingCat.of ℂ)) ∧
        ∃ ρ : W.PartialIso Y,
          ρ.IsOver (W ↘ Spec (CommRingCat.of ℂ))
            (Y ↘ Spec (CommRingCat.of ℂ)) ∧
          ρ.toRationalMap = g.toRationalMap ∧
          ρ.source = g ⁻¹ᵁ I.support.compl ∧
          ρ.target = I.support.compl ∧
          ρ.target.ι ''ᵁ
            (ρ.iso.hom ''ᵁ (ρ.source.ι ⁻¹ᵁ (g ⁻¹ᵁ I.support.compl))) =
              I.support.compl ∧
          ρ.symm.IsOver (Y ↘ Spec (CommRingCat.of ℂ))
            (W ↘ Spec (CommRingCat.of ℂ)) ∧
          ρ.symm.toRationalMap.IsOver (Y ↘ Spec (CommRingCat.of ℂ)) (W ↘ Spec (CommRingCat.of ℂ)) ∧
          ρ.symm.source = I.support.compl ∧
          ρ.symm.target = g ⁻¹ᵁ I.support.compl) ∧
      (I = ⊤ → IsIso
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup Y I).2.1) ∧
      (I ≠ ⊤ → ∃ (S : Scheme.BlowUpSequence Y) (Zc : Fin S.length → Y.IdealSheafData),
        0 < S.length ∧
        (∀ x ∈ (I.support : Set Y), ∃ j, x ∈ ((Zc j).support : Set Y)) ∧
        (∀ j, ∀ x ∈ ((Zc j).support : Set Y),
          ((Zc j).support : Set Y) = connectedComponentIn (I.support : Set Y) x) ∧
        Pairwise (fun i j => Disjoint ((Zc i).support : Set Y) ((Zc j).support : Set Y)) ∧
        ∏ j, Zc j = I ∧
        (∀ j, IsClosedImmersion (Zc j).subschemeι ∧
          AlgebraicGeometry.IsIntegral (Zc j).subscheme ∧
          IsSeparated ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          FiniteType ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          Smooth ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          IrreducibleSpace (Zc j).subscheme) ∧
        (∀ i : Fin (S.length + 1),
          AlgebraicGeometry.IsIntegral (S.stage i) ∧
          IsSeparated (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          FiniteType (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          IsProper (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
          Smooth (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
        (∀ j, IsBlowUp (S.center j) (S.step j) ∧
          IsGrothendieckProjective (S.step j)) ∧
        (∀ j, S.center j = (Zc j).comap (S.stageMap j.castSucc)) ∧
        (∀ j, IsIso (Limits.pullback.snd (S.stageMap j.castSucc) (Zc j).subschemeι)) ∧
        (∀ j, Smooth ((S.center j).subschemeι ≫ S.stageMap j.castSucc ≫
            Y ↘ Spec (CommRingCat.of ℂ)) ∧
          AlgebraicGeometry.IsIntegral (S.center j).subscheme ∧
          IrreducibleSpace (S.center j).subscheme ∧ S.center j ≠ ⊥) ∧
        IsBlowUp I S.composite ∧
        (∀ O : Y.Opens, Disjoint (I.support : Set Y) (O : Set Y) →
          ∀ j, Disjoint ((S.center j).support : Set (S.stage j.castSucc))
            ((S.stageMap j.castSucc ⁻¹ᵁ O : (S.stage j.castSucc).Opens) :
              Set (S.stage j.castSucc)))) ∧
      (∀ {W W' Y' : Scheme}
          [W.Over (Spec (CommRingCat.of ℂ))]
          [W'.Over (Spec (CommRingCat.of ℂ))]
          [Y'.Over (Spec (CommRingCat.of ℂ))]
          (g : W ⟶ Y) [g.IsOver (Spec (CommRingCat.of ℂ))],
          IsBlowUp I g →
          ∀
          (α : Y ≅ Y')
          [α.hom.IsOver (Spec (CommRingCat.of ℂ))]
          (β : W' ≅ W)
          [β.hom.IsOver (Spec (CommRingCat.of ℂ))],
          ∃ e : W' ≅ ((I.subschemeι).ker.comap α.inv).blowUp,
            e.hom ≫ ((I.subschemeι).ker.comap α.inv).blowUpπ =
              β.hom ≫ g ≫ α.hom) := by
  have : NoetherianSpace Y :=
    Hironaka.Resolution.noetherianSpace_of_field (Y ↘ Spec (CommRingCat.of ℂ))
  refine ⟨?_, ?_⟩
  · intro W _ g _ hg
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_inherits
      I hI g hg (canonical_blowup_data Y I hI)
  · refine ⟨?_, ?_⟩
    · intro htop
      rw [htop]
      change IsIso ((⊤ : Y.IdealSheafData).blowUpπ)
      exact Scheme.IdealSheafData.blowUp.isIso_π_top
    · refine ⟨?_, ?_⟩
      · intro htop
        classical
        -- The center's irreducible components, each smooth and integral.
        have hcenter : ¬ IsIso I.subschemeι := by
          intro hiso
          have hbot : I.subschemeι.ker = ⊥ :=
            @Scheme.Hom.ker_eq_bot_of_isIso I.subscheme Y I.subschemeι hiso
          rw [I.ker_subschemeι] at hbot
          exact hI hbot
        have hln : IsLocallyNoetherian Y :=
          LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of ℂ))
        have hreg : AlgebraicGeometry.IsRegular I.subscheme :=
          ⟨fun x => (smooth_over_field_regular ℂ I.subscheme
            (I.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))).2 x⟩
        -- Abstractly denote the componentwise sequence; do not unfold it from here on.
        let c : ℕ := Fintype.card I.componentFamily.ι
        have hlen : I.componentwiseSeq.length = c :=
          Scheme.BlowUpSequence.length_ofCenters c I.componentFamily.nth
        let Zc : Fin I.componentwiseSeq.length → Y.IdealSheafData :=
          fun j => I.componentFamily.nth (Fin.cast hlen j)
        have hZc : ∀ j, Zc j = I.componentFamily.nth (Fin.cast hlen j) := fun j => rfl
        have hcmp : ∀ j, Zc j =
            I.componentFamily.component
              (monoEquivOfFin I.componentFamily.ι rfl (Fin.cast hlen j)) := fun j => by
          rw [hZc j]
          exact Scheme.DivisorFamily.nth_eq _ _
        have hReg_c : ∀ j, AlgebraicGeometry.IsRegular (Zc j).subscheme := fun j => by
          rw [hcmp j]
          exact Hironaka.Sequence.isRegular_subscheme_componentFamily I hreg _
        have hIr_c : ∀ j, IrreducibleSpace (Zc j).subscheme := fun j => by
          rw [hcmp j]
          exact Hironaka.Sequence.irreducibleSpace_subscheme_componentFamily I _
        have hCl_c : ∀ j, IsClosedImmersion (Zc j).subschemeι := fun j => inferInstance
        have hSm_c : ∀ j, Smooth ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) := fun j => by
          rw [Scheme.smooth_iff_isRegular
            ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
          exact hReg_c j
        have hInt_c : ∀ j, AlgebraicGeometry.IsIntegral (Zc j).subscheme := fun j => by
          have hred : AlgebraicGeometry.IsReduced (Zc j).subscheme :=
            Hironaka.Resolution.isReduced_subscheme_vanishingIdeal _
          let := hred
          let := hIr_c j
          exact isIntegral_of_irreducibleSpace_of_isReduced (Zc j).subscheme
        have hprodc : ∏ j, Zc j = I :=
          (Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl).trans
            ((Scheme.DivisorFamily.prod_orderedComponent _).trans
              (Hironaka.Sequence.prod_componentFamily_eq I hreg))
        have hle : ∀ j, I ≤ Zc j := fun j => by
          conv_lhs => rw [← hprodc]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => Zc j) (Finset.mem_univ j)]
          exact Scheme.IdealSheafData.mul_le_self_left _ _
        have hsub : ∀ j, ((Zc j).support : Set Y) ⊆ (I.support : Set Y) :=
          fun j => Scheme.IdealSheafData.support_antitone (hle j)
        have hcover : ∀ x ∈ (I.support : Set Y),
            ∃ j, x ∈ ((Zc j).support : Set Y) := fun x hx => by
          have hxI : x ∈ (∏ j, Zc j).support := by rw [hprodc]; exact hx
          obtain ⟨j, _, hj⟩ := (Hironaka.Sequence.mem_support_finset_prod_iff Finset.univ
            (fun j => Zc j) x).mp hxI
          exact ⟨j, hj⟩
        have hdisj : Pairwise fun a b : Fin I.componentwiseSeq.length =>
            Disjoint ((Zc a).support : Set Y) ((Zc b).support : Set Y) := by
          intro a b hab
          rw [hcmp a, hcmp b]
          have hd := Hironaka.Sequence.pairwise_disjoint_support_componentFamily I hreg
            (fun h => hab ((finCongr hlen).injective ((monoEquivOfFin _ rfl).injective h)))
          simp only [disjoint_iff, ← SetLike.coe_set_eq, Closeds.coe_inf, Closeds.coe_bot] at hd
          exact Set.disjoint_iff_inter_eq_empty.mpr hd
        have hcomp : ∀ j, ∀ x ∈ ((Zc j).support : Set Y),
            ((Zc j).support : Set Y) =
              connectedComponentIn (I.support : Set Y) x := by
          intro j x hx
          have hxT : x ∈ (I.support : Set Y) := hsub j hx
          have hCclosed : IsClosed ((Zc j).support : Set Y) := (Zc j).support.isClosed
          have hCpre : _root_.IsPreconnected ((Zc j).support : Set Y) := by
            set η := (monoEquivOfFin I.componentFamily.ι rfl (Fin.cast hlen j)).1
            have hCeq : ((Zc j).support : Set Y) = closure {η} := by
              ext y
              rw [hcmp j, SetLike.mem_coe,
                Hironaka.Sequence.mem_support_componentFamily_iff,
                specializes_iff_mem_closure]
            rw [hCeq]
            exact isIrreducible_singleton.closure.isConnected.isPreconnected
          have hSclosed : IsClosed
              (Subtype.val ⁻¹' ((Zc j).support : Set Y) : Set (↥(I.support : Set Y))) :=
            hCclosed.preimage continuous_subtypeVal
          have hSclopen : IsClopen
              (Subtype.val ⁻¹' ((Zc j).support : Set Y) : Set (↥(I.support : Set Y))) := by
            have hothers : IsClosed (⋃ k ∈ Finset.univ \ {j}, ((Zc k).support : Set Y)) :=
              isClosed_biUnion_finset fun k _ => (Zc k).support.isClosed
            have heq : (Subtype.val ⁻¹' ((Zc j).support : Set Y) : Set (↥(I.support : Set Y))) =
                (Subtype.val ⁻¹'
                  (⋃ k ∈ Finset.univ \ {j}, ((Zc k).support : Set Y)))ᶜ := by
              ext ⟨y, hy⟩
              simp only [Set.mem_preimage, Set.mem_compl_iff]
              constructor
              · intro hyC hyO
                obtain ⟨k, hkS, hyk⟩ := Set.mem_iUnion₂.mp hyO
                have hkj : k ≠ j := by
                  have hkA := (Finset.mem_sdiff.mp hkS).2
                  simpa using hkA
                exact (Set.disjoint_left.mp (hdisj hkj)) hyk hyC
              · intro hyO
                obtain ⟨l, hl⟩ := hcover y hy
                by_cases hlj : l = j
                · rwa [hlj] at hl
                · exact (hyO (Set.mem_iUnion₂.mpr
                    ⟨l, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_univ l, by simpa using hlj⟩, hl⟩)).elim
            exact ⟨hSclosed,
              heq ▸ (hothers.preimage continuous_subtypeVal).isOpen_compl⟩
          refine subset_antisymm
            (IsPreconnected.subset_connectedComponentIn hCpre hx (hsub j)) ?_
          rw [connectedComponentIn_eq_image hxT]
          rintro _ ⟨z, hz, rfl⟩
          exact IsClopen.connectedComponent_subset hSclopen hx hz
        -- A blowup transports along an isomorphism of the source.
        have htransport_src : ∀ {Z : Scheme.{0}} {B : Scheme.{0}} {W : Scheme.{0}}
            {K : Z.IdealSheafData} {π : B ⟶ Z}
            (e : W ≅ B), IsBlowUp K π → IsBlowUp K (e.hom ≫ π) := by
          intro Z B W K π e hπ
          refine ⟨?_, ?_⟩
          · rw [Scheme.IdealSheafData.comap_comp]
            exact @Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion _ _ e.hom
              (IsOpenImmersion.of_isIso e.hom) (K.comap π) hπ.admissible
          · intro A g hg
            obtain ⟨δ, hδ, hδuniq⟩ := hπ.existsUnique_lift g hg
            refine ⟨δ ≫ e.inv, ?_, ?_⟩
            · calc
                δ ≫ e.inv ≫ e.hom ≫ π = δ ≫ π := by simp
                _ = g := hδ
            · intro δ' hδ'
              have hδ'π : (δ' ≫ e.hom) ≫ π = g := by
                calc
                  (δ' ≫ e.hom) ≫ π = δ' ≫ (e.hom ≫ π) := Category.assoc _ _ _
                  _ = g := hδ'
              have heq : δ' ≫ e.hom = δ := hδuniq _ hδ'π
              calc
                δ' = δ' ≫ e.hom ≫ e.inv := by simp
                _ = δ ≫ e.inv := congrArg (fun φ => φ ≫ e.inv) heq
        have hstep : ∀ {U : Scheme.{0}} (S : Scheme.BlowUpSequence U) (j : Fin S.length),
            IsBlowUp (S.center j) (S.step j) := by
          intro U S j
          induction S with
          | nil U => exact j.elim0
          | cons U D rest ih =>
            rcases j with ⟨_ | j, hj⟩
            · change IsBlowUp D
                ((asIso (eqToHom (stage_zero rest))).hom ≫ D.blowUpπ)
              exact htransport_src (asIso (eqToHom (stage_zero rest)))
                (Scheme.IdealSheafData.blowUp.isBlowUp D)
            · exact ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have hLoc : ∀ {U : Scheme.{0}} (S : Scheme.BlowUpSequence U),
            IsLocallyNoetherian U → ∀ i, IsLocallyNoetherian (S.stage i) := by
          intro U S hU i
          induction S with
          | nil U => exact hU
          | cons U D rest ih =>
            rcases i with ⟨_ | j, hj⟩
            · exact hU
            · exact ih (Scheme.IdealSheafData.blowUp.isLocallyNoetherian D) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        -- Projectivity of every step follows from the blowup property and stage local-Noetherianity.
        have hstep_proj : ∀ (j : Fin I.componentwiseSeq.length),
            IsGrothendieckProjective (I.componentwiseSeq.step j) := by
          intro j
          obtain ⟨e, he, _⟩ := (hstep I.componentwiseSeq j).exists_iso
            (Scheme.IdealSheafData.blowUp.isBlowUp (I.componentwiseSeq.center j))
          rw [← he]
          have := hLoc I.componentwiseSeq hln j.castSucc
          have hP : IsGrothendieckProjective (I.componentwiseSeq.center j).blowUpπ :=
            Scheme.IdealSheafData.isProjective_blowUpπ _
          let := hP
          exact IsGrothendieckProjective.isIso_comp e.hom
            (I.componentwiseSeq.center j).blowUpπ
        -- The centers are the comaps of the components.
        have hcenterEq : ∀ (j : Fin I.componentwiseSeq.length),
            I.componentwiseSeq.center j =
              (Zc j).comap (I.componentwiseSeq.stageMap j.castSucc) := by
          intro j
          exact Scheme.BlowUpSequence.center_ofCenters c I.componentFamily.nth j
        have hdisjC : Pairwise fun a b : Fin c =>
            Disjoint (I.componentFamily.nth a).support (I.componentFamily.nth b).support := by
          intro a b hab
          rw [Scheme.DivisorFamily.nth_eq, Scheme.DivisorFamily.nth_eq]
          exact Hironaka.Sequence.pairwise_disjoint_support_componentFamily I hreg
            (fun h => hab ((monoEquivOfFin _ rfl).injective h))
        have hsubIso : ∀ (j : Fin I.componentwiseSeq.length),
            IsIso (Scheme.IdealSheafData.subschemeMap
              ((Zc j).comap (I.componentwiseSeq.stageMap j.castSucc)) (Zc j)
              (I.componentwiseSeq.stageMap j.castSucc)
              (Scheme.IdealSheafData.le_map_comap _ _)) := by
          intro j
          exact Hironaka.Sequence.isIso_subschemeMap_center_ofCenters
            I.componentFamily.nth hdisjC j
        -- Each center is smooth: its structure to the constants factors through the
        -- isomorphism onto the corresponding component.
        have hcsmooth : ∀ (j : Fin I.componentwiseSeq.length),
            Smooth ((I.componentwiseSeq.center j).subschemeι ≫
              I.componentwiseSeq.stageMap j.castSucc ≫ Y ↘ Spec (CommRingCat.of ℂ)) := by
          intro j
          rw [hcenterEq j]
          let := hsubIso j
          let := hSm_c j
          have hpb := isPullback_subschemeι_comap (Zc j)
            (I.componentwiseSeq.stageMap j.castSucc)
          rw [← Category.assoc, hpb.w, Category.assoc]
          infer_instance
        have hSmS : I.componentwiseSeq.IsSmooth (Y ↘ Spec (CommRingCat.of ℂ)) :=
          hcsmooth
        have hsmStage : ∀ i : Fin (I.componentwiseSeq.length + 1),
            Smooth (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) :=
          fun i => AlgebraicGeometry.IsSmooth.smooth_stageMap' hSmS i
        -- Every stage is integral: integrate the blowup along each step.
        have hInt : ∀ {U : Scheme.{0}} (S : Scheme.BlowUpSequence U)
            (f : U ⟶ Spec (CommRingCat.of ℂ))
            (hInt0 : AlgebraicGeometry.IsIntegral U) (hCon : ConnectedSpace U)
            (hSm : Smooth f) (hProp : IsProper f) (hLocU : IsLocallyNoetherian U)
            (hS : S.IsSmooth f) (hN : ∀ j : Fin S.length, S.center j ≠ ⊥)
            (i : Fin (S.length + 1)), AlgebraicGeometry.IsIntegral (S.stage i) := by
          intro U S f hInt0 hCon hSm hProp hLocU hS hN i
          let := hInt0
          let := hCon
          let := hSm
          let := hProp
          induction S with
          | nil U => exact hInt0
          | cons U D rest ih =>
            rcases i with ⟨_ | j, hi⟩
            · exact hInt0
            · obtain ⟨hDsm, htail⟩ := (isSmooth_cons_iff f D rest).mp hS
              let := hDsm
              have hSpi : Smooth (D.blowUpπ ≫ f) :=
                AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' f D
              have hDne : ¬ IsIso D.subschemeι := by
                intro hiso
                have hbot : D.subschemeι.ker = ⊥ :=
                  @Scheme.Hom.ker_eq_bot_of_isIso D.subscheme U D.subschemeι hiso
                rw [D.ker_subschemeι] at hbot
                exact hN ⟨0, Nat.succ_pos _⟩ hbot
              have hDBi : AlgebraicGeometry.IsIntegral D.blowUp :=
                HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral U f D hDne
              let := hDBi
              let := hLocU
              have hPrπ : IsProper D.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π D
              let := hPrπ
              have hPrc : IsProper (D.blowUpπ ≫ f) := inferInstance
              exact ih (D.blowUpπ ≫ f) hDBi (inferInstance) hSpi hPrc
                (Scheme.IdealSheafData.blowUp.isLocallyNoetherian D) htail
                (fun j' => hN (Fin.succ j')) ⟨j, Nat.lt_of_succ_lt_succ hi⟩
        -- Centers are nontrivial: their support cannot cover the stage.
        have hgenOff : genericPoint Y ∉ I.supportSet :=
          (HodgeAtoms.generic_point_off_center Y (Y ↘ Spec (CommRingCat.of ℂ)) I hcenter).1
        have hptLast : ∃ y : I.componentwiseSeq.last,
            I.componentwiseSeq.composite y = genericPoint Y := by
          obtain ⟨e, he⟩ := Hironaka.Sequence.exists_iso_last_componentwiseSeq I hreg
          have hηW : genericPoint Y ∈ (I.support.compl : Y.Opens) := by
            change genericPoint Y ∉ I.supportSet
            exact hgenOff
          let W' : Y.Opens := I.support.compl
          let Bopen : I.blowUp.Opens := I.blowUpπ ⁻¹ᵁ W'
          let f' : (Bopen : Scheme) ⟶ (W' : Scheme) := I.blowUpπ ∣_ W'
          have hIso : IsIso f' := by
            dsimp [f', Bopen, W']
            exact Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
          let e' := asIso f'
          obtain ⟨x, hx⟩ :
              ∃ x : I.blowUp, I.blowUpπ x = genericPoint Y := by
            refine ⟨(e'.inv ⟨genericPoint Y, hηW⟩).1, ?_⟩
            have h2 : f' (e'.inv ⟨genericPoint Y, hηW⟩) = ⟨genericPoint Y, hηW⟩ :=
              congrArg (fun φ : (W' : Scheme) ⟶ (W' : Scheme) =>
                φ ⟨genericPoint Y, hηW⟩) e'.inv_hom_id
            have h3 := congrArg Subtype.val h2
            rwa [morphismRestrict_base_coe] at h3
          refine ⟨e.inv x, ?_⟩
          calc I.componentwiseSeq.composite (e.inv x)
              = (e.hom ≫ I.blowUpπ) (e.inv x) :=
                congrArg (fun φ => φ (e.inv x)) he.symm
            _ = genericPoint Y := by
              have hpi : (e.inv ≫ e.hom) x = x := by rw [e.inv_hom_id]; rfl
              have hfx : e.hom (e.inv x) = x := hpi
              show I.blowUpπ (e.hom (e.inv x)) = genericPoint Y
              rw [hfx, hx]
        have hN : ∀ j : Fin I.componentwiseSeq.length, I.componentwiseSeq.center j ≠ ⊥ := by
          intro j hbot
          obtain ⟨y, hy⟩ := hptLast
          let yj := I.componentwiseSeq.stageMapBetween (Fin.last _) j.castSucc
            (Fin.le_last _) y
          have hfact : I.componentwiseSeq.stageMapBetween (Fin.last _) j.castSucc
              (Fin.le_last _) ≫ I.componentwiseSeq.stageMap j.castSucc =
            I.componentwiseSeq.stageMap (Fin.last _) :=
            stageMapBetween_comp_stageMap _ (Fin.le_last _)
          have hyj : I.componentwiseSeq.stageMap j.castSucc yj = genericPoint Y := by
            have hfy : ((I.componentwiseSeq.stageMapBetween (Fin.last _) j.castSucc
                (Fin.le_last _)) ≫ I.componentwiseSeq.stageMap j.castSucc) y =
              I.componentwiseSeq.composite y :=
              congrArg (fun φ => φ y) hfact
            have hfy2 : ((I.componentwiseSeq.stageMapBetween (Fin.last _) j.castSucc
                (Fin.le_last _)) ≫ I.componentwiseSeq.stageMap j.castSucc) y =
              I.componentwiseSeq.stageMap j.castSucc yj :=
              rfl
            rw [hfy2] at hfy
            rw [hy] at hfy
            exact hfy
          have hredJ : AlgebraicGeometry.IsReduced (I.componentwiseSeq.stage j.castSucc) :=
            Scheme.Hom.isReduced_of_smooth
              (I.componentwiseSeq.stageMap j.castSucc ≫ Y ↘ Spec (CommRingCat.of ℂ))
          let := hredJ
          have htop : (I.componentwiseSeq.center j).support = ⊤ :=
            Scheme.IdealSheafData.support_eq_top_iff.mpr hbot
          have hmem : yj ∈ ((I.componentwiseSeq.center j).support :
              Set (I.componentwiseSeq.stage j.castSucc)) := by
            rw [htop]
            simpa using (Set.mem_univ yj)
          rw [hcenterEq j] at hmem
          have hmemZ : I.componentwiseSeq.stageMap j.castSucc yj ∈
              ((Zc j).support : Set Y) :=
            (mem_support_comap_iff_apply _ _ _).mp hmem
          rw [hyj] at hmemZ
          exact hgenOff (hsub j hmemZ)
        -- Regularity data of the stages.
        have hStageInt : ∀ i : Fin (I.componentwiseSeq.length + 1),
            AlgebraicGeometry.IsIntegral (I.componentwiseSeq.stage i) :=
          fun i => hInt I.componentwiseSeq (Y ↘ Spec (CommRingCat.of ℂ))
            (inferInstance) (inferInstance)
            (inferInstance) (inferInstance) hln hSmS hN i
        have hStageProper : ∀ i : Fin (I.componentwiseSeq.length + 1),
            IsProper (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) :=
          fun i => by
            have hsm : IsProper (I.componentwiseSeq.stageMap i) :=
              AlgebraicGeometry.isProper_stageMap I.componentwiseSeq i
            let := hsm
            exact inferInstance
        -- Integrality and irreducibility of the centers' subschemes.
        have hcint : ∀ j : Fin I.componentwiseSeq.length,
            AlgebraicGeometry.IsIntegral (I.componentwiseSeq.center j).subscheme := fun j => by
          rw [hcenterEq j]
          let := hInt_c j
          exact IsIntegral.of_isIso
            (asIso (Scheme.IdealSheafData.subschemeMap
              ((Zc j).comap (I.componentwiseSeq.stageMap j.castSucc)) (Zc j)
              (I.componentwiseSeq.stageMap j.castSucc)
              (Scheme.IdealSheafData.le_map_comap _ _))).inv
        have hirrN : ∀ j : Fin c, IrreducibleSpace (I.componentFamily.nth j).subscheme := by
          intro j
          rw [Scheme.DivisorFamily.nth_eq]
          exact Hironaka.Sequence.irreducibleSpace_subscheme_componentFamily I _
        have hcirr : ∀ j : Fin I.componentwiseSeq.length,
            IrreducibleSpace (I.componentwiseSeq.center j).subscheme := fun j =>
          Hironaka.Sequence.irreducibleSpace_center_ofCenters
            I.componentFamily.nth hdisjC hirrN j
        have hSblow : IsBlowUp I I.componentwiseSeq.composite :=
          Hironaka.Sequence.isBlowUp_composite_componentwiseSeq I hreg
        have hO : ∀ (O : Y.Opens), Disjoint (I.support : Set Y) ((O : Set Y)) →
            ∀ j : Fin I.componentwiseSeq.length,
            Disjoint ((I.componentwiseSeq.center j).support :
              Set (I.componentwiseSeq.stage j.castSucc))
              ((I.componentwiseSeq.stageMap j.castSucc ⁻¹ᵁ O : (I.componentwiseSeq.stage j.castSucc).Opens) :
                Set (I.componentwiseSeq.stage j.castSucc)) := by
          intro O hO j
          refine Set.disjoint_left.mpr fun y hyC hyO => ?_
          have hyZ : I.componentwiseSeq.stageMap j.castSucc y ∈ ((Zc j).support : Set Y) := by
            rw [hcenterEq j] at hyC
            exact (mem_support_comap_iff_apply _ _ _).mp hyC
          exact (Set.disjoint_left.mp hO) (hsub j hyZ) hyO
        have hpsnd : ∀ j : Fin I.componentwiseSeq.length, IsIso
            (Limits.pullback.snd (I.componentwiseSeq.stageMap j.castSucc)
              (Zc j).subschemeι) := by
          intro j
          have hpb := isPullback_subschemeι_comap (Zc j)
            (I.componentwiseSeq.stageMap j.castSucc)
          have h1 : hpb.isoPullback.hom ≫ Limits.pullback.snd
            (I.componentwiseSeq.stageMap j.castSucc) (Zc j).subschemeι =
            Scheme.IdealSheafData.subschemeMap ((Zc j).comap
              (I.componentwiseSeq.stageMap j.castSucc)) (Zc j)
              (I.componentwiseSeq.stageMap j.castSucc)
              (Scheme.IdealSheafData.le_map_comap _ _) :=
            hpb.isoPullback_hom_snd
          have heq : Limits.pullback.snd (I.componentwiseSeq.stageMap j.castSucc)
              (Zc j).subschemeι =
            hpb.isoPullback.inv ≫ Scheme.IdealSheafData.subschemeMap
              ((Zc j).comap (I.componentwiseSeq.stageMap j.castSucc)) (Zc j)
              (I.componentwiseSeq.stageMap j.castSucc)
              (Scheme.IdealSheafData.le_map_comap _ _) := by
            calc Limits.pullback.snd (I.componentwiseSeq.stageMap j.castSucc)
                  (Zc j).subschemeι =
                hpb.isoPullback.inv ≫
                  (hpb.isoPullback.hom ≫ Limits.pullback.snd
                    (I.componentwiseSeq.stageMap j.castSucc) (Zc j).subschemeι) := by
                  rw [← Category.assoc, Iso.inv_hom_id hpb.isoPullback, Category.id_comp]
              _ = _ := by rw [h1]
          rw [heq]
          let := hsubIso j
          infer_instance
        have hlenpos : 0 < I.componentwiseSeq.length := by
          by_contra h
          push_neg at h
          have hlen0 : I.componentwiseSeq.length = 0 := Nat.eq_zero_of_le_zero h
          have h2 : ∏ _j : Fin 0, (1 : Y.IdealSheafData) = I := by
            rw [← hprodc]
            exact Fintype.prod_equiv (finCongr hlen0.symm) (fun _ => 1) (fun j => Zc j)
              (fun j => j.elim0)
          have hI : I = ⊤ := by
            calc
              I = ∏ _j : Fin 0, (1 : Y.IdealSheafData) := h2.symm
              _ = (1 : Y.IdealSheafData) := by simp
              _ = ⊤ := Scheme.IdealSheafData.one_eq_top
          exact htop hI
        have hZcBundle : ∀ j : Fin I.componentwiseSeq.length,
            IsClosedImmersion (Zc j).subschemeι ∧ AlgebraicGeometry.IsIntegral (Zc j).subscheme ∧
            IsSeparated ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            FiniteType ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            Smooth ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            IrreducibleSpace (Zc j).subscheme := fun j => by
          let := hCl_c j
          exact ⟨hCl_c j, hInt_c j, inferInstance, inferInstance, hSm_c j, hIr_c j⟩
        have hStageBundle : ∀ i : Fin (I.componentwiseSeq.length + 1),
            AlgebraicGeometry.IsIntegral (I.componentwiseSeq.stage i) ∧
            IsSeparated (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            FiniteType (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            IsProper (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            Smooth (I.componentwiseSeq.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ)) := by
          intro i
          let := hStageProper i
          exact ⟨hStageInt i, inferInstance, inferInstance, hStageProper i, hsmStage i⟩
        have hStepBundle : ∀ j : Fin I.componentwiseSeq.length,
            IsBlowUp (I.componentwiseSeq.center j) (I.componentwiseSeq.step j) ∧
            IsGrothendieckProjective (I.componentwiseSeq.step j) := fun j =>
          ⟨hstep I.componentwiseSeq j, hstep_proj j⟩
        have hCenterProps : ∀ j : Fin I.componentwiseSeq.length,
            Smooth ((I.componentwiseSeq.center j).subschemeι ≫
              I.componentwiseSeq.stageMap j.castSucc ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
            AlgebraicGeometry.IsIntegral (I.componentwiseSeq.center j).subscheme ∧
            IrreducibleSpace (I.componentwiseSeq.center j).subscheme ∧
            I.componentwiseSeq.center j ≠ ⊥ := fun j =>
          ⟨hcsmooth j, hcint j, hcirr j, hN j⟩
        refine ⟨I.componentwiseSeq, Zc, hlenpos, hcover, hcomp, hdisj, hprodc,
          hZcBundle, hStageBundle, hStepBundle, hcenterEq, hpsnd, hCenterProps, hSblow, hO⟩
      · intro W W' Y' _ _ _ g _ hg α _ β _
        have hcenter : ¬ IsIso I.subschemeι := by
          intro hiso
          have hbot : I.subschemeι.ker = ⊥ :=
            @Scheme.Hom.ker_eq_bot_of_isIso I.subscheme Y I.subschemeι hiso
          rw [I.ker_subschemeι] at hbot
          exact hI hbot
        have hsourceBlow : IsBlowUp (I.subschemeι.ker) g := by
          rw [I.ker_subschemeι]
          exact hg
        obtain ⟨e, he, _⟩ := hsourceBlow.exists_iso
          (Scheme.IdealSheafData.blowUp.isBlowUp (I.subschemeι.ker))
        have htransport := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.isomorphism_transport
          (Y ↘ Spec (CommRingCat.of ℂ)) I.subschemeι hcenter
          (Y' ↘ Spec (CommRingCat.of ℂ)) α (HomIsOver.comp_over (f := α.hom))
          (W ↘ Spec (CommRingCat.of ℂ)) g (HomIsOver.comp_over (f := g)) ⟨e, he⟩
          (W' ↘ Spec (CommRingCat.of ℂ)) β (HomIsOver.comp_over (f := β.hom))
        exact htransport

end
