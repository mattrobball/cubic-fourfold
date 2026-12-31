module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.BlowUpSequence.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.principalization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.marked_open_preservation.end_clauses

/-!
# One side of the canonical toroidal lift as a sequence of blow-ups of the functorial resolution

The scheme `Z` of one side of the canonical toroidal lift of a complex variety `X` is obtained from
the functorial resolution of `X`, which depends only on `X`, by a sequence of blow-ups with smooth
centres that miss the inverse image of every smooth open on which the ideal is the unit ideal.
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The functorial resolutions of equal schemes with equal structure morphisms are equal. -/
private theorem composite_eq_of_eq {X : Scheme} [X.Over 𝐒] [LocallyOfFiniteType (X ↘ 𝐒)]
    [QuasiCompact (X ↘ 𝐒)] [IsSeparated (X ↘ 𝐒)] (L : Scheme) [i : L.Over 𝐒]
    [LocallyOfFiniteType (L ↘ 𝐒)] [QuasiCompact (L ↘ 𝐒)] [IsSeparated (L ↘ 𝐒)] (h : L = X)
    (hh : (L ↘ 𝐒) = eqToHom h ≫ (X ↘ 𝐒)) :
    ∃ e : ((Hironaka.Resolution.BRFunctor ℂ).seq L).last =
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).last,
      ((Hironaka.Resolution.BRFunctor ℂ).seq L).composite ≫ eqToHom h =
        eqToHom e ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite := by
  subst h
  have h1 : i = ‹L.Over 𝐒› := by
    rw [eqToHom_refl, Category.id_comp] at hh
    rcases i with ⟨i⟩
    rename_i j _ _ _ _ _ _
    rcases j with ⟨j⟩
    exact congrArg OverClass.ofHom hh
  subst h1
  exact ⟨rfl, by rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp]⟩

/-- The canonical principalization of a triple whose scheme is equal to `Y₀`, as a sequence of
blow-ups of `Y₀`. -/
private theorem exists_sequence_of_triple (T : Triple ℂ) (hint : IsIntegral T.X.left)
    (hE : IsEmpty T.E.ι) (hT : T.IsPrincipalizedBy (Hironaka.Sequence.BP T)) {Y₀ X Z : Scheme}
    (h : T.X.left = Y₀) (c : Y₀ ⟶ X) (x : X ⟶ 𝐒) (hh : T.X.hom = eqToHom h ≫ c ≫ x)
    (hZ : Z = (Hironaka.Sequence.BP T).last) (V : X.Opens)
    (hV : ∀ z : T.X.left, c (eqToHom h z) ∈ V → z ∉ T.I.support) :
    ∃ S : Y₀.BlowUpSequence, S.IsSmooth (c ≫ x) ∧ (∀ j, S.center j ≠ ⊥) ∧
      (∀ j, Disjoint (↑(S.center j).support : Set (S.stage j.castSucc))
        (↑((S.stageMap j.castSucc ≫ c) ⁻¹ᵁ V) : Set (S.stage j.castSucc))) ∧
      (∀ j, IsBlowUp (S.center j) (S.step j)) ∧
      (∀ j, IsIntegral (S.stage j) ∧ Smooth (S.stageMap j ≫ c ≫ x)) ∧
      ∃ e : S.last ≅ Z, e.hom ≫ (eqToHom hZ ≫ (Hironaka.Sequence.BP T).composite ≫ eqToHom h) =
        S.composite := by
  subst h
  subst hZ
  obtain ⟨h1, h2, h3, h4⟩ := principalization_sequence_properties T hE hT
  have hh' : T.X.hom = c ≫ x := by rw [hh, eqToHom_refl, Category.id_comp]
  refine ⟨Hironaka.Sequence.BP T, hh' ▸ h1, h2, fun j => ?_, isBlowUp_step _, hh' ▸ h4,
    Iso.refl _, ?_⟩
  · rw [Set.disjoint_left]
    exact fun z hz hzV => hV _ hzV (h3 j z hz)
  · rw [Iso.refl_hom, Category.id_comp, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]

/-- Let `Y`, `Z` with `ρ`, `r`, `h` be one side of the canonical toroidal lift of a complex variety
`X`, for an ideal `J` whose pullback to `X` does not have full support, and let `V` be a smooth open
of `X` on which the pullback of `J` is the unit ideal. Then `Z` is obtained from the functorial
resolution of `X` by a sequence of blow-ups along smooth centres that miss the inverse image of `V`,
through integral smooth stages, and the composite to `X` is an isomorphism over a nonempty open. -/
theorem IsCanonicalToroidalLiftSide.exists_sequence {X : Scheme} [X.Over 𝐒]
    [LocallyOfFiniteType (X ↘ 𝐒)] [QuasiCompact (X ↘ 𝐒)] [IsSeparated (X ↘ 𝐒)] [IsIntegral X]
    {Wtor Y Z : Over 𝐒} {Q : Scheme} [IsIntegral Wtor.left] [IsSeparated Wtor.hom]
    [LocallyOfFiniteType Wtor.hom] [QuasiCompact Wtor.hom] [IsIntegral Z.left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] {s : X ⟶ Q} {J : Q.IdealSheafData}
    {f : Wtor.left ⟶ X} {Utor : Wtor.left.Opens} {rho : Y ⟶ Over.mk (X ↘ 𝐒)} {r : Z ⟶ Y}
    {h : Z ⟶ Wtor}
    (H : IsCanonicalToroidalLiftSide (W := Over.mk (X ↘ 𝐒))
      (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) s J f Utor rho r h)
    {x₀ : X} (hx₀ : x₀ ∉ (J.comap s).support) (V : X.Opens)
    (hV : ∀ z ∈ V, z ∉ (J.comap s).support) :
    ∃ (S : ((Hironaka.Resolution.BRFunctor ℂ).seq X).last.BlowUpSequence)
      (r' : Z.left ⟶ ((Hironaka.Resolution.BRFunctor ℂ).seq X).last),
      S.IsSmooth (((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒)) ∧
      (∀ j, S.center j ≠ ⊥) ∧
      (∀ j, Disjoint (↑(S.center j).support : Set (S.stage j.castSucc))
        (↑((S.stageMap j.castSucc ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite) ⁻¹ᵁ V) :
          Set (S.stage j.castSucc))) ∧
      (∀ j, IsBlowUp (S.center j) (S.step j)) ∧
      (∀ j, IsIntegral (S.stage j) ∧ Smooth (S.stageMap j ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒))) ∧
      (∃ e : S.last ≅ Z.left, e.hom ≫ r' = S.composite) ∧
      r' ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite = r.left ≫ rho.left ∧
      ∃ O : X.Opens, (O : Set X).Nonempty ∧ IsIso ((r.left ≫ rho.left) ∣_ O) := by
  obtain ⟨hYi, -, -, -, X', T, hX, hY, hTX, hTI, hZ, hXh, hTh, hE, hT, hrho, hr, -⟩ :=
    (isCanonicalToroidalLiftSide_iff _ s J f Utor rho r h).1 H
  obtain ⟨e, he⟩ := composite_eq_of_eq (X := X) X'.obj.left hX hXh
  let c := ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite
  have h₀ : T.X.left = ((Hironaka.Resolution.BRFunctor ℂ).seq X).last := hTX.trans (hY.trans e)
  have hrc : rho.left = eqToHom (hY.trans e) ≫ c :=
    hrho.trans ((congrArg (eqToHom hY ≫ ·) he).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (eqToHom_trans hY e))))
  have hc : eqToHom h₀ ≫ c = eqToHom hTX ≫ rho.left := by
    rw [hrc, ← Category.assoc, eqToHom_trans]
  have hTh' : T.X.hom = eqToHom h₀ ≫ c ≫ (X ↘ 𝐒) := by
    rw [hTh, ← Category.assoc, hc, Category.assoc]
    exact congrArg (eqToHom hTX ≫ ·) (Over.w rho).symm
  have hint : IsIntegral T.X.left := hTX ▸ hYi
  obtain ⟨S, h1, h2, h3, h4, h5, e', he'⟩ := exists_sequence_of_triple T hint hE hT h₀ c (X ↘ 𝐒)
    hTh' hZ V fun z hz hzI => by
      have h6 : c (eqToHom h₀ z) = rho.left (eqToHom hTX z) := by
        rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply]
      rw [hTI, mem_support_comap, mem_support_comap, ← h6] at hzI
      exact hV _ hz hzI
  refine ⟨S, eqToHom hZ ≫ (Hironaka.Sequence.BP T).composite ≫ eqToHom h₀, h1, h2, h3, h4, h5,
    ⟨e', he'⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hc, hr]
    simp only [Category.assoc]
  · let O : X.Opens := (X ↘ 𝐒).smoothLocus ⊓ (J.comap s).support.compl
    have hη : genericPoint X ∈ (X ↘ 𝐒).smoothLocus :=
      (X ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
    have hηJ : genericPoint X ∉ (J.comap s).support := fun h =>
      hx₀ (((genericPoint_spec X).specializes (Set.mem_univ x₀)).mem_closed
        (J.comap s).support.isClosed h)
    have hO : Smooth (O.ι ≫ (X ↘ 𝐒)) := by
      have h7 : Smooth ((X ↘ 𝐒).smoothLocus.ι ≫ (X ↘ 𝐒)) :=
        Scheme.Hom.smoothLocus_eq_top_iff.mp ((Scheme.Hom.preimage_smoothLocus_eq _ _).symm.trans
          (Scheme.Opens.ι_preimage_self _))
      rw [← X.homOfLE_ι (inf_le_left : O ≤ _), Category.assoc]
      infer_instance
    obtain ⟨h8, h9, -, -⟩ := canonicalToroidalLiftSide_over_open (W := Over.mk (X ↘ 𝐒)) _ s J f Utor
      rho r h H O hO fun y hy => hy.2
    refine ⟨O, ⟨_, hη, hηJ⟩, ?_⟩
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' h9 h8

end HodgeAtoms
