module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Mathlib.AlgebraicGeometry.Birational.Composition
import HodgeAtoms.Nodes.«def».gm_weight_function
import HodgeAtoms.Nodes.«def».normalized_blow_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions.comparison_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.overlap_over_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.birational_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.end_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.partial_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.quotient_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.relative_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.separated_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.side_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.marked_open_preservation.unit_ideals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.free_point_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.covering_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.of_torific_product

/-!
# Toroidal models of the two ends of a relatively affine quasi-elementary cobordism
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁

/-- If only the unit of `ℂˣ` acts trivially, then different rational points of `𝔾ₘ` act
differently. -/
private theorem eq_of_translation_eq {B : Scheme} (b : B ⟶ 𝐒) [ModObj 𝐆 (Over.mk b)]
    [actB : ModObj 𝔾 (Over.mk b)]
    (hactB : actB = Mod.scalarRestriction (gmHom).hom.hom (Over.mk b))
    (effective : ∀ u : ℂˣ, (ClosedPointAction.translation b u).hom = 𝟙 (Over.mk b) → u = 1)
    (g₁ g₂ : 𝟙_ (Over 𝐒) ⟶ 𝔾)
    (h : (TauCeti.translation (Over.mk b) g₁).hom = (TauCeti.translation (Over.mk b) g₂).hom) :
    g₁ = g₂ := by
  refine mul_inv_eq_one.mp (eq_one_of_translation_eq_id_of_gmToSplit b hactB effective _ ?_)
  rw [TauCeti.translation_mul, TauCeti.translation_inv, Iso.trans_hom, Iso.symm_hom, h,
    Iso.inv_hom_id]

/-- If the pullback of `J` to `B` is the unit ideal on `W`, then `J` pulls back to the unit ideal on
the image of `W` in a quotient. -/
private theorem notMem_support_of_image {B X Q : Scheme} {U : B.Opens} {π : U.toScheme ⟶ X}
    {s : X ⟶ Q} {p : B ⟶ Q} (hs : π ≫ s = U.ι ≫ p) {J : Q.IdealSheafData} {W : B.Opens}
    (hW : ∀ z ∈ W, z ∉ (J.comap p).support) {V : X.Opens}
    (hV : (V : Set X) = π '' {x : U.toScheme | x.val ∈ W}) : ∀ z ∈ V, z ∉ (J.comap s).support := by
  intro z hz hzJ
  obtain ⟨x, hx, rfl⟩ : z ∈ π '' {x : U.toScheme | x.val ∈ W} := hV ▸ hz
  refine hW x.val hx ((mem_support_comap p J x.val).mpr ?_)
  have h1 : s (π x) = p x.val := congrArg (fun k : U.toScheme ⟶ Q => k x) hs
  exact h1 ▸ (mem_support_comap s J (π x)).mp hzJ

/-- Let `X₁` and `X₂` be the ends of a nonsingular quasi-elementary birational cobordism whose
action is relatively affine, and let `W` be a stable open set of points with trivial stabilizer in
both end loci, with images `V₁` and `V₂`. Then sequences of blow-ups of the functorial resolutions
of `X₁` and `X₂`, with smooth centres that miss the inverse images of `V₁` and `V₂`, give varieties
`Z₁` and `Z₂` between which the birational map of the ends is toroidal, for open sets that contain
the inverse images of `V₁` and `V₂`. -/
theorem BirationalCobordism.exists_piece_model {B : Scheme} (b : B ⟶ 𝐒) [IsIntegral B]
    [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b] [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x)) [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} [X₁.Over 𝐒] [X₂.Over 𝐒] [IsIntegral X₁] [IsIntegral X₂]
    [IsProper (X₁ ↘ 𝐒)] [IsProper (X₂ ↘ 𝐒)] (φ : X₁.PartialIso X₂)
    (hφ : φ.IsOver (X₁ ↘ 𝐒) (X₂ ↘ 𝐒))
    (cob : BirationalCobordism b normal (X₁ ↘ 𝐒) (X₂ ↘ 𝐒) φ hφ) (hQE : quasiElementary b normal)
    (hRA : relativelyAffine (G := 𝐆) b) (W : B.Opens)
    (stable : let := ClosedPointAction.action b
      ∀ (u : ℂˣ) (x : closedPoints B), x.val ∈ W → (u • x).val ∈ W)
    (hW₁ : W ≤ cob.sourceOpen) (hW₂ : W ≤ cob.targetOpen)
    (free : let := ClosedPointAction.action b
      ∀ x : closedPoints B, x.val ∈ W → MulAction.stabilizer ℂˣ x = ⊥)
    (V₁ : X₁.Opens) (hV₁ : (V₁ : Set X₁) =
      (cob.piMinus.left ≫ cob.kappa1.hom) '' {x : cob.sourceOpen.toScheme | x.val ∈ W})
    (V₂ : X₂.Opens) (hV₂ : (V₂ : Set X₂) =
      (cob.piPlus.left ≫ cob.kappa2.hom) '' {x : cob.targetOpen.toScheme | x.val ∈ W}) :
    ∃ (Z₁ Z₂ : Over 𝐒) (_ : IsIntegral Z₁.left) (_ : IsSeparated Z₁.hom)
      (_ : LocallyOfFiniteType Z₁.hom) (_ : QuasiCompact Z₁.hom) (_ : Smooth Z₁.hom)
      (_ : IsIntegral Z₂.left) (_ : IsSeparated Z₂.hom)
      (_ : LocallyOfFiniteType Z₂.hom) (_ : QuasiCompact Z₂.hom) (_ : Smooth Z₂.hom)
      (S₁ : ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).last.BlowUpSequence)
      (S₂ : ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).last.BlowUpSequence)
      (r₁ : Z₁.left ⟶ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).last)
      (r₂ : Z₂.left ⟶ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).last)
      (UZ₁ : Z₁.left.Opens) (UZ₂ : Z₂.left.Opens) (j : Z₁.left.PartialIso Z₂.left),
      (S₁.IsSmooth (((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite ≫ (X₁ ↘ 𝐒)) ∧
        (∀ j, S₁.center j ≠ ⊥) ∧
        (∀ j, Disjoint (↑(S₁.center j).support : Set (S₁.stage j.castSucc))
          (↑((S₁.stageMap j.castSucc ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite) ⁻¹ᵁ
            V₁) : Set (S₁.stage j.castSucc))) ∧
        (∀ j, IsBlowUp (S₁.center j) (S₁.step j)) ∧
        (∀ j, IsIntegral (S₁.stage j) ∧ Smooth (S₁.stageMap j ≫
          ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite ≫ (X₁ ↘ 𝐒))) ∧
        (∃ e : S₁.last ≅ Z₁.left, e.hom ≫ r₁ = S₁.composite) ∧
        r₁ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite ≫ (X₁ ↘ 𝐒) = Z₁.hom ∧
        (r₁ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite) ⁻¹ᵁ V₁ ≤ UZ₁ ∧
        ∃ O : X₁.Opens, (O : Set X₁).Nonempty ∧
          IsIso ((r₁ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite) ∣_ O)) ∧
      (S₂.IsSmooth (((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite ≫ (X₂ ↘ 𝐒)) ∧
        (∀ j, S₂.center j ≠ ⊥) ∧
        (∀ j, Disjoint (↑(S₂.center j).support : Set (S₂.stage j.castSucc))
          (↑((S₂.stageMap j.castSucc ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite) ⁻¹ᵁ
            V₂) : Set (S₂.stage j.castSucc))) ∧
        (∀ j, IsBlowUp (S₂.center j) (S₂.step j)) ∧
        (∀ j, IsIntegral (S₂.stage j) ∧ Smooth (S₂.stageMap j ≫
          ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite ≫ (X₂ ↘ 𝐒))) ∧
        (∃ e : S₂.last ≅ Z₂.left, e.hom ≫ r₂ = S₂.composite) ∧
        r₂ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite ≫ (X₂ ↘ 𝐒) = Z₂.hom ∧
        (r₂ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite) ⁻¹ᵁ V₂ ≤ UZ₂ ∧
        ∃ O : X₂.Opens, (O : Set X₂).Nonempty ∧
          IsIso ((r₂ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite) ∣_ O)) ∧
      j.IsOver Z₁.hom Z₂.hom ∧ IsToroidalBirationalMap UZ₁ UZ₂ j.toRationalMap ∧
      ∀ [(r₁ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite).toRationalMap.IsDominant],
        j.toRationalMap.comp
            (r₂ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₂).composite).toRationalMap =
          (r₁ ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X₁).composite).toRationalMap.comp
            φ.toRationalMap := by
  -- the good quotient `Q`, which is separated
  have h₀ := exists_goodQuotient_of_relativelyAffine b hRA
  refine h₀.elim fun Q h => h.elim fun p h => h.elim fun hinv h => h.elim fun hp h => ?_
  obtain ⟨q₁, q₂, q₃, hgood, hsec⟩ := h
  have haff : IsAffineHom p.left := hgood.1
  have q₄ : IsSeparated Q.hom := isSeparated_of_geometricQuotient_of_no_limit b normal Q p hinv
    hsec cob.targetOpen_represents_no_limit cob.targetOpen_nonempty cob.targetOpen_invariant
    cob.qplus cob.piPlus cob.geometricPlus
  let actB : ModObj 𝔾 (Over.mk b) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  have k₀ : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  have k₁ : IsSeparated (Over.mk b).hom := ‹IsSeparated b›
  have k₂ : LocallyOfFiniteType (Over.mk b).hom := ‹LocallyOfFiniteType b›
  have k₃ : QuasiCompact (Over.mk b).hom := ‹QuasiCompact b›
  have k₄ : Smooth (Over.mk b).hom := ‹Smooth b›
  have hloc := localToricAction (Over.mk b) Q p hp hgood (eq_of_translation_eq b rfl cob.effective)
  -- the balanced ideal and its descent to `Q`
  obtain ⟨m, c₀, hc₀⟩ := exists_coversTangentCharacters b rfl Q p hp hgood
  have hdesc := balancedCanonicalDescent b normal _ _ φ hφ cob hQE Q p hp hgood hloc m c₀ hc₀
  refine hdesc.elim fun ν h => h.elim fun _ h => h.elim fun c h => h.elim fun hc h => ?_
  have hprod := (akmwBalancedTorificIdeal_iff _ _ _ _).mp h.2.1
  refine h.2.2.2.elim fun J hJ => hJ.2.2.2.elim fun s₁ h => h.elim fun s₂ h => ?_
  have hJI := hJ.2.2.1
  have hs₁ := (h.1 s₁).mpr rfl
  have hs₂ := (h.2.1 s₂).mpr rfl
  refine h.2.2.1.elim fun i₁ h' => h'.elim fun i₂ h' => h'.elim fun i₃ h' => h'.elim fun i₄ h' => ?_
  refine h'.elim fun normalTor h' => h'.elim fun actTor h' => ?_
  have hblow := torificIdeals_blowup b normal _ _ φ hφ cob hQE Q p hp hgood hloc ν c hc
  have hchar := fun j =>
    torificIdeals_character_ideal b normal _ _ φ hφ cob hQE Q p hp hgood hloc (c j)
  have hI := prod_ideal_map_eq_span_weight b normal Q p hp hgood c _ hchar hprod.1
  -- the lifts of both ends over a common target `Q'`
  have lifts := hblow.2.exists_lifts_of_ends b normal cob.effective Q p hp hgood c hc hprod.2 J hJI
    (fun O g hg => (congrArg (fun I : Ideal Γ(Q.left, O.1) => g ∈ I) (hJ.1 O)).mpr
      (Ideal.subset_span ⟨hg, app_mem_range_invariantFunctions b Q.hom actB p hp O.1 g⟩))
    hI normalTor h'.1
  refine lifts.elim fun Q' L => L.elim fun l₁ L => L.elim fun l₂ L => L.elim fun l₃ L => ?_
  refine L.elim fun l₄ L => L.elim fun rQ L => L.elim fun UQ L => ?_
  let κ₁ : Over.mk cob.qminus ≅ Over.mk (X₁ ↘ 𝐒) := Over.isoMk cob.kappa1 cob.kappa1_over
  let κ₂ : Over.mk cob.qplus ≅ Over.mk (X₂ ↘ 𝐒) := Over.isoMk cob.kappa2 cob.kappa2_over
  have geo₁ := geometricQuotient_comp_iso b normal Q p hinv false
    cob.sourceOpen_represents_no_limit cob.sourceOpen_invariant cob.qminus cob.piMinus
    cob.geometricMinus (X₁ ↘ 𝐒) κ₁
  have geo₂ := geometricQuotient_comp_iso b normal Q p hinv true
    cob.targetOpen_represents_no_limit cob.targetOpen_invariant cob.qplus cob.piPlus
    cob.geometricPlus (X₂ ↘ 𝐒) κ₂
  have hs₁' : (cob.piMinus.left ≫ cob.kappa1.hom) ≫ cob.kappa1.inv ≫ s₁ =
      cob.sourceOpen.ι ≫ p.left := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hs₁
  have hs₂' : (cob.piPlus.left ≫ cob.kappa2.hom) ≫ cob.kappa2.inv ≫ s₂ =
      cob.targetOpen.ι ≫ p.left := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hs₂
  -- the ideal is the unit ideal on `W`
  have horb : ∀ x : closedPoints B, x.val ∈ (W : Set B) →
      IsClosed (Set.range (ClosedPointAction.orbit b x).left) := fun x hx =>
    isClosed_orbit_of_mem_sourceOpen_targetOpen b normal _ _ φ hφ cob Q p hp hgood x (hW₁ hx)
      (hW₂ hx)
  have hunit := (torificIdeals_notMem_support_of_free b normal _ _ φ hφ cob hQE Q p hp hgood hloc
    (W : Set B) W.isOpen free horb).2 ν c hc
  have hWJ : ∀ y ∈ W, y ∉ (J.comap p.left).support := fun y hy hyJ =>
    hunit y hy ((congrArg (fun I : B.IdealSheafData => y ∈ I.support) hJI).mp hyJ)
  -- the birational map of the ends is compatible with the morphisms to `Q`
  have hQs : Q.left.IsSeparated := by
    have h1 : IsSeparated (Q.hom ≫ terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (terminal.from Q.left) (Q.hom ≫ terminal.from 𝐒)]⟩
  have o₁ : IsIntegral cob.Qminus := cob.geometricMinus.1
  have o₂ : IsIntegral cob.Qplus := cob.geometricPlus.1
  have hover : φ.IsOver (cob.kappa1.inv ≫ s₁) (cob.kappa2.inv ≫ s₂) :=
    partialIso_isOver_of_iso cob.kappa1 cob.kappa2 _ φ cob.endpoint_compatibility
      (cob.overlap_iso_comp s₁ s₂ (by
        rw [hs₁, hs₂, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]))
  -- the two ends
  obtain ⟨W₁, Y₁, Z₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, f₁, U₁, rho₁, r₁, h₁, g₁, H₁, ht₁, hg₁,
    ⟨x₁, hx₁⟩, hin₁⟩ := L.2.2 false cob.sourceOpen_represents_no_limit
    cob.targetOpen_represents_no_limit cob.sourceOpen_nonempty cob.targetOpen_nonempty
    cob.sourceOpen_invariant (X₁ ↘ 𝐒) (cob.piMinus ≫ κ₁.hom) geo₁ (cob.kappa1.inv ≫ s₁) hs₁'
  obtain ⟨W₂, Y₂, Z₂, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, f₂, U₂, rho₂, r₂, h₂, g₂, H₂, ht₂, hg₂,
    ⟨x₂, hx₂⟩, hin₂⟩ := L.2.2 true cob.targetOpen_represents_no_limit
    cob.sourceOpen_represents_no_limit cob.targetOpen_nonempty cob.sourceOpen_nonempty
    cob.targetOpen_invariant (X₂ ↘ 𝐒) (cob.piPlus ≫ κ₂.hom) geo₂ (cob.kappa2.inv ≫ s₂) hs₂'
  obtain ⟨j, hj, htor, hjr⟩ := exists_toroidal_birational_lift J Q' rQ.left UQ L.2.1 _ _ φ hφ hover
    H₁ ht₁ hg₁ hx₁ H₂ ht₂ hg₂ hx₂
  obtain ⟨S₁, r₁', u₁, u₂, u₃, u₄, u₅, u₆, hr₁, O₁, hO₁, hi₁⟩ :=
    H₁.exists_sequence hx₁ V₁ (notMem_support_of_image hs₁' hWJ hV₁)
  obtain ⟨S₂, r₂', v₁, v₂, v₃, v₄, v₅, v₆, hr₂, O₂, hO₂, hi₂⟩ :=
    H₂.exists_sequence hx₂ V₂ (notMem_support_of_image hs₂' hWJ hV₂)
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, sm₁, -⟩ :=
    (isCanonicalToroidalLiftSide_iff _ _ J f₁ U₁ rho₁ r₁ h₁).1 H₁
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, sm₂, -⟩ :=
    (isCanonicalToroidalLiftSide_iff _ _ J f₂ U₂ rho₂ r₂ h₂).1 H₂
  have hZ₁ : (r₁.left ≫ rho₁.left) ≫ (X₁ ↘ 𝐒) = Z₁.hom :=
    (Category.assoc _ _ _).trans ((congrArg (r₁.left ≫ ·) (Over.w rho₁)).trans (Over.w r₁))
  have hZ₂ : (r₂.left ≫ rho₂.left) ≫ (X₂ ↘ 𝐒) = Z₂.hom :=
    (Category.assoc _ _ _).trans ((congrArg (r₂.left ≫ ·) (Over.w rho₂)).trans (Over.w r₂))
  refine ⟨Z₁, Z₂, a₅, a₆, a₇, a₈, sm₁, b₅, b₆, b₇, b₈, sm₂, S₁, S₂, r₁', r₂', _, _, j,
    ⟨u₁, u₂, u₃, u₄, u₅, u₆, ?_, fun z hz => hin₁ W stable hunit z ?_, O₁, hO₁, ?_⟩,
    ⟨v₁, v₂, v₃, v₄, v₅, v₆, ?_, fun z hz => hin₂ W stable hunit z ?_, O₂, hO₂, ?_⟩, hj, htor,
    hjr _ _ hr₁ hr₂⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (X₁ ↘ 𝐒)) hr₁).trans hZ₁)
  · rw [← hr₁]
    exact (Set.ext_iff.mp hV₁ _).mp hz
  · rw [hr₁]
    exact hi₁
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (X₂ ↘ 𝐒)) hr₂).trans hZ₂)
  · rw [← hr₂]
    exact (Set.ext_iff.mp hV₂ _).mp hz
  · rw [hr₂]
    exact hi₂

end HodgeAtoms
