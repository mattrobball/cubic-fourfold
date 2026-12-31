module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.open_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.partial_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.piece_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.resolution_vertex

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The image of an open set `UB` under the morphism of an end locus to its quotient `W` does not
change when `UB` and the end locus are viewed in a stable open `P` that contains the end locus. -/
private theorem image_eq_of_factor {V W : Scheme} {P A UB : V.Opens} {S : P.toScheme.Opens}
    (hS : P.ι ''ᵁ S = A) (hUB : UB ≤ A) (q : S.toScheme ⟶ W) (π : A.toScheme ⟶ W)
    (e : S.toScheme ⟶ A.toScheme) (he : e ≫ A.ι = S.ι ≫ P.ι) (hq : q = e ≫ π) (U : W.Opens)
    (hU : (U : Set W) = π '' {x : A.toScheme | x.val ∈ UB}) :
    P.ι ⁻¹ᵁ UB ≤ S ∧ (U : Set W) = q '' {x : S.toScheme | x.val ∈ P.ι ⁻¹ᵁ UB} := by
  have hval : ∀ x : S.toScheme, (e x).val = P.ι x.val := fun x =>
    congrArg (fun k : S.toScheme ⟶ V => k x) he
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ : P.ι x ∈ P.ι ''ᵁ S := hS ▸ hUB hx
    exact P.ι.isOpenEmbedding.injective hxy ▸ hy
  · rw [hU]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ : x.val ∈ P.ι ''ᵁ S := hS ▸ x.2
      have h1 : e ⟨y, hy⟩ = x := Subtype.ext ((hval ⟨y, hy⟩).trans hxy)
      refine ⟨⟨y, hy⟩, ?_, ?_⟩
      · exact (congrArg (· ∈ UB) hxy).mpr hx
      · exact (congrArg (fun k : S.toScheme ⟶ W => k (show S.toScheme from ⟨y, hy⟩)) hq).trans
          (congrArg π h1)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e x, ?_, ?_⟩
      · change (e x).val ∈ UB
        rw [hval]
        exact hx
      · rw [hq, Scheme.Hom.comp_apply]

/-- Torification (AKMW Sections 3, 4.1-4.3). Let `V` (the `B` of the English) be a nonsingular
variety with a `G_m`-action and `P i` (the `B_i`) stable opens, each with the restricted action a
quasi-elementary, relatively affine birational cobordism `Bc i` for the map `φ i : W_{i-1} ⇢ W_i`.
The opens `A j` with morphisms `π j : A j ⟶ W j` record the shared quotients: `A i.castSucc` is
`(B_i)_-`, `A i.succ` is `(B_i)_+` (so `(B_i)_+ = (B_{i+1})_-`), and `π` is the quotient morphism
of each adjacent piece. `UB` is `U^B` and `U j` its image in `W j`. Then there are complete
nonsingular `Y_j` with projective birational `ρ_j`, isomorphisms over the smooth locus of `W_j`,
and, for each piece `i`, models `Z_i^-`, `Z_i^+` with toroidal opens, with the birational map
between them equal to the induced composite `(ρ_i ∘ r_i^+)⁻¹ ∘ φ_i ∘ (ρ_{i-1} ∘ r_i⁻)`, where
`r_i^±` are (up to an isomorphism at the source) composites of blow-ups along smooth proper
centres disjoint from the preimage of the marked open, through nonsingular varieties, and with
the marked opens pulled back inside. The instance and normality hypotheses on `P i` are what
`BirationalCobordism` asks of its carrier; they hold for a nonempty open of `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification"]
theorem torification
    {m : ℕ} (hm : 1 ≤ m)
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v] [Smooth v]
    [ModObj 𝐆 (Over.mk v)]
    (P : Fin m → V.Opens)
    [∀ i, IsIntegral (P i).toScheme]
    [∀ i, QuasiCompact ((P i).ι ≫ v)]
    (hP_normal : ∀ i (x : (P i).toScheme),
      IsIntegrallyClosed ((P i).toScheme.presheaf.stalk x))
    (hP_stable : ∀ i, letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ P i → (u • x).val ∈ P i)
    {W : Fin (m + 1) → Scheme}
    (w : ∀ j, W j ⟶ 𝐒)
    [∀ j, IsIntegral (W j)]
    [∀ j, IsProper (w j)]
    (hw_smooth0 : Smooth (w 0))
    (hw_smoothm : Smooth (w (Fin.last m)))
    (φ : ∀ i : Fin m, (W i.castSucc).PartialIso (W i.succ))
    (hφ_over : ∀ i, (φ i).IsOver (w i.castSucc) (w i.succ))
    (Bc : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      BirationalCobordism ((P i).ι ≫ v) (hP_normal i)
        (w i.castSucc) (w i.succ) (φ i) (hφ_over i))
    (hQE : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      quasiElementary ((P i).ι ≫ v) (hP_normal i))
    (hRA : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      relativelyAffine (G := 𝐆) ((P i).ι ≫ v))
    (A : Fin (m + 1) → V.Opens)
    (π : ∀ j, (A j).toScheme ⟶ W j)
    (hA_minus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      (P i).ι ''ᵁ (Bc i).sourceOpen = A i.castSucc)
    (hA_plus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      (P i).ι ''ᵁ (Bc i).targetOpen = A i.succ)
    (hπ_minus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      ∃ e : (Bc i).sourceOpen.toScheme ⟶ (A i.castSucc).toScheme,
      e ≫ (A i.castSucc).ι = (Bc i).sourceOpen.ι ≫ (P i).ι ∧
        (Bc i).piMinus.left ≫ (Bc i).kappa1.hom = e ≫ π i.castSucc)
    (hπ_plus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      ∃ e : (Bc i).targetOpen.toScheme ⟶ (A i.succ).toScheme,
      e ≫ (A i.succ).ι = (Bc i).targetOpen.ι ≫ (P i).ι ∧
        (Bc i).piPlus.left ≫ (Bc i).kappa2.hom = e ≫ π i.succ)
    (UB : V.Opens)
    (hUB_stable : letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ UB → (u • x).val ∈ UB)
    (hUB_le : ∀ i : Fin m, UB ≤ A i.castSucc ⊓ A i.succ)
    (hUB_stabilizer : letI := ClosedPointAction.action v
      ∀ x : closedPoints V, x.val ∈ UB → MulAction.stabilizer ℂˣ x = ⊥)
    (U : ∀ j, (W j).Opens)
    (hU : ∀ j, (U j : Set (W j)) = π j '' {x : (A j).toScheme | x.val ∈ UB}) :
    ∃ (Y : Fin (m + 1) → Scheme)
        (y : ∀ j, Y j ⟶ 𝐒)
        (hY_int : ∀ j, IsIntegral (Y j))
        (hY_sep : ∀ j, IsSeparated (y j))
        (hY_ft : ∀ j, LocallyOfFiniteType (y j))
        (hY_qc : ∀ j, QuasiCompact (y j))
        (hY_proper : ∀ j, IsProper (y j))
        (hY_smooth : ∀ j, Smooth (y j))
        (ρ : ∀ j, Y j ⟶ W j)
        (hρ_over : ∀ j, ρ j ≫ w j = y j)
        (hρ_projective : ∀ j, IsGrothendieckProjective (ρ j))
        (hρ_birational : ∀ j, ∃ i_iso : Scheme.PartialIso (Y j) (W j),
          i_iso.IsOver (y j) (w j) ∧
            (ρ j).toRationalMap = i_iso.toRationalMap)
        (hρ_smoothLocus : ∀ j, IsIso (ρ j ∣_ (w j).smoothLocus))
        (hρ_iso0 : IsIso (ρ 0))
        (hρ_isom : IsIso (ρ (Fin.last m)))
        (Sminus : ∀ i : Fin m,
          Scheme.BlowUpSequence (Y i.castSucc))
        (Splus : ∀ i : Fin m, Scheme.BlowUpSequence (Y i.succ))
        (hsmoothminus : ∀ i,
          (Sminus i).IsSmooth (y i.castSucc))
        (hsmoothplus : ∀ i, (Splus i).IsSmooth (y i.succ))
        (hnotwhole_minus : ∀ i (j : Fin (Sminus i).length),
          (Sminus i).center j ≠ ⊥)
        (hnotwhole_plus : ∀ i (j : Fin (Splus i).length),
          (Splus i).center j ≠ ⊥)
        (hdisj_minus : ∀ i (j : Fin (Sminus i).length),
          Disjoint
            (↑((Sminus i).center j).support : Set ((Sminus i).stage j.castSucc))
            (↑(((Sminus i).stageMap j.castSucc ≫
              ρ i.castSucc) ⁻¹ᵁ
              (U i.castSucc)) : Set ((Sminus i).stage j.castSucc)))
        (hdisj_plus : ∀ i (j : Fin (Splus i).length),
          Disjoint
            (↑((Splus i).center j).support : Set ((Splus i).stage j.castSucc))
            (↑(((Splus i).stageMap j.castSucc ≫ ρ i.succ) ⁻¹ᵁ (U i.succ)) : Set ((Splus i).stage j.castSucc)))
        (hstep_minus : ∀ i (j : Fin (Sminus i).length),
          IsBlowUp ((Sminus i).center j) ((Sminus i).step j))
        (hstep_plus : ∀ i (j : Fin (Splus i).length),
          IsBlowUp ((Splus i).center j) ((Splus i).step j))
        (hstage_minus : ∀ i (j : Fin ((Sminus i).length + 1)),
          IsIntegral ((Sminus i).stage j) ∧
            Smooth ((Sminus i).stageMap j ≫ y i.castSucc))
        (hstage_plus : ∀ i (j : Fin ((Splus i).length + 1)),
          IsIntegral ((Splus i).stage j) ∧
            Smooth ((Splus i).stageMap j ≫ y i.succ))
        (Z : Fin m → Over 𝐒 × Over 𝐒)
        (hZ_int : ∀ i, IsIntegral (Z i).1.left ∧ IsIntegral (Z i).2.left)
        (hZ_sep : ∀ i, IsSeparated (Z i).1.hom ∧ IsSeparated (Z i).2.hom)
        (hZ_ft : ∀ i, LocallyOfFiniteType (Z i).1.hom ∧ LocallyOfFiniteType (Z i).2.hom)
        (hZ_qc : ∀ i, QuasiCompact (Z i).1.hom ∧ QuasiCompact (Z i).2.hom)
        (hZ_smooth : ∀ i, Smooth (Z i).1.hom ∧ Smooth (Z i).2.hom)
        (rminus : ∀ i, (Z i).1.left ⟶ Y i.castSucc)
        (rplus : ∀ i, (Z i).2.left ⟶ Y i.succ)
        (hrminus : ∀ i, rminus i ≫ y i.castSucc = (Z i).1.hom)
        (hrplus : ∀ i, rplus i ≫ y i.succ = (Z i).2.hom)
        (hrminus_seq : ∀ i, ∃ e : (Sminus i).last ≅ (Z i).1.left,
          e.hom ≫ rminus i = (Sminus i).composite)
        (hrplus_seq : ∀ i, ∃ e : (Splus i).last ≅ (Z i).2.left,
          e.hom ≫ rplus i = (Splus i).composite)
        (UZminus : ∀ i, ((Z i).1).left.Opens)
        (UZplus : ∀ i, ((Z i).2).left.Opens)
        (hdom_minus : ∀ i,
          ((rminus i ≫ ρ i.castSucc).toRationalMap).IsDominant)
        (plusIso : ∀ i, Scheme.PartialIso (Z i).2.left (W i.succ))
        (hplusIso_over : ∀ i, (plusIso i).IsOver (Z i).2.hom (w i.succ))
        (hplusIso_rat : ∀ i,
          (rplus i ≫ ρ i.succ).toRationalMap = (plusIso i).toRationalMap)
        (ψ : ∀ i, ((Z i).1).left.RationalMap ((Z i).2).left)
        (hψ : ∀ i,
          letI := (hZ_int i).1
          letI := (hZ_int i).2
          haveI : IsDominant (φ i).target.ι :=
            AlgebraicGeometry.Opens.isDominant_ι (φ i).dense_target
          haveI : IsDominant (φ i).toPartialMap.hom := by
            change IsDominant ((φ i).iso.hom ≫ (φ i).target.ι)
            infer_instance
          letI := hdom_minus i
          ψ i = ((rminus i ≫ ρ i.castSucc).toRationalMap).comp
            ((φ i).toRationalMap.comp (plusIso i).symm.toRationalMap)),
      ∀ i,
        letI := (hZ_int i).1
        letI := (hZ_int i).2
        letI := (hZ_sep i).1
        letI := (hZ_sep i).2
        letI := (hZ_ft i).1
        letI := (hZ_ft i).2
        letI := (hZ_qc i).1
        letI := (hZ_qc i).2
        HodgeAtoms.IsToroidalBirationalMap (UZminus i) (UZplus i) (ψ i) ∧
          (((rminus i ≫ ρ i.castSucc) ⁻¹ᵁ
            (U i.castSucc)) ≤ (UZminus i)) ∧
          (((rplus i ≫ ρ i.succ) ⁻¹ᵁ (U i.succ)) ≤ (UZplus i)) := by
  let over (j : Fin (m + 1)) : (W j).Over 𝐒 := ⟨w j⟩
  have proper (j : Fin (m + 1)) : IsProper (W j ↘ 𝐒) := inferInstanceAs (IsProper (w j))
  have vertex := fun j => functorialResolution_complete (W j)
  have qc (j : Fin (m + 1)) : QuasiCompact
      (((Hironaka.Resolution.BRFunctor ℂ).seq (W j)).composite ≫ (W j ↘ 𝐒)) := by
    have := (vertex j).2.1
    infer_instance
  have piece := fun i : Fin m => by
    let := ClosedPointAction.openAction v (P i) (hP_stable i)
    exact (hπ_minus i).elim fun e₁ h₁ => (hπ_plus i).elim fun e₂ h₂ =>
      have k₁ := image_eq_of_factor (hA_minus i) ((hUB_le i).trans inf_le_left)
        ((Bc i).piMinus.left ≫ (Bc i).kappa1.hom) (π i.castSucc) e₁ h₁.1 h₁.2 (U i.castSucc) (hU _)
      have k₂ := image_eq_of_factor (hA_plus i) ((hUB_le i).trans inf_le_right)
        ((Bc i).piPlus.left ≫ (Bc i).kappa2.hom) (π i.succ) e₂ h₂.1 h₂.2 (U i.succ) (hU _)
      BirationalCobordism.exists_piece_model ((P i).ι ≫ v) (hP_normal i) (X₁ := W i.castSucc)
        (X₂ := W i.succ) (φ i) (hφ_over i) (Bc i) (hQE i) (hRA i) ((P i).ι ⁻¹ᵁ UB)
        (openAction_stable_preimage v (P i) (hP_stable i) UB hUB_stable) k₁.1 k₂.1
        (openAction_stabilizer_eq_bot v (P i) (hP_stable i) UB hUB_stabilizer) (U i.castSucc) k₁.2
        (U i.succ) k₂.2
  choose Z₁ Z₂ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ S₁ S₂ r₁ r₂ UZ₁ UZ₂ j hS₁ hS₂ hj htor hcomp using piece
  have iso₁ := fun i => (hS₁ i).2.2.2.2.2.2.2.2.elim fun O hO =>
    exists_partialIso_of_nonempty (Z₁ i).hom (w i.castSucc) _
      ((Category.assoc _ _ _).trans (hS₁ i).2.2.2.2.2.2.1) O hO.1 hO.2
  have iso₂ := fun i => (hS₂ i).2.2.2.2.2.2.2.2.elim fun O hO =>
    exists_partialIso_of_nonempty (Z₂ i).hom (w i.succ) _
      ((Category.assoc _ _ _).trans (hS₂ i).2.2.2.2.2.2.1) O hO.1 hO.2
  choose p₁ hp₁ hp₁' using iso₁
  choose p₂ hp₂ hp₂' using iso₂
  have dom := fun i => show (r₁ i ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq
      (W i.castSucc)).composite).toRationalMap.IsDominant by
    rw [hp₁' i]
    infer_instance
  refine ⟨fun j => ((Hironaka.Resolution.BRFunctor ℂ).seq (W j)).last,
    fun j => ((Hironaka.Resolution.BRFunctor ℂ).seq (W j)).composite ≫ w j, fun j => (vertex j).1,
    fun j => (vertex j).2.1.toIsSeparated, fun j => (vertex j).2.1.toLocallyOfFiniteType,
    qc, fun j => (vertex j).2.1,
    fun j => (vertex j).2.2.1, fun j => ((Hironaka.Resolution.BRFunctor ℂ).seq (W j)).composite,
    fun _ => rfl, fun j => (vertex j).2.2.2.1, fun j => (vertex j).2.2.2.2.1,
    fun j => (vertex j).2.2.2.2.2.1, (vertex 0).2.2.2.2.2.2 hw_smooth0,
    (vertex _).2.2.2.2.2.2 hw_smoothm, S₁, S₂, fun i => (hS₁ i).1, fun i => (hS₂ i).1,
    fun i => (hS₁ i).2.1, fun i => (hS₂ i).2.1, fun i => (hS₁ i).2.2.1, fun i => (hS₂ i).2.2.1,
    fun i => (hS₁ i).2.2.2.1, fun i => (hS₂ i).2.2.2.1, fun i => (hS₁ i).2.2.2.2.1,
    fun i => (hS₂ i).2.2.2.2.1, fun i => (Z₁ i, Z₂ i), fun i => ⟨a₁ i, b₁ i⟩, fun i => ⟨a₂ i, b₂ i⟩,
    fun i => ⟨a₃ i, b₃ i⟩, fun i => ⟨a₄ i, b₄ i⟩, fun i => ⟨a₅ i, b₅ i⟩, r₁, r₂,
    fun i => (hS₁ i).2.2.2.2.2.2.1, fun i => (hS₂ i).2.2.2.2.2.2.1, fun i => (hS₁ i).2.2.2.2.2.1,
    fun i => (hS₂ i).2.2.2.2.2.1, UZ₁, UZ₂, dom, p₂, hp₂, hp₂', fun i => (j i).toRationalMap,
    fun i => ?_, fun i => ⟨htor i, (hS₁ i).2.2.2.2.2.2.2.1, (hS₂ i).2.2.2.2.2.2.2.1⟩⟩
  have := dom i
  refine toRationalMap_eq_comp_symm (j i) (φ i) _ (p₂ i) ?_
  rw [← hp₂' i]
  exact hcomp i

end HodgeAtoms
