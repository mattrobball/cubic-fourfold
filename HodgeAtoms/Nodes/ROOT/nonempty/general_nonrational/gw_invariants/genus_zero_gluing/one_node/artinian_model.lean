module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothSectionHenselian
import StacksFrontier.RingTheory.Henselian.Criteria
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! # Marked curves over an Artinian local ring with algebraically closed residue field -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An étale map to the spectrum of an Artinian local ring with algebraically closed residue field
has a section as soon as its image contains the closed point. -/
theorem exists_section_of_etale_artinian {A : CommRingCat.{u}} [IsLocalRing A] [IsArtinianRing A]
    [IsAlgClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (f : X ⟶ Spec A) [Etale f]
    (hf : ∃ x : X, f x = IsLocalRing.closedPoint A) : ∃ σ : Spec A ⟶ X, σ ≫ f = 𝟙 _ := by
  have hc : IsAdicComplete (IsLocalRing.maximalIdeal A) A := inferInstance
  have : HenselianLocalRing A := Stacks.henselianLocalRing_of_isAdicComplete_maximalIdeal A
  have : Stacks.StrictlyHenselianLocalRing A := ⟨⟩
  exact Stacks.AlgebraicGeometry.exists_section_of_smooth_of_strictlyHenselian A f hf

/-- Let `q : X ⟶ S` be a map from a presheaf to a scheme, with maps `s j` from `S`, which becomes a
pointed prestable curve `Q` after pullback along `v : V ⟶ S`. If `v` has a section `σ`, then `q` is
the pullback of `Q` along `σ`. -/
theorem exists_pointed_model_of_section {X : SchemePresheaf.{u}} {S V : Scheme.{u}} {n : ℕ}
    (q : X ⟶ yoneda.obj S) (s : Fin n → (yoneda.obj S ⟶ X)) (v : V ⟶ S) (σ : S ⟶ V)
    (hσ : σ ≫ v = 𝟙 S) (Q : PointedPrestableFamily V n)
    (c : pullback q (yoneda.map v) ≅ yoneda.obj Q.total)
    (hc : c.hom ≫ yoneda.map Q.toBase = pullback.snd _ _)
    (hcm : ∀ j, yoneda.map (Q.marking j) ≫ c.inv ≫ pullback.fst _ _ = yoneda.map v ≫ s j) :
    ∃ e : yoneda.obj (Q.pullback σ).total ≅ X,
      e.hom ≫ q = yoneda.map (Q.pullback σ).toBase ∧
      (∀ j, yoneda.map ((Q.pullback σ).marking j) ≫ e.hom = s j) ∧
      ∃ E : pullback q (yoneda.map (𝟙 S)) ≅ yoneda.obj (Q.pullback σ).total,
        E.hom ≫ yoneda.map (Q.pullback σ).toBase = pullback.snd _ _ ∧
        ∀ j, yoneda.map ((Q.pullback σ).marking j) ≫ E.inv ≫ pullback.fst _ _ =
          yoneda.map (𝟙 S) ≫ s j := by
  let p : yoneda.obj (Q.pullback σ).total ⟶ X :=
    yoneda.map (pullback.fst Q.toBase σ) ≫ c.inv ≫ pullback.fst q (yoneda.map v)
  have h2 : c.inv ≫ pullback.snd q (yoneda.map v) = yoneda.map Q.toBase := by
    rw [← hc, Iso.inv_hom_id_assoc]
  have h1 : IsPullback (c.inv ≫ pullback.fst q (yoneda.map v)) (yoneda.map Q.toBase) q
      (yoneda.map v) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ c.symm rfl h2
    rw [Category.assoc, pullback.condition, ← Category.assoc, h2]
  have h4 : yoneda.map σ ≫ yoneda.map v = 𝟙 (yoneda.obj S) := by
    rw [← yoneda.map_comp, hσ, yoneda.map_id]
  have h3 : IsPullback p (yoneda.map (Q.pullback σ).toBase) q (𝟙 (yoneda.obj S)) :=
    h4 ▸ ((IsPullback.of_hasPullback Q.toBase σ).map yoneda).paste_horiz h1
  have hp : IsIso p := h3.isIso_fst_of_isIso
  have hb : p ≫ q = yoneda.map (Q.pullback σ).toBase := h3.w.trans (Category.comp_id _)
  have hm (j : Fin n) : yoneda.map ((Q.pullback σ).marking j) ≫ p = s j := by
    let k : (Q.pullback σ).total ⟶ Q.total := pullback.fst Q.toBase σ
    have h5 : (Q.pullback σ).marking j ≫ k = σ ≫ Q.marking j := Q.pullback_marking_fst σ j
    calc yoneda.map ((Q.pullback σ).marking j) ≫ p
        = (yoneda.map ((Q.pullback σ).marking j) ≫ yoneda.map k) ≫
            c.inv ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
      _ = yoneda.map σ ≫ yoneda.map (Q.marking j) ≫ c.inv ≫ pullback.fst _ _ := by
          rw [← yoneda.map_comp, h5, yoneda.map_comp, Category.assoc]
      _ = s j := by rw [hcm j, ← Category.assoc, h4, Category.id_comp]
  let E : pullback q (yoneda.map (𝟙 S)) ≅ yoneda.obj (Q.pullback σ).total :=
    asIso (pullback.fst q (yoneda.map (𝟙 S))) ≪≫ (asIso p).symm
  refine ⟨asIso p, hb, hm, E, ?_, fun j => ?_⟩
  · have h8 : E.hom ≫ yoneda.map (Q.pullback σ).toBase =
        pullback.fst q (yoneda.map (𝟙 S)) ≫ q := by
      rw [← hb]
      simp [E]
    rw [h8, pullback.condition, yoneda.map_id, Category.comp_id]
  · have h8 : E.inv ≫ pullback.fst q (yoneda.map (𝟙 S)) = p := by
      simp [E]
    rw [h8, hm j, yoneda.map_id, Category.id_comp]

/-- A marked family of prestable curves of genus zero over an Artinian local ring with algebraically
closed residue field is given by a pointed prestable curve of schemes. -/
theorem MarkedCurveFamily.exists_model_of_artinian {A : CommRingCat.{u}} [IsLocalRing A]
    [IsArtinianRing A] [IsAlgClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (F : MarkedCurveFamily (Spec A) n) (hF : F.GenusZero) :
    ∃ (P : PointedPrestableFamily (Spec A) n) (e : yoneda.obj P.total ≅ F.space.left.obj),
      Stack.GenusZero P.toBase ∧ e.hom ≫ F.space.hom.hom = yoneda.map P.toBase ∧
      ∀ j, yoneda.map (P.marking j) ≫ e.hom = (F.marking j).hom := by
  obtain ⟨𝒰, h𝒰⟩ := F.etaleLocally
  have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
    Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint A)
  obtain ⟨Q, c, hc, hcm⟩ := h𝒰 i
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨σ, hσ⟩ := exists_section_of_etale_artinian (𝒰.f i) ⟨x, hx⟩
  obtain ⟨e, hb, hm, E, hE, hEm⟩ := exists_pointed_model_of_section F.space.hom.hom
    (fun j => (F.marking j).hom) (𝒰.f i) σ hσ Q c hc hcm
  exact ⟨Q.pullback σ, e, hF (Spec A) (𝟙 _) inferInstance _ E hE hEm, hb, hm⟩

end HodgeAtoms.Stack
