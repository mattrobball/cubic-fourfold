module

public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.blowup_pullback_last
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_map_smooth
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Functorial
import Hironaka.Scheme.BlowUpSequence.Functoriality
import Hironaka.Scheme.BlowUpSequence.PullbackEraseEmpty
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# The principalization of an invariant ideal commutes with action and projection
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- The action map of a group scheme over `ℂ` is surjective. -/
theorem groupActionMap_surjective (G : Over 𝐒) [GrpObj G] {Y : Scheme} (y : Y ⟶ 𝐒)
    [ModObj G (Over.mk y)] : Function.Surjective (γ[G, Over.mk y]).left := by
  have hsec : lift (1 : Over.mk y ⟶ G) (𝟙 _) ≫ γ[G, Over.mk y] = 𝟙 _ := by
    have h := _root_.one_smul (Over.mk y ⟶ G) (𝟙 (Over.mk y))
    rwa [Hom.smul_def] at h
  intro x
  refine ⟨(lift (1 : Over.mk y ⟶ G) (𝟙 _)).left x, ?_⟩
  change ((lift (1 : Over.mk y ⟶ G) (𝟙 _)).left ≫ (γ[G, Over.mk y]).left) x = x
  rw [← Over.comp_left, hsec]
  rfl

/-- The projection of a product with a group scheme over `ℂ` is surjective. -/
theorem snd_left_surjective (G : Over 𝐒) [GrpObj G] (Y : Over 𝐒) :
    Function.Surjective (snd G Y).left := by
  have hsec : lift (1 : Y ⟶ G) (𝟙 _) ≫ snd G Y = 𝟙 _ := lift_snd _ _
  intro x
  refine ⟨(lift (1 : Y ⟶ G) (𝟙 _)).left x, ?_⟩
  change ((lift (1 : Y ⟶ G) (𝟙 _)).left ≫ (snd G Y).left) x = x
  rw [← Over.comp_left, hsec]
  rfl

/-- Let a smooth, separated, quasi-compact, geometrically irreducible group scheme `G` over `ℂ` act
on a smooth integral variety `Y`, and let `T` be a triple on `Y` with empty boundary and invariant
ideal. Then the pullbacks of the canonical principalization of `T` along the action map and along
the projection of `G ⊗ Y` are the same. -/
theorem exists_isPullback_principalization (G : Over 𝐒) [GrpObj G] [Smooth G.hom]
    [GeometricallyIrreducible G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] {Y : Scheme}
    (y : Y ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Y] [Smooth y] [IsSeparated y] [QuasiCompact y]
    [ModObj G (Over.mk y)] (T : Triple ℂ) (e : T.X.left ≅ Y) (he : e.hom ≫ y = T.X.hom)
    (hE : IsEmpty T.E.ι)
    (hI : (T.I.comap e.inv).comap (γ[G, Over.mk y]).left =
      (T.I.comap e.inv).comap (snd G (Over.mk y)).left) :
    ∃ (P : Scheme) (t : P ⟶ (G ⊗ Over.mk y).left) (La Lq : P ⟶ (Hironaka.Sequence.BP T).last),
      IsPullback La t ((Hironaka.Sequence.BP T).composite ≫ e.hom) (γ[G, Over.mk y]).left ∧
      IsPullback Lq t ((Hironaka.Sequence.BP T).composite ≫ e.hom) (snd G (Over.mk y)).left := by
  let P : Scheme := (G ⊗ Over.mk y).left
  let : P.Over 𝐒 := ⟨(G ⊗ Over.mk y).hom⟩
  have : Smooth (P ↘ 𝐒) := by
    change Smooth (Limits.pullback.fst G.hom y ≫ G.hom)
    infer_instance
  have : QuasiCompact (P ↘ 𝐒) := by
    change QuasiCompact (Limits.pullback.fst G.hom y ≫ G.hom)
    infer_instance
  have : IsSeparated (P ↘ 𝐒) := by
    change IsSeparated (Limits.pullback.fst G.hom y ≫ G.hom)
    infer_instance
  have : AlgebraicGeometry.IsIntegral P := by
    change AlgebraicGeometry.IsIntegral (Limits.pullback G.hom y)
    have : AlgebraicGeometry.IsReduced (Limits.pullback G.hom y) :=
      (Limits.pullback.snd G.hom y).isReduced_of_smooth
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨inferInstance, inferInstance⟩
  have hP : ∃ n : ℕ, SmoothOfRelativeDimension n (P ↘ 𝐒) :=
    Smooth.exists_smoothOfRelativeDimension (P ↘ 𝐒)
  let a : P ⟶ Y := (γ[G, Over.mk y]).left
  let q : P ⟶ Y := (snd G (Over.mk y)).left
  have : Smooth a := groupActionMap_smooth G y
  have : Smooth q := by
    change Smooth (Limits.pullback.snd G.hom y)
    infer_instance
  have hinv : e.inv ≫ T.X.hom = y := by rw [← he, e.inv_hom_id_assoc]
  have hao : (a ≫ e.inv).IsOver 𝐒 := ⟨by
    change (a ≫ e.inv) ≫ T.X.hom = (G ⊗ Over.mk y).hom
    rw [Category.assoc, hinv]
    exact Over.w (γ[G, Over.mk y])⟩
  have hqo : (q ≫ e.inv).IsOver 𝐒 := ⟨by
    change (q ≫ e.inv) ≫ T.X.hom = (G ⊗ Over.mk y).hom
    rw [Category.assoc, hinv]
    exact Over.w (snd G (Over.mk y))⟩
  have hes : Function.Surjective e.inv := e.inv.surjective
  have has : Function.Surjective (a ≫ e.inv) := by
    rw [Scheme.Hom.comp_base]
    exact hes.comp (groupActionMap_surjective G y)
  have hqs : Function.Surjective (q ≫ e.inv) := by
    rw [Scheme.Hom.comp_base]
    exact hes.comp (snd_left_surjective G (Over.mk y))
  have hsa : Smooth (a ≫ e.inv) := inferInstance
  have hsq : Smooth (q ≫ e.inv) := inferInstance
  let T' : Triple ℂ := Triple.pullback T hP (a ≫ e.inv)
  have hTa : T'.IsPullbackOf T (a ≫ e.inv) := Triple.isPullbackOf_pullback T hP (a ≫ e.inv)
  have hTq : T'.IsPullbackOf T (q ≫ e.inv) := by
    refine ⟨HomIsOver.comp_over (f := q ≫ e.inv) (S := 𝐒), ?_, ?_⟩
    · refine hTa.2.1.trans ?_
      exact (Scheme.IdealSheafData.comap_comp T.I a e.inv).trans
        (hI.trans (Scheme.IdealSheafData.comap_comp T.I q e.inv).symm)
    · refine hTa.2.2.trans ?_
      have h : ∀ (f g : P ⟶ T.X.left), T.E.comap f = T.E.comap g := fun f g => by
        have h1 : (fun i => (T.E.component i).comap f) = fun i => (T.E.component i).comap g :=
          funext fun i => hE.elim i
        simp only [Scheme.DivisorFamily.comap, h1]
      exact h _ _
  let ga : T'.X.left ⟶ T.X.left := a ≫ e.inv
  let gq : T'.X.left ⟶ T.X.left := q ≫ e.inv
  have hga : Smooth ga := hsa
  have hgq : Smooth gq := hsq
  obtain ⟨La, hLa⟩ := blowUpSequence_exists_isPullback_last (Hironaka.Sequence.BP T) ga
    (Hironaka.Sequence.BP T') (Hironaka.Sequence.BP_pullback_of_surjective T T' ga has hTa)
  obtain ⟨Lq, hLq⟩ := blowUpSequence_exists_isPullback_last (Hironaka.Sequence.BP T) gq
    (Hironaka.Sequence.BP T') (Hironaka.Sequence.BP_pullback_of_surjective T T' gq hqs hTq)
  have key : ∀ (f : P ⟶ Y), IsPullback (f ≫ e.inv) (𝟙 P) e.hom f := fun f =>
    IsPullback.of_vert_isIso ⟨by rw [Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.id_comp]⟩
  have h1 := hLa.paste_vert (key a)
  have h2 := hLq.paste_vert (key q)
  have h3 : (Hironaka.Sequence.BP T').composite ≫ 𝟙 P = (Hironaka.Sequence.BP T').composite :=
    Category.comp_id _
  exact ⟨_, _, La, Lq,
    (congrArg (fun t => IsPullback La t ((Hironaka.Sequence.BP T).composite ≫ e.hom) a) h3).mp h1,
    (congrArg (fun t => IsPullback Lq t ((Hironaka.Sequence.BP T).composite ≫ e.hom) q) h3).mp h2⟩

end HodgeAtoms
