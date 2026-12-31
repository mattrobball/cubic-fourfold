module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
import Hironaka.Scheme.BlowUpSequence.Pullback
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_map_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_smooth_locus_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.action_lift_of_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.blowup_pullback_last

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace
open scoped MonoidalLeftAction

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let a smooth, separated, quasi-compact, geometrically irreducible group scheme over `ℂ` act on an integral complex
variety `Y`. Then Kollár's functorial resolution of `Y` carries an action for which the
resolution morphism is equivariant. -/
@[blueprint "group_functorial_resolution_action_lift"]
theorem groupFunctorialResolutionActionLift (G : Over 𝐒) [GrpObj G] [Smooth G.hom]
    [GeometricallyIrreducible G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] {Y : Scheme} [Y.Over 𝐒]
    [LocallyOfFiniteType (Y ↘ 𝐒)] [QuasiCompact (Y ↘ 𝐒)] [IsSeparated (Y ↘ 𝐒)]
    [AlgebraicGeometry.IsIntegral Y] [ModObj G (Over.mk (Y ↘ 𝐒))] :
    ∃ (actB : ModObj G
        (Over.mk (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ≫ (Y ↘ 𝐒)))),
      letI := actB
      IsModHom G (Over.homMk
        (U := Over.mk (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ≫ (Y ↘ 𝐒)))
        (V := Over.mk (Y ↘ 𝐒)) ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite rfl) := by
  set S := (Hironaka.Resolution.BRFunctor ℂ).seq Y
  have hYre : Y.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral Y
  have : IsIso (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ∣_ (Y ↘ 𝐒).smoothLocus) :=
    Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class Y hYre
  have : CompactSpace Y :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (Y ↘ 𝐒)
  have : AlgebraicGeometry.IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ 𝐒) }
  have : IsSeparated ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite := by
    have : IsGrothendieckProjective ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite :=
      @Scheme.BlowUpSequence.isProjective_composite _ this _
    infer_instance
  have : Smooth (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ≫ (Y ↘ 𝐒)) :=
    Hironaka.Resolution.BR_smooth_last_of_class Y hYre
  have hBred : AlgebraicGeometry.IsReduced ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last :=
    (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ≫ (Y ↘ 𝐒)).isReduced_of_smooth
  have hd0 : Dense ((((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ⁻¹ᵁ
      (Y ↘ 𝐒).smoothLocus : Scheme.Opens _) : Set ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last) := by
    have hη : genericPoint Y ∈ (Y ↘ 𝐒).smoothLocus :=
      (Y ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
    let e := asIso (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ∣_ (Y ↘ 𝐒).smoothLocus)
    have hne : Nonempty ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last := ⟨(e.inv ⟨_, hη⟩).1⟩
    have : AlgebraicGeometry.IsIntegral ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last :=
      isIntegral_blowUpSequence_last Y _ inferInstance inferInstance hne
    exact (Opens.isOpen _).dense ⟨_, (e.inv ⟨_, hη⟩).2⟩
  let P : Scheme := (G ⊗ Over.mk (Y ↘ 𝐒)).left
  let : P.Over 𝐒 := ⟨(G ⊗ Over.mk (Y ↘ 𝐒)).hom⟩
  have : LocallyOfFiniteType (P ↘ 𝐒) := by
    change LocallyOfFiniteType (Limits.pullback.fst G.hom (Y ↘ 𝐒) ≫ G.hom)
    infer_instance
  have : QuasiCompact (P ↘ 𝐒) := by
    change QuasiCompact (Limits.pullback.fst G.hom (Y ↘ 𝐒) ≫ G.hom)
    infer_instance
  have : IsSeparated (P ↘ 𝐒) := by
    change IsSeparated (Limits.pullback.fst G.hom (Y ↘ 𝐒) ≫ G.hom)
    infer_instance
  have : AlgebraicGeometry.IsIntegral P := by
    change AlgebraicGeometry.IsIntegral (Limits.pullback G.hom (Y ↘ 𝐒))
    have : AlgebraicGeometry.IsReduced (Limits.pullback G.hom (Y ↘ 𝐒)) :=
      (Limits.pullback.snd G.hom (Y ↘ 𝐒)).isReduced_of_smooth
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨inferInstance, inferInstance⟩
  have hP : P.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral P
  let a : P ⟶ Y := (γ[G, Over.mk (Y ↘ 𝐒)]).left
  let q : P ⟶ Y := (snd G (Over.mk (Y ↘ 𝐒))).left
  have : a.IsOver 𝐒 := ⟨Over.w (γ[G, Over.mk (Y ↘ 𝐒)])⟩
  have : q.IsOver 𝐒 := ⟨Over.w (snd G (Over.mk (Y ↘ 𝐒)))⟩
  have : Smooth a := groupActionMap_smooth G (Y ↘ 𝐒)
  have : Smooth q := by
    change Smooth (Limits.pullback.snd G.hom (Y ↘ 𝐒))
    infer_instance
  have hqs : Function.Surjective q := by
    change Function.Surjective (Limits.pullback.snd G.hom (Y ↘ 𝐒))
    exact (inferInstance : Surjective (Limits.pullback.snd G.hom (Y ↘ 𝐒))).surj
  have has : Function.Surjective a := by
    have hsec : lift (1 : Over.mk (Y ↘ 𝐒) ⟶ G) (𝟙 _) ≫ γ[G, Over.mk (Y ↘ 𝐒)] = 𝟙 _ := by
      have h := _root_.one_smul (Over.mk (Y ↘ 𝐒) ⟶ G) (𝟙 (Over.mk (Y ↘ 𝐒)))
      rwa [Hom.smul_def] at h
    intro x
    refine ⟨(lift (1 : Over.mk (Y ↘ 𝐒) ⟶ G) (𝟙 _)).left x, ?_⟩
    change ((lift (1 : Over.mk (Y ↘ 𝐒) ⟶ G) (𝟙 _)).left ≫ a) x = x
    rw [← Over.comp_left, hsec]
    rfl
  have hBa := (Hironaka.Resolution.BR_pullback_smooth_of_class Y hYre P hP a).1 has
  have hBq := (Hironaka.Resolution.BR_pullback_smooth_of_class Y hYre P hP q).1 hqs
  obtain ⟨La, hLa⟩ := blowUpSequence_exists_isPullback_last S a _ hBa
  obtain ⟨Lq, hLq⟩ := blowUpSequence_exists_isPullback_last S q _ hBq
  exact exists_action_lift_of_isPullback G (Y ↘ 𝐒) S.composite (Y ↘ 𝐒).smoothLocus hd0
    (groupSmoothLocus_stable G (Y ↘ 𝐒)) _ hLa hLq

end HodgeAtoms
