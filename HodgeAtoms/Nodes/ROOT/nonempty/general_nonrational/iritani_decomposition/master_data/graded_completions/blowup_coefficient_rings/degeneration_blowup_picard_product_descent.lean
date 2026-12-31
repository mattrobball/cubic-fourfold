module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_local_generator
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.PicardGroup.DescentFromLocalGenerators
import StacksFrontier.CategoryTheory.Limits.IsPullbackOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A line bundle on `X ×_K ℙ¹_K` that is trivial on the generic fibre of the projection to `X`
pulls back from a line bundle on `X`. This is the descent step of
`degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_descent"]
theorem degenerationBlowupPicardProductDescent
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    (L : LineBundleClass ((X ⊗ Pline[S[K]]).left))
    (hgen : LineBundleClass.pullback
      (pullback.fst (fst X Pline[S[K]]).left
        (X.left.fromSpecStalk (genericPoint ↥X.left))) L = 1) :
    ∃ M : InvertibleSheaf X.left,
      L = LineBundleClass.pullback (fst X Pline[S[K]]).left (LineBundleClass.mk M) := by
  -- The product `Y = X × ℙ¹` identified over `X` with `projectiveSpaceOver 1 X.left`.
  have h1 : IsPullback (fst X Pline[S[K]]).left (snd X Pline[S[K]]).left
      X.hom (ProjectiveSpace.toBase (Fin 2) S[K]) :=
    IsPullback.of_hasPullback _ _
  have h2 : IsPullback (ProjectiveSpace.toBase (Fin 2) S[K])
      (pullback.snd (terminal.from S[K]) _) (terminal.from S[K]) _ :=
    IsPullback.of_hasPullback _ _
  have hpaste := h1.paste_vert h2
  have hpaste' : IsPullback (fst X Pline[S[K]]).left
      ((snd X Pline[S[K]]).left ≫ pullback.snd (terminal.from S[K]) _)
      (terminal.from X.left) (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) :=
    (Stacks.CategoryTheory.IsPullback.of_eq hpaste) rfl rfl (terminal.hom_ext _ _) rfl
  set e : (X ⊗ Pline[S[K]]).left ≅ Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left :=
    hpaste'.isoPullback with hedef
  have he_over : e.hom ≫ pullback.fst (terminal.from X.left)
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) =
      (fst X Pline[S[K]]).left :=
    hpaste'.isoPullback_hom_fst
  have he_over' : e.hom ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left ↘ X.left) =
      (fst X Pline[S[K]]).left := he_over
  obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective L
  set Lp : InvertibleSheaf (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left) :=
    (InvertibleSheaf.pullback e.inv).obj N with hLpdef
  -- TauCeti invertibility of `Lp` gives Stacks invertibility, via finite locally free rank one.
  have hLpS : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left).presheaf
      (Stacks.AlgebraicGeometry.Scheme.ringCatIsSheaf (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left)) Lp.obj :=
    invertibleSheafStacksIsInvertible Lp
  -- Transport the generic-fibre triviality to `projectiveSpaceOver`.
  set ηmap : Spec (X.left.presheaf.stalk (genericPoint ↥X.left)) ⟶ X.left :=
    X.left.fromSpecStalk (genericPoint ↥X.left) with hηmapdef
  have hTauGen0 : LineBundleClass.pullback (pullback.fst (fst X Pline[S[K]]).left ηmap)
      (LineBundleClass.mk N) = 1 := by
    have h := hgen
    rw [← hN] at h
    exact h
  have hGb : IsPullback (pullback.fst (fst X Pline[S[K]]).left ηmap)
      (pullback.snd (fst X Pline[S[K]]).left ηmap) (fst X Pline[S[K]]).left ηmap :=
    IsPullback.of_hasPullback _ _
  have hPast : IsPullback (pullback.fst (fst X Pline[S[K]]).left ηmap ≫ e.hom)
      (pullback.snd (fst X Pline[S[K]]).left ηmap)
      (pullback.fst (terminal.from X.left) (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)))
      ηmap :=
    hGb.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simpa using he_over.symm) (by simp)
  have hP := Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap 1 ηmap
  set eη : pullback (fst X Pline[S[K]]).left ηmap ≅
      Stacks.AlgebraicGeometry.projectiveSpaceOver 1 (Spec (X.left.presheaf.stalk (genericPoint ↥X.left))) :=
    hPast.isoPullback.trans hP.isoPullback.symm with heηdef
  have hcomm : eη.hom ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap =
      pullback.fst (fst X Pline[S[K]]).left ηmap ≫ e.hom := by
    have h1' : eη.hom ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap =
        hPast.isoPullback.hom ≫ pullback.fst
          (pullback.fst (terminal.from X.left)
            (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1))) ηmap := by
      rw [heηdef, Iso.trans_hom, Iso.symm_hom, Category.assoc, hP.isoPullback_inv_fst]
    rw [h1', hPast.isoPullback_hom_fst]
  have hφe : Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap ≫ e.inv =
      eη.inv ≫ pullback.fst (fst X Pline[S[K]]).left ηmap := by
    have h2' := congrArg (fun t => eη.inv ≫ t ≫ e.inv) hcomm
    simpa [Category.assoc] using h2'
  have hTauGen : LineBundleClass.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap)
      (LineBundleClass.mk Lp) = 1 := by
    have hLpClass : LineBundleClass.mk Lp =
        LineBundleClass.pullback e.inv (LineBundleClass.mk N) := by
      rw [hLpdef, LineBundleClass.pullback_mk]
    rw [hLpClass, LineBundleClass.pullback_comp, hφe,
      ← LineBundleClass.pullback_comp, hTauGen0, LineBundleClass.pullback_one]
  have hgenS : Stacks.SheafOfModules.pullbackPicardHom (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap)
      ((Stacks.AlgebraicGeometry.Scheme.picardClass (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left)) Lp.obj hLpS) = 0 := by
    rw [Stacks.SheafOfModules.pullbackPicardHom_picardClass
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap) Lp.obj hLpS,
      Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap) Lp.obj hLpS]
    obtain ⟨i1⟩ := (LineBundleClass.mk_eq_one_iff
      (L := (InvertibleSheaf.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOverMap 1 ηmap)).obj Lp)).mp
      (by rw [← LineBundleClass.pullback_mk]; exact hTauGen)
    exact ⟨i1⟩
  -- Local generators at every point, then the Stacks descent.
  have hloc : ∀ x : X.left, ∃ W : X.left.Opens, x ∈ W ∧
      (∀ A : X.left.Opens, A ≤ W →
        Function.Bijective (((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left) ↘ X.left).app A).hom) ∧
      Nonempty (Stacks.SheafOfModules.GeneratorSections
        (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left).toRingedSpace Lp.obj
        (((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left) ↘ X.left) ⁻¹ᵁ W)) :=
    fun x => degenerationBlowupPicardProductLocalGenerator X.hom Lp.obj hLpS hgenS x
  obtain ⟨Mst, hMst, hEq⟩ :=
    Stacks.PicardGroup.exists_pullbackPicardClass_eq_of_generators
      (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left ↘ X.left) Lp.obj hLpS hloc
  -- Stacks invertibility of the descended module gives a TauCeti invertible sheaf.
  have hMtauInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left Mst := by
    obtain ⟨q, hlocf, heq⟩ :=
      ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
        X.left Mst).mp hMst).exists_isFiniteLocallyFreeOfRankData
    exact ⟨⟨q, hlocf, fun i => ⟨(heq i).some.symm 0⟩,
      fun i => ⟨fun a b => (heq i).some.injective (Subsingleton.elim _ _)⟩⟩⟩
  set Mtau : InvertibleSheaf X.left := ⟨Mst, hMtauInv⟩ with hMtaudef
  have hclassP : LineBundleClass.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left ↘ X.left)
      (LineBundleClass.mk Mtau) = LineBundleClass.mk Lp := by
    rw [LineBundleClass.pullback_mk]
    apply LineBundleClass.mk_eq_mk_iff.mpr
    haveI := hMst
    have hpullInv := Stacks.RingedSpace.modulePullback_isInvertible
      ((Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left ↘ X.left).toLRSHom.toShHom) Mst
    rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ Mst hMst hpullInv] at hEq
    obtain ⟨i1⟩ := (Stacks.AlgebraicGeometry.Scheme.picardClass_eq_iff _ _ _ _ _).mp hEq
    exact ⟨i1⟩
  refine ⟨Mtau, ?_⟩
  have step1 : LineBundleClass.pullback e.hom (LineBundleClass.mk Lp) =
      LineBundleClass.mk N := by
    rw [hLpdef, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      Iso.hom_inv_id, LineBundleClass.pullback_id]
  have step2 : LineBundleClass.pullback e.hom (LineBundleClass.mk Lp) =
      LineBundleClass.pullback (fst X Pline[S[K]]).left (LineBundleClass.mk Mtau) := by
    rw [← hclassP, LineBundleClass.pullback_comp, he_over']
  rw [← hN, ← step1]
  exact step2

end HodgeAtoms.BlowupCoefficientRings
