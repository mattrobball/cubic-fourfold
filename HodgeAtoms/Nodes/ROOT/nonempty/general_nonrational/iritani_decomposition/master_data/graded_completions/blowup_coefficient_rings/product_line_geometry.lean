module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.ProjectiveLineBridge
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ProjectiveLineIntegral
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuasiProjectiveRegularSurface
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic
import StacksFrontier.CategoryTheory.Limits.IsPullbackOfEq
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusChangeOfBase

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- For `X` smooth, integral, separated and quasi-compact over a field `K`, the product
`Y = X ×_K ℙ¹_K` is integral, smooth over `K`, and Noetherian. -/
@[blueprint "product_line_geometry"]
theorem productLineGeometry
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    AlgebraicGeometry.IsIntegral (X ⊗ Pline[S[K]]).left ∧ Smooth (X ⊗ Pline[S[K]]).hom ∧
      AlgebraicGeometry.IsNoetherian (X ⊗ Pline[S[K]]).left := by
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
  have hIntProj : AlgebraicGeometry.IsIntegral (Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left) :=
    IsIntegral.of_isIso
      (Stacks.AlgebraicGeometry.ProjectiveLineBridge.relativeProjectiveLineIsoProjectiveSpaceOver X.left).hom
  have he : (X ⊗ Pline[S[K]]).left ≅ Stacks.AlgebraicGeometry.projectiveSpaceOver 1 X.left := hpaste'.isoPullback
  have hInt : AlgebraicGeometry.IsIntegral (X ⊗ Pline[S[K]]).left := IsIntegral.of_isIso he.inv
  have hYhom : (X ⊗ Pline[S[K]]).hom =
      hpaste'.isoPullback.hom ≫ pullback.fst (terminal.from X.left)
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) ≫ X.hom :=
    ((hpaste'.isoPullback_hom_fst_assoc X.hom).trans
      (Over.w (fst X Pline[S[K]]))).symm
  have hSmooth : Smooth (X ⊗ Pline[S[K]]).hom := by
    rw [hYhom]
    have hs_fst : Smooth (pullback.fst (terminal.from X.left)
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1))) :=
      Stacks.AlgebraicGeometry.projectiveSpaceOver.smooth 1 X.left
    have hs2 : Smooth (pullback.fst (terminal.from X.left)
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) ≫ X.hom) :=
      @smooth_comp _ _ _ _ _ hs_fst inferInstance
    exact (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff _ _).mpr hs2
  have hNoeth : AlgebraicGeometry.IsNoetherian (X ⊗ Pline[S[K]]).left := by
    have := hSmooth
    have : QuasiCompact (fst X Pline[S[K]]).left := by
      change QuasiCompact (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    have : QuasiCompact (X ⊗ Pline[S[K]]).hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    exact Stacks.AlgebraicGeometry.isNoetherian_of_finiteType (X ⊗ Pline[S[K]]).hom
  exact ⟨hInt, hSmooth, hNoeth⟩

end HodgeAtoms.BlowupCoefficientRings
