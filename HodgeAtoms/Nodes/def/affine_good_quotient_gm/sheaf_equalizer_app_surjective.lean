module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

public section

open CategoryTheory Opposite Limits

namespace HodgeAtoms

universe u

/-- For sheaves of commutative rings `H G` on `X` and `a b : H ⟶ G`, the sectionwise component
over an open `U` of the inclusion `equalizer a b ⟶ H` is surjective onto the sections `s` of `H`
over `U` with `a.app U s = b.app U s`. -/
@[blueprint "def.affine_good_quotient_gm.sheaf_equalizer_app_surjective"]
theorem sheaf_equalizer_app_surjective
    {X : TopCat.{u}} (H G : TopCat.Sheaf.{u, u, u + 1} CommRingCat.{u} X) (a b : H ⟶ G)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) (s : H.obj.obj U)
    (hs : (a.hom.app U) s = (b.hom.app U) s) :
    ∃ u : (Limits.equalizer a b).obj.obj U,
      (Limits.equalizer.ι a b).hom.app U u = s := by
  let F : WalkingParallelPair ⥤ TopCat.Sheaf CommRingCat X := parallelPair a b
  let S : TopCat.Sheaf CommRingCat X ⥤ (TopologicalSpace.Opens X)ᵒᵖ ⥤ CommRingCat :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat
  let E : TopCat.Sheaf CommRingCat X ⥤ CommRingCat :=
    S ⋙
      (evaluation ((TopologicalSpace.Opens X)ᵒᵖ) CommRingCat).obj U
  letI : PreservesLimit F S := inferInstance
  letI : PreservesLimitsOfShape WalkingParallelPair
      ((evaluation ((TopologicalSpace.Opens X)ᵒᵖ) CommRingCat).obj U) := inferInstance
  letI : PreservesLimit (F ⋙ S)
      ((evaluation ((TopologicalSpace.Opens X)ᵒᵖ) CommRingCat).obj U) :=
    PreservesLimitsOfShape.preservesLimit
      (K := F ⋙ S)
      (F := (evaluation ((TopologicalSpace.Opens X)ᵒᵖ) CommRingCat).obj U)
  letI : PreservesLimit F E := inferInstance
  let hLim : IsLimit (E.mapCone (limit.cone F)) := isLimitOfPreserves E (limit.isLimit F)
  let P := F ⋙ E
  let e : P ≅ parallelPair (P.map WalkingParallelPairHom.left)
      (P.map WalkingParallelPairHom.right) :=
    diagramIsoParallelPair P
  let c' : Fork (P.map WalkingParallelPairHom.left) (P.map WalkingParallelPairHom.right) :=
    CommRingCat.equalizerFork (P.map WalkingParallelPairHom.left) (P.map WalkingParallelPairHom.right)
  let c : Cone P := { pt := c'.pt, π := c'.π ≫ e.inv }
  let x : c'.pt := ⟨s, hs⟩
  refine ⟨(hLim.lift c) x, ?_⟩
  have hx : (E.map ((limit.cone F).π.app WalkingParallelPair.zero)) ((hLim.lift c) x) = s := by
    have hι : c'.ι x = s := Subring.subtype_apply x
    have hfac := congrArg (fun f => f x) (hLim.fac c WalkingParallelPair.zero)
    have hfac' := hfac.trans (by simpa [c, e] using hι)
    simpa [P] using hfac'
  rw [limit.cone_π] at hx
  simpa [E, F, S] using hx

end HodgeAtoms
