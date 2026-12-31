module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_intersection.rational_subgroup_intersection.closed_subgroup_pullback"]
theorem closed_subgroup_pullback
    {P Q G : Grp (Over (Spec (CommRingCat.of ℚ)))} (iP : P ⟶ G) (iQ : Q ⟶ G)
    [IsClosedImmersion ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
      Over.forget (Spec (CommRingCat.of ℚ))).map iP)]
    [IsClosedImmersion ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
      Over.forget (Spec (CommRingCat.of ℚ))).map iQ)]
    [IsAffine G.X.left] [QuasiCompact G.X.hom] [LocallyOfFiniteType G.X.hom] :
    IsPullback
        ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
          Over.forget (Spec (CommRingCat.of ℚ))).map (pullback.fst iP iQ))
        ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
          Over.forget (Spec (CommRingCat.of ℚ))).map (pullback.snd iP iQ))
        ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
          Over.forget (Spec (CommRingCat.of ℚ))).map iP)
        ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
          Over.forget (Spec (CommRingCat.of ℚ))).map iQ) ∧
      IsClosedImmersion ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget (Spec (CommRingCat.of ℚ))).map
        (pullback.fst iP iQ ≫ iP)) ∧
      IsAffine (pullback iP iQ).X.left ∧
      QuasiCompact (pullback iP iQ).X.hom ∧
      LocallyOfFiniteType (pullback iP iQ).X.hom := by
  let S := Spec (CommRingCat.of ℚ)
  let F : Grp (Over S) ⥤ Scheme := Grp.forget (Over S) ⋙ Over.forget S
  let R : Grp (Over S) := pullback iP iQ
  have hsq : IsPullback (F.map (pullback.fst iP iQ)) (F.map (pullback.snd iP iQ))
      (F.map iP) (F.map iQ) :=
    (IsPullback.of_hasPullback iP iQ).map F
  have hproj : IsClosedImmersion (F.map (pullback.snd iP iQ)) :=
    MorphismProperty.of_isPullback hsq (inferInstance : IsClosedImmersion (F.map iP))
  have hcomp : IsClosedImmersion ((F.map (pullback.snd iP iQ)) ≫ (F.map iQ)) := by
    infer_instance
  have hclosed : IsClosedImmersion (F.map (pullback.fst iP iQ ≫ iP)) := by
    rw [Functor.map_comp, hsq.w]
    exact hcomp
  let f := F.map (pullback.snd iP iQ ≫ iQ)
  have hclosed' : IsClosedImmersion f := by
    simpa only [f, Functor.map_comp] using hcomp
  have hAffineHom : IsAffineHom f :=
    (isClosedImmersion_iff_isAffineHom.mp hclosed').1
  have := hclosed'
  have hLocallyFinite : LocallyOfFiniteType f :=
    inferInstance
  have hQuasiCompact : QuasiCompact f := by
    have := hAffineHom
    infer_instance
  have hstruct : f ≫ G.X.hom = R.X.hom := by
    change ((Grp.forget (Over S)).map (pullback.snd iP iQ ≫ iQ)).left ≫ G.X.hom = R.X.hom
    exact ((Grp.forget (Over S)).map (pullback.snd iP iQ ≫ iQ)).w
  have hAffine : IsAffine (pullback iP iQ).X.left := by
    change IsAffine (F.obj R)
    have hAffineTarget : IsAffine (F.obj G) := by
      simpa [F] using (inferInstance : IsAffine G.X.left)
    have := hAffineHom
    have := hAffineTarget
    exact isAffine_of_isAffineHom f
  have hQuasiCompactStructure : QuasiCompact (f ≫ G.X.hom) := by
    have hTarget : QuasiCompact G.X.hom := inferInstance
    exact MorphismProperty.comp_mem _ f G.X.hom hQuasiCompact hTarget
  have hLocallyFiniteStructure : LocallyOfFiniteType (f ≫ G.X.hom) := by
    have hTarget : LocallyOfFiniteType G.X.hom := inferInstance
    exact MorphismProperty.comp_mem _ f G.X.hom hLocallyFinite hTarget
  refine ⟨hsq, hclosed, hAffine, ?_, ?_⟩
  · rw [← hstruct]
    exact hQuasiCompactStructure
  · rw [← hstruct]
    exact hLocallyFiniteStructure
