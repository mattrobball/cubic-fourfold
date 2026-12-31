module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.space_representation
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.def.stack_layer.etale_presentation
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Presentation-scheme hit for a point of a representing algebraic space given by an
isomorphism over a scheme `L`: if `f : L ⟶ U` and `g : L ⟶ T` become isomorphic in the
target stack over `L`, the corresponding point of the representing space
(`SpaceRep.pointOf`) is hit, under the projections of any étale presentation scheme, by a
point over `f l₀` and `g l₀` at any `l₀ : L`. Route: the point of the representing space
lies over `f` and `g` under the two projections (`SpaceRep.toSource_app`,
`SpaceRep.toBase_app`, and `SpaceRep.pointOf_eq_iff` identifying the first components in
the discrete scheme fibres); the presentation pullback along that point is surjective
(`EtaleAtlas.surjective_snd`), giving the point of the presentation scheme. Searched
`SpaceRep.pointOf`, `pointOf_eq_iff`, `EtaleAtlas.surjective`; no packaged statement in
this form was found, so it is proved here. -/
@[blueprint "space_rep_presentation_hit_of_iso"]
theorem spaceRep_presentation_hit_of_iso {G : SchPseudofunctor.{u}} {U T L : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (πet : EtalePresentation R.space)
    (f : L ⟶ U) (g : L ⟶ T)
    (e : Nonempty ((a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
      (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk g))))
    (l₀ : L) :
    ∃ p : πet.U, yoneda.preimage (πet.a ≫ R.toSource) p = f l₀ ∧
      yoneda.preimage (πet.a ≫ R.toBase) p = g l₀ := by
  obtain ⟨e⟩ := e
  let c : CategoricalPullback (a.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk f), ULift.up (Discrete.mk g), e⟩
  let y : R.space.obj (op L) := R.pointOf c
  have e2 : Nonempty (c ≅ R.objOf y) :=
    R.pointOf_eq_iff.mp (by rw [R.pointOf_objOf])
  obtain ⟨e2⟩ := e2
  have hfst : (R.objOf y).fst = ULift.up (Discrete.mk f) := by
    have h := (CategoricalPullback.π₁ _ _).mapIso e2
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom h.inv
  have hsnd : (R.objOf y).snd = ULift.up (Discrete.mk g) := by
    have h := (CategoricalPullback.π₂ _ _).mapIso e2
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom h.inv
  have hsrc : R.toSource.app (op L) y = f := by
    rw [SpaceRep.toSource_app, ← SpaceRep.objOf_eq, hfst]
    rfl
  have hbase : R.toBase.app (op L) y = g := by
    rw [SpaceRep.toBase_app, hsnd]
    rfl
  let hr := πet.isEtaleAtlas.relativelyRepresentable
  let W := hr.pullback (yonedaEquiv.symm y)
  let fst' : W ⟶ πet.U := hr.fst' _
  let snd : W ⟶ L := hr.snd _
  have hPB : IsPullback (yoneda.map fst') (yoneda.map snd) πet.a (yonedaEquiv.symm y) :=
    hr.isPullback' _
  have hs : Surjective snd := πet.isEtaleAtlas.surjective_snd _
  obtain ⟨w, hw⟩ := @Scheme.Hom.surjective _ _ snd hs l₀
  refine ⟨fst' w, ?_, ?_⟩
  · have hmap : fst' ≫ yoneda.preimage (πet.a ≫ R.toSource) = snd ≫ f := by
      have key : yoneda.map (fst' ≫ yoneda.preimage (πet.a ≫ R.toSource)) =
          yoneda.map (snd ≫ f) := by
        rw [Functor.map_comp, Functor.map_preimage yoneda (πet.a ≫ R.toSource), Functor.map_comp,
          ← CategoryTheory.Category.assoc, hPB.w, CategoryTheory.Category.assoc]
        congr 1
        have h2 : yonedaEquiv (yonedaEquiv.symm y ≫ R.toSource) =
            yonedaEquiv (yoneda.map f) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hsrc]
        exact yonedaEquiv.injective h2
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    have hpt := congrArg (fun φ : W ⟶ U => φ w) hmap
    simpa [Scheme.Hom.comp_apply, hw] using hpt
  · have hmap : fst' ≫ yoneda.preimage (πet.a ≫ R.toBase) = snd ≫ g := by
      have key : yoneda.map (fst' ≫ yoneda.preimage (πet.a ≫ R.toBase)) =
          yoneda.map (snd ≫ g) := by
        rw [Functor.map_comp, Functor.map_preimage yoneda (πet.a ≫ R.toBase), Functor.map_comp,
          ← CategoryTheory.Category.assoc, hPB.w, CategoryTheory.Category.assoc]
        congr 1
        have h2 : yonedaEquiv (yonedaEquiv.symm y ≫ R.toBase) =
            yonedaEquiv (yoneda.map g) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hbase]
        exact yonedaEquiv.injective h2
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    have hpt := congrArg (fun φ : W ⟶ T => φ w) hmap
    simpa [Scheme.Hom.comp_apply, hw] using hpt

end HodgeAtoms.Stack
