module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.PresheafOfLocalLifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.affine_of_nilpotent_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.formally_smooth_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.formally_smooth_lift_of_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.nilpotent_closed_immersion_of_cartesian
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

universe u

/-- The local-lift presheaf for a smooth scheme over any scheme `S` is nonempty on every
affine scheme chart of a nilpotent thickening of algebraic spaces over `S`. -/
theorem localLiftsExistOverScheme
    {S : Scheme.{u}}
    {C₀ C : Over (AlgSpace.ofScheme.obj S)} {Y : Scheme.{u}}
    (q : Y ⟶ S) [Smooth q]
    (f : C₀ ⟶ Over.mk (AlgSpace.ofScheme.map q)) (j : C₀ ⟶ C)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let invariance := Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let lift := Classical.choose invariance
    let v := Classical.choose (Classical.choose_spec invariance)
    let v' := Classical.choose (Classical.choose_spec (Classical.choose_spec invariance))
    let comparisons := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec invariance))
    let comparison := Classical.choose comparisons
    let squares := (Classical.choose_spec comparisons).2.2.1
    let overV := Over.lift _ (v ≫ (Functor.const _).map C₀.hom)
    let overV' := Over.lift _ (v' ≫ (Functor.const _).map C.hom)
    let vOver : overV ⟶ (Functor.const _).obj C₀ :=
      { app U := Over.homMk (v.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v.naturality i) }
    let comparisonOver : overV ⟶ lift.functor ⋙ overV' :=
      { app U := Over.homMk (comparison.app U) (by
          change comparison.app U ≫ (v'.app (lift.functor.obj U) ≫ C.hom) =
            v.app U ≫ C₀.hom
          rw [← Category.assoc, (squares U).w, Category.assoc, j.w])
        naturality _ _ i := Over.OverMorphism.ext (comparison.naturality i) }
    let localLifts := presheafOfLocalLifts (vOver ≫ (Functor.const _).map f) comparisonOver
    ∀ U, IsAffine (Stack.SchemeChartEtaleObjectData.U U) →
      Nonempty (localLifts.obj (Opposite.op U)) := by
  intro invariance lift v v' comparisons comparison squares overV overV' vOver comparisonOver
    localLifts U hU
  -- the chart isomorphisms
  set chU : U.object.V ≅ AlgSpace.ofScheme.obj U.U := U.chart with hchU
  set chW : (lift.functor.obj U).object.V ≅ AlgSpace.ofScheme.obj (lift.functor.obj U).U :=
    (lift.functor.obj U).chart with hchW
  -- the scheme morphism underlying the comparison of charts
  set i : U.U ⟶ (lift.functor.obj U).U :=
    AlgSpace.ofScheme.preimage (chU.inv ≫ comparison.app U ≫ chW.hom) with hi
  have hi_map : AlgSpace.ofScheme.map i = chU.inv ≫ comparison.app U ≫ chW.hom :=
    AlgSpace.ofScheme.map_preimage _
  set vmap : AlgSpace.ofScheme.obj U.U ⟶ C₀.left := chU.inv ≫ v.app U with hvmap
  set v'map : AlgSpace.ofScheme.obj (lift.functor.obj U).U ⟶ C.left :=
    chW.inv ≫ v'.app (lift.functor.obj U) with hv'map
  set g0 : U.U ⟶ Y := AlgSpace.ofScheme.preimage (vmap ≫ f.left) with hg0
  have hg0_map : AlgSpace.ofScheme.map g0 = vmap ≫ f.left :=
    AlgSpace.ofScheme.map_preimage _
  set hR : (lift.functor.obj U).U ⟶ S :=
    AlgSpace.ofScheme.preimage (v'map ≫ C.hom) with hhR
  have hhR_map : AlgSpace.ofScheme.map hR = v'map ≫ C.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hw : comparison.app U ≫ v'.app (lift.functor.obj U) = v.app U ≫ j.left := (squares U).w
  have fw : f.left ≫ AlgSpace.ofScheme.map q = C₀.hom := f.w
  have jw : j.left ≫ C.hom = C₀.hom := j.w
  have hPB : IsPullback (AlgSpace.ofScheme.map i) vmap v'map j.left :=
    (squares U).of_iso (fst' := AlgSpace.ofScheme.map i) (snd' := vmap) (f' := v'map)
      (g' := j.left) chU chW (Iso.refl C₀.left) (Iso.refl C.left)
      (by rw [hi_map, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      (by
        rw [hvmap]
        show v.app U ≫ 𝟙 _ = chU.hom ≫ chU.inv ≫ v.app U
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id])
      (by
        rw [hv'map]
        show v'.app (lift.functor.obj U) ≫ 𝟙 _ = chW.hom ≫ chW.inv ≫ v'.app (lift.functor.obj U)
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id])
      (by show j.left ≫ 𝟙 _ = 𝟙 _ ≫ j.left; rw [Category.comp_id, Category.id_comp])
  obtain ⟨hCI, hNil⟩ :=
    nilpotent_closed_immersion_of_cartesian j.left hj vmap v'map i hPB
  haveI := hCI
  haveI := hU
  have hAffW := affine_of_nilpotent_closed_immersion i hNil
  haveI := hAffW
  haveI := formally_smooth_of_smooth q
  have hcomp : g0 ≫ q = i ≫ hR := by
    apply AlgSpace.ofScheme.map_injective
    have h1 : AlgSpace.ofScheme.map (g0 ≫ q) = vmap ≫ C₀.hom := by
      rw [Functor.map_comp, hg0_map, Category.assoc, fw]
    have h2 : AlgSpace.ofScheme.map (i ≫ hR) = vmap ≫ C₀.hom := by
      rw [Functor.map_comp, hi_map, hhR_map, hv'map]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hvmap,
        reassoc_of% hw, jw]
    rw [h1, h2]
  obtain ⟨l, hli, hlq⟩ :=
    formally_smooth_lift_of_nilpotent q i hNil g0 hR hcomp
  have hq : (Over.mk (AlgSpace.ofScheme.map q)).hom = AlgSpace.ofScheme.map q := rfl
  have hU' : ((lift.functor ⋙ overV').obj (Opposite.unop (Opposite.op U))).hom =
      v'.app (lift.functor.obj U) ≫ C.hom := rfl
  -- build the local lift over the lifted chart and prove it satisfies the restriction condition
  refine ⟨Over.homMk (chW.hom ≫ AlgSpace.ofScheme.map l) ?_, ?_⟩
  · rw [hq, hU']
    calc (chW.hom ≫ AlgSpace.ofScheme.map l) ≫ AlgSpace.ofScheme.map q
        = chW.hom ≫ (AlgSpace.ofScheme.map l ≫ AlgSpace.ofScheme.map q) :=
          Category.assoc _ _ _
      _ = chW.hom ≫ AlgSpace.ofScheme.map (l ≫ q) := by rw [← Functor.map_comp]
      _ = chW.hom ≫ AlgSpace.ofScheme.map hR := by rw [hlq]
      _ = chW.hom ≫ (v'map ≫ C.hom) := by rw [hhR_map]
      _ = chW.hom ≫ ((chW.inv ≫ v'.app (lift.functor.obj U)) ≫ C.hom) := by rw [hv'map]
      _ = v'.app (lift.functor.obj U) ≫ C.hom := by
          rw [Category.assoc chW.inv (v'.app (lift.functor.obj U)) (C.hom),
            Iso.hom_inv_id_assoc]
  · apply Over.OverMorphism.ext
    change comparison.app U ≫ chW.hom ≫ AlgSpace.ofScheme.map l = v.app U ≫ f.left
    have hcomp2 : comparison.app U ≫ chW.hom = chU.hom ≫ AlgSpace.ofScheme.map i := by
      rw [hi_map]; simp only [Iso.hom_inv_id_assoc]
    rw [reassoc_of% hcomp2, ← Functor.map_comp, hli, hg0_map]
    simp only [Category.assoc, hvmap, Iso.hom_inv_id_assoc]

/-- The local-lift presheaf for a smooth scheme over `Spec R` is nonempty on every affine
scheme chart of a nilpotent thickening of algebraic spaces over `Spec R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.local_lifts_exist"]
theorem localLiftsExist
    {R : Type u} [CommRing R]
    {C₀ C : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))} {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (f : C₀ ⟶ Over.mk (AlgSpace.ofScheme.map q)) (j : C₀ ⟶ C)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let invariance := Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let lift := Classical.choose invariance
    let v := Classical.choose (Classical.choose_spec invariance)
    let v' := Classical.choose (Classical.choose_spec (Classical.choose_spec invariance))
    let comparisons := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec invariance))
    let comparison := Classical.choose comparisons
    let squares := (Classical.choose_spec comparisons).2.2.1
    let overV := Over.lift _ (v ≫ (Functor.const _).map C₀.hom)
    let overV' := Over.lift _ (v' ≫ (Functor.const _).map C.hom)
    let vOver : overV ⟶ (Functor.const _).obj C₀ :=
      { app U := Over.homMk (v.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v.naturality i) }
    let comparisonOver : overV ⟶ lift.functor ⋙ overV' :=
      { app U := Over.homMk (comparison.app U) (by
          change comparison.app U ≫ (v'.app (lift.functor.obj U) ≫ C.hom) =
            v.app U ≫ C₀.hom
          rw [← Category.assoc, (squares U).w, Category.assoc, j.w])
        naturality _ _ i := Over.OverMorphism.ext (comparison.naturality i) }
    let localLifts := presheafOfLocalLifts (vOver ≫ (Functor.const _).map f) comparisonOver
    ∀ U, IsAffine (Stack.SchemeChartEtaleObjectData.U U) →
      Nonempty (localLifts.obj (Opposite.op U)) := by
  exact localLiftsExistOverScheme q f j hj

end HodgeAtoms
