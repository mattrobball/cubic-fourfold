module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.FiniteGroupQuotient
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- Over an affine base, a quasi-compact morphism from an algebraic space
is quasi-compact on some étale presentation: shrink an arbitrary étale
presentation to the finite union of affine opens whose images cover the
compact space of points of the source. -/
@[blueprint "holds_via_some_quasi_compact_affine_base"]
theorem holdsViaSome_quasiCompact_of_isAffine {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hT : IsAffine T) (q : F ⟶ yoneda.obj T) (hF : Spaces.IsAlgebraicSpace F)
    (hq : IsQuasiCompactHom q) : HoldsViaSome @QuasiCompact q := by
  classical
  -- Points of a pullback of presheaves: a common point over two points
  -- mapped to the same point of the base (adapted from the proof of
  -- `exists_point_of_presheaf_isPullback` in the stacks bridge).
  have hexpoint : ∀ {P X Y Z : SchemePresheaf.{u}} {a : P ⟶ X} {b : P ⟶ Y}
      {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (x : Points X) (y : Points Y),
      Points.map f x = Points.map g y →
      ∃ z : Points P, Points.map a z = x ∧ Points.map b z = y := by
    intro P X Y Z a b f g h x y hxy
    obtain ⟨x, rfl⟩ := Points.exists_rep x
    obtain ⟨y, rfl⟩ := Points.exists_rep y
    rw [Points.map_mk, Points.map_mk] at hxy
    obtain ⟨L, hL, l, r, e⟩ := points_mk_eq_iff.mp hxy
    have hw : yonedaEquiv.symm (X.map l.op x.x) ≫ f =
        yonedaEquiv.symm (Y.map r.op y.x) ≫ g := by
      change Z.map l.op (f.app (op x.S) x.x) = Z.map r.op (g.app (op y.S) y.x) at e
      simp only [yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply, e]
    let t := h.lift (yonedaEquiv.symm (X.map l.op x.x))
      (yonedaEquiv.symm (Y.map r.op y.x)) hw
    refine ⟨Points.mk ⟨L, hL, yonedaEquiv t⟩, ?_, ?_⟩
    · rw [Points.map_mk]
      apply Points.sound
      refine ⟨L, hL, 𝟙 _, l, ?_⟩
      simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
      change a.app _ (yonedaEquiv t) = X.map l.op x.x
      rw [← yonedaEquiv_comp,
        show t ≫ a = yonedaEquiv.symm (X.map l.op x.x) from h.lift_fst _ _ _,
        Equiv.apply_symm_apply]
    · rw [Points.map_mk]
      apply Points.sound
      refine ⟨L, hL, 𝟙 _, r, ?_⟩
      simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
      change b.app _ (yonedaEquiv t) = Y.map r.op y.x
      rw [← yonedaEquiv_comp,
        show t ≫ b = yonedaEquiv.symm (Y.map r.op y.x) from h.lift_snd _ _ _,
        Equiv.apply_symm_apply]
  -- The space of points of `F` is compact: test `hq` at the identity of `T`.
  have hcomp : CompactSpace (Points F) := by
    have hc := (isQuasiCompactHom_iff q).mp hq T hT (𝟙 T)
    have e1 : pullback q (yoneda.map (𝟙 T)) ≅ pullback q (𝟙 (yoneda.obj T)) :=
      pullback.congrHom rfl (yoneda.map_id T)
    haveI : IsIso (pullback.fst q (𝟙 (yoneda.obj T))) :=
      (IsPullback.of_hasPullback q (𝟙 (yoneda.obj T))).isIso_fst_of_isIso
    have e2 := asIso (pullback.fst q (𝟙 (yoneda.obj T)))
    haveI := hc
    have he1 := pointsMap_isHomeomorph e1.hom
    have he2 := pointsMap_isHomeomorph e2.hom
    haveI : CompactSpace (Points (pullback q (𝟙 (yoneda.obj T)))) :=
      Function.Surjective.compactSpace he1.continuous he1.surjective
    exact Function.Surjective.compactSpace he2.continuous he2.surjective
  haveI := hcomp
  -- Finite subcover of the compact point space by affine charts of an atlas.
  obtain ⟨U0, a0, ha0⟩ := hF.exists_etaleAtlas
  let 𝒰 := U0.affineCover
  let chart (i : 𝒰.I₀) : yoneda.obj (𝒰.X i) ⟶ F := yoneda.map (𝒰.f i) ≫ a0
  let image (i : 𝒰.I₀) : Set (Points F) :=
    (fun t : U0 => Points.map a0 (schemePoint U0 t)) '' Set.range (𝒰.f i)
  have hopen (i : 𝒰.I₀) : IsOpen (image i) :=
    etale_points_isOpenMap a0 ha0.etale _ (𝒰.f i).opensRange.is_open'
  have hcover : (Set.univ : Set (Points F)) ⊆ ⋃ i, image i := by
    intro pt _
    obtain ⟨x, rfl⟩ := etaleAtlas_points_surjective a0 ha0 pt
    exact Set.mem_iUnion.2 ⟨𝒰.idx x, x, 𝒰.covers x, rfl⟩
  obtain ⟨t, htcover⟩ := isCompact_univ.elim_finite_subcover image hopen hcover
  -- The presenting scheme: the finite coproduct of the selected charts.
  let U' : Scheme.{u} := ∐ fun i : ↥t => 𝒰.X i.1
  let ι' : U' ⟶ U0 := Limits.Sigma.desc (fun i : ↥t => 𝒰.f i.1)
  let a' : yoneda.obj U' ⟶ F := yoneda.map ι' ≫ a0
  haveI : Etale ι' := Stacks.AlgebraicGeometry.etale_sigmaDesc _ (fun i => inferInstance)
  have ha'_etale : MorphismProperty.presheaf (@Etale.{u}) a' := by
    have hstab : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hstab' : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (f := ι') inferInstance) ha0.etale
  -- Surjectivity of base changes of `a'`: every point of `F` over a scheme
  -- point is hit by one of the finitely many selected charts.
  have ha'_surj : MorphismProperty.presheaf (@Surjective.{u}) a' :=
    MorphismProperty.relative_of_snd ha'_etale.rep (fun {W} g => by
    refine ⟨fun w => ?_⟩
    have hpt : ∃ i ∈ t, ∃ x : 𝒰.X i,
        Points.map (chart i) (schemePoint (𝒰.X i) x) = Points.map g (schemePoint W w) := by
      have hmem := htcover (Set.mem_univ (Points.map g (schemePoint W w)))
      obtain ⟨i, hi, _, ⟨y, rfl⟩, hyw⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨i, hi, y, by
        rw [show chart i = yoneda.map (𝒰.f i) ≫ a0 from rfl, pointsMap_comp, schemePoint_map]
        exact hyw⟩
    obtain ⟨i, hi, x, hx⟩ := hpt
    obtain ⟨z, hz1, hz2⟩ := hexpoint (IsPullback.of_hasPullback (chart i) g)
      (schemePoint (𝒰.X i) x) (schemePoint W w) hx
    let j : ↥t := ⟨i, hi⟩
    have hιchart : yoneda.map (Sigma.ι (fun i : ↥t => 𝒰.X i.1) j) ≫ a' = chart i := by
      show yoneda.map (Sigma.ι (fun i : ↥t => 𝒰.X i.1) j) ≫ (yoneda.map ι' ≫ a0) = yoneda.map (𝒰.f i) ≫ a0
      rw [← Category.assoc, ← yoneda.map_comp, Sigma.ι_desc]
    let liftmap : pullback (chart i) g ⟶ pullback a' g :=
      pullback.lift (pullback.fst (chart i) g ≫ yoneda.map (Sigma.ι (fun i : ↥t => 𝒰.X i.1) j))
        (pullback.snd (chart i) g) (by
          rw [Category.assoc, hιchart, pullback.condition])
    let z' : Points (pullback a' g) := Points.map liftmap z
    have hz1' : Points.map (pullback.fst a' g) z' = schemePoint U' (Sigma.ι (fun i : ↥t => 𝒰.X i.1) j x) := by
      show Points.map (pullback.fst a' g) (Points.map liftmap z) = _
      rw [← pointsMap_comp, pullback.lift_fst, pointsMap_comp, hz1, schemePoint_map]
    have hz2' : Points.map (pullback.snd a' g) z' = schemePoint W w := by
      show Points.map (pullback.snd a' g) (Points.map liftmap z) = _
      rw [← pointsMap_comp, pullback.lift_snd, hz2]
    let e := (ha'_etale.rep.isPullback g).isoPullback
    have hschemePoint_surj : Function.Surjective (schemePoint (ha'_etale.rep.pullback g)) := by
      simpa only [pointsMap_id] using
        etaleAtlas_points_surjective (𝟙 (yoneda.obj (ha'_etale.rep.pullback g)))
          (Spaces.EtaleAtlas.of_isIso _)
    obtain ⟨y, hy⟩ := hschemePoint_surj (Points.map e.inv z')
    refine ⟨y, ?_⟩
    apply schemePoint_injective
    calc schemePoint W (ha'_etale.rep.snd g y)
        = Points.map (yoneda.map (ha'_etale.rep.snd g)) (schemePoint _ y) := by
          rw [schemePoint_map]
      _ = Points.map (pullback.snd a' g) z' := by
          have hmap : yoneda.map (ha'_etale.rep.snd g) = e.hom ≫ pullback.snd a' g := by
            simp [e, IsPullback.isoPullback_hom_snd]
          rw [hmap, pointsMap_comp, hy]
          congr 1
          rw [← pointsMap_comp, Iso.inv_hom_id, pointsMap_id]
      _ = schemePoint W w := hz2')
  refine ⟨⟨U', a', ⟨ha'_etale, ha'_surj⟩⟩, ?_⟩
  -- Quasi-compactness of the presenting scheme map: a finite coproduct of
  -- affine charts mapping to the affine scheme `T`.
  have hpre : yoneda.preimage (a' ≫ q) =
      Limits.Sigma.desc (fun i : ↥t => 𝒰.f i.1 ≫ yoneda.preimage (a0 ≫ q)) := by
    have hιg : ι' ≫ yoneda.preimage (a0 ≫ q) =
        Limits.Sigma.desc (fun i : ↥t => 𝒰.f i.1 ≫ yoneda.preimage (a0 ≫ q)) := by
      apply Sigma.hom_ext
      intro i
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    have hpre' : yoneda.preimage (a' ≫ q) = ι' ≫ yoneda.preimage (a0 ≫ q) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage]
      exact Category.assoc _ _ _
    rw [hpre', hιg]
  rw [hpre]
  refine Stacks.AlgebraicGeometry.Space.quasiCompact_sigmaDesc_of_finite _ fun i => ?_
  haveI : IsAffine (𝒰.X i.1) := inferInstance
  haveI : IsAffine T := hT
  infer_instance

end HodgeAtoms.Stack
