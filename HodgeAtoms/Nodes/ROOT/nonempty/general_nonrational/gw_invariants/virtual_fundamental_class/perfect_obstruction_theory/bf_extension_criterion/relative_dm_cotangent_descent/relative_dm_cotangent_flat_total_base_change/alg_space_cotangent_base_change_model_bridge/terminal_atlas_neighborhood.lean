module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingChart
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Size.Monomorphism

/-!
# Étale neighbourhoods from an étale atlas over a terminal base

Over a terminal base scheme `S₀`, an étale map `a : h_U ⟶ F₀` from a scheme in the big fppf
site, with a lift `t` of a geometric point `w` of the restricted presheaf, is a small étale
neighbourhood of `w` whose chart scheme is `U` and whose chart point is `t`.
-/

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

/-- Over a terminal base, the Yoneda presheaf of an object of the big fppf site over `S₀`
is the Yoneda presheaf of its scheme, restricted along `toScheme`. -/
private noncomputable def yonedaOverIsoOfIsTerminal
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S₀ : Scheme.{u}} {hS₀ : B.Contains S₀}
    (hterm : IsTerminal S₀) (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀) :
    yoneda.obj T₀ ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙
      yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).obj T₀) :=
  NatIso.ofComponents
    (fun T => Iso.mk (TypeCat.ofHom (fun f =>
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map f))
      (TypeCat.ofHom (fun φ => Over.homMk (ObjectProperty.homMk φ) (by
        apply B.inclusion.map_injective
        change φ ≫ _ = _
        exact hterm.hom_ext _ _)))
      (by ext f; exact Over.OverMorphism.ext rfl) (by ext φ; rfl)) (by
      intro T T' g
      ext f
      exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).map_comp g.unop f)

/-- Over a terminal base `S₀`, a presheaf-étale map `a : h_U ⟶ F₀` from a scheme `U` of the
big fppf site, together with a lift `t : Spec K ⟶ U` of a geometric point `w` of the
restriction of `F₀`, gives a small étale neighbourhood `N` of `w` with chart scheme `U`, chart
point `t`, and chart map given pointwise by `a`. -/
theorem exists_smallEtaleNeighborhood_of_presheafEtale
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S₀ : Scheme.{u}} {hS₀ : B.Contains S₀}
    (hterm : IsTerminal S₀) {U : Scheme.{u}} {F₀ : SchemePresheaf.{u}}
    (a : yoneda.obj U ⟶ F₀) (ha : MorphismProperty.presheaf @Etale a) (hU : B.Contains U)
    (w : Stacks.AlgebraicGeometry.Space.GeometricPoint B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ F₀))
    (t : Spec (CommRingCat.of w.val.carrier) ⟶ U)
    (ht : a.app (op (Spec (CommRingCat.of w.val.carrier))) t = w.val.value) :
    ∃ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood w)
      (hNsch : Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N = U),
      (Stacks.AlgebraicGeometry.Space.chartGeometricPoint N).hom ≫ eqToHom hNsch = t ∧
      ∀ (T : Scheme.{u}) (hT : B.Contains T)
        (s : T ⟶ Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N),
        N.chart.obj.hom.app
          (op (Over.mk (ObjectProperty.homMk (hterm.from T) : B.obj hT ⟶ B.obj hS₀)))
          (Over.homMk (ObjectProperty.homMk s) (by
            apply B.inclusion.map_injective
            change s ≫ _ = _
            exact hterm.hom_ext _ _)) = a.app (op T) (s ≫ eqToHom hNsch) := by
  let yonedaOverIso := yonedaOverIsoOfIsTerminal (B := B) (hS₀ := hS₀) hterm
  let toSch := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀
  let UOver : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
    Over.mk (ObjectProperty.homMk (hterm.from U) : B.obj hU ⟶ B.obj hS₀)
  let eU := yonedaOverIso UOver
  let chartHom : yoneda.obj UOver ⟶ toSch.op ⋙ F₀ := eU.hom ≫ toSch.op.whiskerLeft a
  have hchart : Stacks.AlgebraicGeometry.Space.IsEtaleChart B S₀ hS₀ (toSch.op ⋙ F₀)
      (CostructuredArrow.mk chartHom) := by
    show (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale) toSch).presheaf chartHom
    haveI : (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale) toSch).RespectsIso :=
      MorphismProperty.RespectsIso.mk _ (fun e f hf => by
        show AlgebraicGeometry.Etale (toSch.map (e.hom ≫ f))
        rw [Functor.map_comp]
        haveI : AlgebraicGeometry.Etale (toSch.map f) := hf
        haveI : AlgebraicGeometry.Etale (toSch.map e.hom) := by
          haveI : IsIso (toSch.map e.hom) := Functor.map_isIso _ _
          infer_instance
        infer_instance) (fun e f hf => by
        show AlgebraicGeometry.Etale (toSch.map (f ≫ e.hom))
        rw [Functor.map_comp]
        haveI : AlgebraicGeometry.Etale (toSch.map f) := hf
        haveI : AlgebraicGeometry.Etale (toSch.map e.hom) := by
          haveI : IsIso (toSch.map e.hom) := Functor.map_isIso _ _
          infer_instance
        infer_instance)
    apply MorphismProperty.relative.of_exists
    intro T g
    let g' : yoneda.obj (toSch.obj T) ⟶ F₀ := yonedaEquiv.symm (g.app (op T) (𝟙 T))
    have hg2 : (yonedaOverIso T).hom ≫ toSch.op.whiskerLeft g' = g := by
      ext W f
      show g'.app (op (toSch.obj W.unop)) (toSch.map f) = g.app W f
      have h1 : g'.app (op (toSch.obj W.unop)) (toSch.map f) =
          (toSch.op ⋙ F₀).map f.op (g.app (op T) (𝟙 T)) := rfl
      rw [h1, ← NatTrans.naturality_apply]
      congr 1
    let P₀ := ha.rep.pullback g'
    let fst' : P₀ ⟶ U := ha.rep.fst' g'
    let snd' : P₀ ⟶ toSch.obj T := ha.rep.snd g'
    have hpb' : IsPullback (yoneda.map fst') (yoneda.map snd') a g' :=
      ha.rep.isPullback' g'
    have hmono : Mono (Limits.pullback.lift fst' snd'
        (show fst' ≫ hterm.from U = snd' ≫ hterm.from (toSch.obj T) from hterm.hom_ext _ _)) := by
      refine ⟨fun {Z} x y h => ?_⟩
      have hf : x ≫ fst' = y ≫ fst' := by
        have h := congrArg (· ≫ Limits.pullback.fst (hterm.from U) (hterm.from (toSch.obj T))) h
        rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst] at h
        exact h
      have hs : x ≫ snd' = y ≫ snd' := by
        have h := congrArg (· ≫ Limits.pullback.snd (hterm.from U) (hterm.from (toSch.obj T))) h
        rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd] at h
        exact h
      have hmap : yoneda.map x = yoneda.map y :=
        hpb'.hom_ext (by rw [← Functor.map_comp, ← Functor.map_comp, hf])
          (by rw [← Functor.map_comp, ← Functor.map_comp, hs])
      exact CategoryTheory.Functor.map_injective yoneda hmap
    have hsizeT : Stacks.AlgebraicGeometry.Scheme.size (toSch.obj T) < B.cutoff := T.left.2
    have hsizepb : Stacks.AlgebraicGeometry.Scheme.size
        (Limits.pullback (hterm.from U) (hterm.from (toSch.obj T))) < B.cutoff :=
      Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hU hsizeT
    haveI : Mono (Limits.pullback.lift fst' snd'
        (show fst' ≫ hterm.from U = snd' ≫ hterm.from (toSch.obj T) from hterm.hom_ext _ _)) :=
      hmono
    have hP₀ : B.Contains P₀ :=
      lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono
        (Limits.pullback.lift fst' snd'
          (show fst' ≫ hterm.from U = snd' ≫ hterm.from (toSch.obj T) from hterm.hom_ext _ _)))
        (Stacks.AlgebraicGeometry.Scheme.max_two_pow_mk_size_lt_of_isStrongPrelimit
          B.cutoff_isStrongPrelimit hsizepb)
    let P : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS₀ :=
      Over.mk (ObjectProperty.homMk (snd' ≫ T.hom.hom) : B.obj hP₀ ⟶ B.obj hS₀)
    let eP := yonedaOverIso P
    let eT := yonedaOverIso T
    let homMkOver : P ⟶ UOver := Over.homMk (ObjectProperty.homMk fst') (by
      apply B.inclusion.map_injective
      change fst' ≫ _ = _
      exact hterm.hom_ext _ _)
    let sndOver : P ⟶ T := Over.homMk (ObjectProperty.homMk snd') (by
      apply B.inclusion.map_injective
      change snd' ≫ T.hom.hom = snd' ≫ T.hom.hom
      rfl)
    have htop : yoneda.map homMkOver ≫ eU.hom =
        eP.hom ≫ toSch.op.whiskerLeft (yoneda.map fst') := by
      ext W f
      exact toSch.map_comp f homMkOver
    have hleft : yoneda.map sndOver ≫ eT.hom =
        eP.hom ≫ toSch.op.whiskerLeft (yoneda.map snd') := by
      ext W f
      exact toSch.map_comp f sndOver
    have hwW : toSch.op.whiskerLeft (yoneda.map fst') ≫ toSch.op.whiskerLeft a =
        toSch.op.whiskerLeft (yoneda.map snd') ≫ toSch.op.whiskerLeft g' := by
      rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, hpb'.w]
    have hpbW : IsPullback (toSch.op.whiskerLeft (yoneda.map fst'))
        (toSch.op.whiskerLeft (yoneda.map snd')) (toSch.op.whiskerLeft a)
        (toSch.op.whiskerLeft g') :=
      hpb'.map ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj toSch.op)
    have hsq2 : Square.IsPullback (CategoryTheory.Square.mk (yoneda.map homMkOver)
        (yoneda.map sndOver) chartHom g (by
          calc yoneda.map homMkOver ≫ chartHom
              = (yoneda.map homMkOver ≫ eU.hom) ≫ toSch.op.whiskerLeft a := by
                rw [Category.assoc]
            _ = (eP.hom ≫ toSch.op.whiskerLeft (yoneda.map fst')) ≫
                  toSch.op.whiskerLeft a := by rw [htop]
            _ = eP.hom ≫ (toSch.op.whiskerLeft (yoneda.map fst') ≫
                  toSch.op.whiskerLeft a) := by rw [Category.assoc]
            _ = eP.hom ≫ (toSch.op.whiskerLeft (yoneda.map snd') ≫
                  toSch.op.whiskerLeft g') := by rw [hwW]
            _ = (eP.hom ≫ toSch.op.whiskerLeft (yoneda.map snd')) ≫
                  toSch.op.whiskerLeft g' := by rw [← Category.assoc]
            _ = (yoneda.map sndOver ≫ eT.hom) ≫ toSch.op.whiskerLeft g' := by rw [hleft]
            _ = yoneda.map sndOver ≫ (eT.hom ≫ toSch.op.whiskerLeft g') := by
                rw [Category.assoc]
            _ = yoneda.map sndOver ≫ g := by rw [hg2])) :=
      hpbW.of_iso eP.symm eU.symm eT.symm (Iso.refl _)
        (by
          rw [← cancel_epi eP.hom, ← cancel_mono eU.hom]
          simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id,
            Category.id_comp]
          exact htop.symm)
        (by
          rw [← cancel_epi eP.hom, ← cancel_mono eT.hom]
          simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id,
            Category.id_comp]
          exact hleft.symm)
        (by simp [chartHom]) (by
          simp only [Iso.refl_hom, Category.comp_id]
          show toSch.op.whiskerLeft g' = eT.inv ≫ g
          rw [← hg2]
          simp [Category.assoc])
    refine ⟨P, yoneda.map homMkOver, sndOver, hsq2, ?_⟩
    exact ha.property_snd g'
  let ptOver : w.val.siteObject ⟶ UOver := Over.homMk (ObjectProperty.homMk t) (by
    apply B.inclusion.map_injective
    change t ≫ hterm.from U = _
    exact hterm.hom_ext _ _)
  refine ⟨{ chart := ⟨CostructuredArrow.mk chartHom, hchart⟩
            point := ptOver
            point_comp := ?_ }, rfl, ?_, ?_⟩
  · show (eU.hom ≫ toSch.op.whiskerLeft a).app _ ptOver = w.val.value
    change (ConcreteCategory.hom (a.app (op (Spec (CommRingCat.of w.val.carrier))))) t =
      w.val.value
    exact ht
  · exact Category.comp_id _
  · intro T hT s
    simp only [eqToHom_refl, Category.comp_id]
    rfl

end HodgeAtoms.Stack
