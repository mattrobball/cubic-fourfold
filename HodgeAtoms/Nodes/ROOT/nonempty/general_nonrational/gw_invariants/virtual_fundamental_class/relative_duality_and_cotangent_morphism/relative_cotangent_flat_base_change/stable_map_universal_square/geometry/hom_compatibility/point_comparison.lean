module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.cover_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.cover_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.representing_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.restrict_family

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {n : ℕ}
  (iB : prestableCurveStack n S ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
  (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
  (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))
  {Y : Scheme.{0}} {sY : Y ⟶ S}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  (iM : P.fullsubcategory ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
  (hM : IsSliceInclusion.{1, 0, 0, 1} P.fullsubcategory iM)
  (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
  {T : Scheme.{0}}
  (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
  (R : SpaceRep p t) (H : Over (yoneda.obj T))
  (ρ : ∀ V : Over T, ((Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ H) →
    (pullback (yoneda.map V.hom) (MarkedCurveSections.familyOf
      (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)).space.hom.hom ⟶ yoneda.obj Y))
  (ρinj : ∀ V, Function.Injective (ρ V))
  (j : Over.mk R.toBase ⟶ H)
  (hj : ∀ (V : Over T)
    (x : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase)
    (k : V.left ⟶ S) (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
      ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩).fst),
    ρ V (x ≫ j) = liftCurveMap P p₀ mp iM iB p bCurve ib ip t ⟨⟨𝟙 T⟩⟩ V.hom _
      (spaceRep_test_snd R V x) k u e)

include hB hM hj in
/-- If the maps to `Y` attached to the points of the space representing the 2-fibre product are read
injectively in a space `H` over `T`, the resulting morphism to `H` is a monomorphism. -/
theorem mono_of_point_comparison : Mono j.left := by
  refine mono_left_of_tests j fun V x x' h => ?_
  obtain ⟨k, u, ⟨e⟩⟩ := exists_sliceLift iM hM
    ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩).fst
  obtain ⟨k', u', ⟨e'⟩⟩ := exists_sliceLift iM hM
    ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x'.left⟩⟩).fst
  have hk := sliceLift_base_of_fibre iM iB hB p₀ p ip t ⟨⟨𝟙 T⟩⟩ V.hom _
    (spaceRep_test_snd R V x) k u e
  have hk' := sliceLift_base_of_fibre iM iB hB p₀ p ip t ⟨⟨𝟙 T⟩⟩ V.hom _
    (spaceRep_test_snd R V x') k' u' e'
  obtain rfl : k' = k := hk'.symm.trans hk
  exact spaceRep_point_ext iB hB bCurve ib P p₀ mp iM p ip t R V x x' k' u u' e e'
    ((hj V x k' u e).symm.trans ((congrArg (ρ V) h).trans (hj V x' k' u' e')))

include hB hM hj ρinj in
/-- With the same data, let `P` descend along surjections of the base, and let the maps read from
points of `H` lie over `S` and be compatible with restriction. Then a point of `H` over `T'` comes
from the space representing the 2-fibre product as soon as its restriction along a surjection
`i : T₀ ⟶ T'` does. -/
theorem exists_lift_of_point_comparison (hH : IsAlgebraicSpace H.left)
    (hG : ∀ W : Scheme.{0}, IsGroupoid ((sliceExtension (prestableCurveStack n S)).obj ⟨op W⟩))
    (hPs : ∀ {A A' : Over S} (g : A' ⟶ A) [Surjective g.left]
      (ξ : (markedMapSlicePseudofunctor sY n).obj ⟨op A⟩),
      P.prop ⟨op A'⟩ (((markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ) →
        P.prop ⟨op A⟩ ξ)
    (hPi : ∀ s, (P.prop s).IsClosedUnderIsomorphisms)
    (ρbase : ∀ (V : Over T) (v : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ H),
      ρ V v ≫ yoneda.map sY = pullback.fst _ _ ≫
        yoneda.map (V.hom ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)))
    (ρnat : ∀ {V V' : Over T} (φ : V' ⟶ V)
      (v : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ H),
      ∃ D : pullback (yoneda.map V'.hom) (MarkedCurveSections.familyOf
            (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)).space.hom.hom ⟶
          pullback (yoneda.map V.hom) (MarkedCurveSections.familyOf
            (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)).space.hom.hom,
        D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map φ.left ∧
        D ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        ρ V' ((Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).map φ ≫ v) = D ≫ ρ V v)
    {T₀ T' : Scheme.{0}} (i : T₀ ⟶ T') [Surjective i] (v : yoneda.obj T' ⟶ H.left)
    (h : ∃ g : yoneda.obj T₀ ⟶ R.space, g ≫ j.left = yoneda.map i ≫ v) :
    ∃ l : yoneda.obj T' ⟶ R.space, l ≫ j.left = v := by
  have hmono : Mono j.left := mono_of_point_comparison iB hB bCurve ib P p₀ mp iM hM p ip t R H ρ j hj
  obtain ⟨g₀, hg₀⟩ := h
  let b : T' ⟶ T := yoneda.preimage (v ≫ H.hom)
  have hb : yoneda.map b = v ≫ H.hom := yoneda.map_preimage _
  obtain ⟨𝒰, h𝒰⟩ := exists_etaleCover_restrict_scheme
    (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) b
  refine exists_lift_of_etaleCover hH R.isAlgebraicSpace j.left 𝒰 v fun c => ?_
  obtain ⟨C, eC, c1, c2⟩ := h𝒰 c
  let V : Over T := Over.mk (𝒰.f c ≫ b)
  let V₀ : Over T := Over.mk (pullback.snd i (𝒰.f c) ≫ 𝒰.f c ≫ b)
  let ψ : V₀ ⟶ V := Over.homMk (pullback.snd i (𝒰.f c)) rfl
  let vV : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ H :=
    Over.homMk (yoneda.map (𝒰.f c) ≫ v) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hb.symm).trans (yoneda.map_comp _ _).symm))
  have hj₀ : j.left ≫ H.hom = R.toBase := Over.w j
  have sq : yoneda.map (pullback.fst i (𝒰.f c)) ≫ yoneda.map i =
      yoneda.map (pullback.snd i (𝒰.f c)) ≫ yoneda.map (𝒰.f c) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  have hl : (yoneda.map (pullback.fst i (𝒰.f c)) ≫ g₀) ≫ j.left =
      yoneda.map (pullback.snd i (𝒰.f c)) ≫ yoneda.map (𝒰.f c) ≫ v := by
    rw [Category.assoc, hg₀, ← Category.assoc, sq, Category.assoc]
  let x₀ : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V₀ ⟶ Over.mk R.toBase :=
    Over.homMk (yoneda.map (pullback.fst i (𝒰.f c)) ≫ g₀) (by
      change (yoneda.map (pullback.fst i (𝒰.f c)) ≫ g₀) ≫ R.toBase =
        yoneda.map (pullback.snd i (𝒰.f c) ≫ 𝒰.f c ≫ b)
      rw [← hj₀, ← Category.assoc, hl, Functor.map_comp, Functor.map_comp, hb]
      simp only [Category.assoc])
  have hx₀ : x₀ ≫ j = (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).map ψ ≫ vV :=
    Over.OverMorphism.ext hl
  obtain ⟨k₀, u₀, ⟨e₀⟩⟩ := exists_sliceLift iM hM
    ((R.equiv (op V₀.left)).obj ⟨⟨yonedaEquiv x₀.left⟩⟩).fst
  have hk₀ := sliceLift_base_of_fibre iM iB hB p₀ p ip t ⟨⟨𝟙 T⟩⟩ V₀.hom _
    (spaceRep_test_snd R V₀ x₀) k₀ u₀ e₀
  obtain ⟨D, d1, d2, d3⟩ := ρnat ψ vV
  have h₀ := (liftCurveMap_def P p₀ mp iM iB p bCurve ib ip t ⟨⟨𝟙 T⟩⟩ V₀.hom _
    (spaceRep_test_snd R V₀ x₀) k₀ u₀ e₀).symm.trans
      ((hj V₀ x₀ k₀ u₀ e₀).symm.trans ((congrArg (ρ V₀) hx₀).trans d3))
  have hsurj : Surjective ψ.left := inferInstanceAs (Surjective (pullback.snd i (𝒰.f c)))
  obtain ⟨u, m, hm⟩ := exists_testCurveMap_of_cover P p₀ mp _ hPs hPi ψ.left V.hom V₀.hom
    (Over.w ψ) (V.hom ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) k₀
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w ψ)).trans hk₀))
    C eC c1 c2 (ρ V vV) (ρbase V vV) D d1 d2 u₀ _ h₀
  obtain ⟨x, e, hx⟩ := exists_spaceRep_point iB hB bCurve ib P p₀ mp iM p ip t R V (hG V.left)
    _ rfl u m
  have hxj : x ≫ j = vV := ρinj V ((hj V x _ u e).trans (hx.trans hm))
  exact ⟨x.left, congrArg (fun r => r.left) hxj⟩

end HodgeAtoms.Stack
