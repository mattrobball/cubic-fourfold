module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.point_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.presheaf_open_immersion_of_etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

/-! # The space representing the 2-fibre product is open in the relative Hom space -/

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

include hB hM hj ρinj in
/-- With the data of `exists_lift_of_point_comparison`, let `H` be locally of finite type and the
space representing the 2-fibre product locally of finite presentation over `T`, both read on étale
presentations. Then the comparison morphism to `H` is an open immersion. -/
theorem openImmersion_of_point_comparison (hH : IsAlgebraicSpace H.left)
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
    (hHf : HoldsViaSome @LocallyOfFinitePresentation H.hom)
    (hRf : HoldsViaSome @LocallyOfFinitePresentation R.toBase) :
    (@IsOpenImmersion).presheaf j.left := by
  have hmono : Mono j.left :=
    mono_of_point_comparison iB hB bCurve ib P p₀ mp iM hM p ip t R H ρ j hj
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hHf
  have hπ' : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ H.hom)) := hπ
  have hw : j.left ≫ H.hom = R.toBase := Over.w j
  refine presheafOpenImmersion_of_mono_of_etaleAtlas H.hom hH R.isAlgebraicSpace π.a
    π.isEtaleAtlas (yoneda.preimage (π.a ≫ H.hom)) (yoneda.map_preimage _).symm j.left
    (hw.symm ▸ hRf) ?_
  intro T₀ T' _ i hi v h
  have hs : Surjective i := inferInstance
  exact exists_lift_of_point_comparison iB hB bCurve ib P p₀ mp iM hM p ip t R H ρ ρinj j hj hH hG
    hPs hPi ρbase ρnat i v h

end HodgeAtoms.Stack
