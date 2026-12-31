module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.restrict_family

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  {T : Scheme.{0}} (X : MarkedCurveSections.Family n T)

/-- Let the property `P` of marked maps descend along surjections of the base. A map to `Y` on the
restriction of a family along `a : W ⟶ T`, where that restriction is a family of schemes, is
attached to a marked map with the property `P` as soon as its restriction along a surjection
`ψ : W' ⟶ W` is. -/
theorem exists_testCurveMap_of_cover
    (hPs : ∀ {A A' : Over S} (g : A' ⟶ A) [Surjective g.left]
      (ξ : (markedMapSlicePseudofunctor sY n).obj ⟨op A⟩),
      P.prop ⟨op A'⟩ (((markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ) →
        P.prop ⟨op A⟩ ξ)
    (hPi : ∀ s, (P.prop s).IsClosedUnderIsomorphisms)
    {W W' : Scheme.{0}} (ψ : W' ⟶ W) [Surjective ψ] (a : W ⟶ T) (a' : W' ⟶ T) (ha : ψ ≫ a = a')
    (k : W ⟶ S) (k' : W' ⟶ S) (hk : ψ ≫ k = k') (C : PointedPrestableFamily W n)
    (e : yoneda.obj C.total ≅ (MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.left.obj)
    (h1 : e.hom ≫ (MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).space.hom.hom =
        yoneda.map C.toBase)
    (h2 : ∀ i, yoneda.map (C.marking i) ≫ e.hom = ((MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).marking i).hom)
    (τ : pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom ⟶ yoneda.obj Y)
    (hτ : τ ≫ yoneda.map sY = pullback.fst _ _ ≫ yoneda.map k)
    (D : pullback (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom ⟶
      pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom)
    (hD₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map ψ)
    (hD₂ : D ≫ pullback.snd _ _ = pullback.snd _ _)
    (u₀ : P.fullsubcategory.obj ⟨op (Over.mk k')⟩)
    (m₀ : ((markedCurveStack.{0} n).map a'.op.toLoc).toFunctor.obj X ⟶
      (p₀.app ⟨op (Over.mk k')⟩).toFunctor.obj u₀)
    (h₀ : testCurveMap P p₀ mp X (s := ⟨op (Over.mk k')⟩) a' u₀ m₀ = D ≫ τ) :
    ∃ (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
      (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶
        (p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u),
      testCurveMap P p₀ mp X (s := ⟨op (Over.mk k)⟩) a u m = τ := by
  subst hk
  let A : MarkedCurveSections.Family n W := ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X
  let A' : MarkedCurveSections.Family n W' :=
    ((markedCurveStack.{0} n).map a'.op.toLoc).toFunctor.obj X
  let κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y :=
    (pullbackSymmetry (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom).inv ≫ τ
  have hκ : κ ≫ yoneda.map sY =
      (MarkedCurveSections.familyOf A).space.hom.hom ≫ yoneda.map k :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hτ).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map k)
        (pullbackSymmetry_inv_comp_fst _ _))))
  obtain ⟨ξ, hξ⟩ := exists_isMapOnFamily (sY := sY) (s := ⟨op (Over.mk k)⟩) A κ hκ C e h1 h2
  obtain ⟨E, hE, hEp, hEm⟩ := restrict_total_isPullback X ψ a a' ha D hD₁ hD₂
  have r1 := hξ.restrict (s' := ⟨op (Over.mk (ψ ≫ k))⟩)
    (Over.homMk ψ rfl : Over.mk (ψ ≫ k) ⟶ Over.mk k).op.toLoc A' E hEp hEm
  have r2 : E ≫ κ = (MarkedCurveSections.familyHom (T := W') m₀).left.hom ≫
      smallCurveMap P p₀ mp u₀ := by
    have h3 := (testCurveMap_def P p₀ mp X (s := ⟨op (Over.mk (ψ ≫ k))⟩) a' u₀ m₀).symm.trans h₀
    have h4 := (Iso.eq_inv_comp _).2 h3
    refine Eq.trans ?_ h4.symm
    rw [hE]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (D ≫ ·) (Iso.hom_inv_id_assoc _ τ))))
  have r3 := (isMapOnFamily_smallCurveMap P p₀ mp u₀).comp_familyHom m₀
  obtain ⟨α⟩ := r3.nonempty_iso (r2 ▸ r1)
  have hψ : Surjective (Over.homMk ψ rfl : Over.mk (ψ ≫ k) ⟶ Over.mk k).left :=
    inferInstanceAs (Surjective ψ)
  have hξP : P.prop ⟨op (Over.mk k)⟩ ξ := hPs (Over.homMk ψ rfl : Over.mk (ψ ≫ k) ⟶ Over.mk k) ξ
    ((hPi _).of_iso (Core.isoMk α.iso) u₀.property)
  obtain ⟨m, hm⟩ := exists_testCurveMap_eq P p₀ mp X (s := ⟨op (Over.mk k)⟩) a ⟨ξ, hξP⟩ τ hξ
  exact ⟨⟨ξ, hξP⟩, m, hm⟩

end HodgeAtoms.Stack
