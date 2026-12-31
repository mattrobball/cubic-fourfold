module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

/-! # The points of the tautological curve over one stable map

For a stable map `ξ` over `T`, objects of the tautological curve whose stable map is a base change
of `ξ` are the same as morphisms to the total space of the curve of `ξ`.
-/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The point of the curve of `ξ` carried by an object of the tautological curve over a base change
of `ξ`, with its behaviour under restriction, morphisms and marked sections. -/
@[blueprint "tautological_curve_point_map"]
theorem exists_tautologicalCurve_pointMap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    ∀ (T : Scheme.{0}) (c : T ⟶ S) (ξ : M₀.obj ⟨op (Over.mk c)⟩),
    ∃ lam : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
        (x : U₀.obj ⟨op (Over.mk a)⟩),
        (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩) x.fst ≅
          (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) →
        (W ⟶ ξ.obj.of.obj.curve.total),
      (∀ W a g ha x ψ, lam W a g ha x ψ ≫ ξ.obj.of.obj.curve.toBase = g) ∧
      (∀ (W a g ha x ψ) (V : Scheme.{0}) (v : V ⟶ W) (ha' : (v ≫ g) ≫ c = v ≫ a),
        lam V (v ≫ a) (v ≫ g) ha'
          ((U₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x)
          ((M₀.map (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.mapIso ψ ≪≫
            ((Cat.Hom.toNatIso (M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
              (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc)).app ξ).symm) =
          v ≫ lam W a g ha x ψ) ∧
      (∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩) (ψ ψ'),
        lam W a g ha x ψ = lam W a g ha x' ψ' → ∃ χ : x ⟶ x', χ.fst.down ≫ ψ'.hom = ψ.hom) ∧
      (∀ (W a g ha) (x x' : U₀.obj ⟨op (Over.mk a)⟩) (ψ ψ') (χ : x ⟶ x'),
        χ.fst.down ≫ ψ'.hom = ψ.hom → lam W a g ha x ψ = lam W a g ha x' ψ') ∧
      (∀ (W : Scheme.{0}) (a : W ⟶ S) (x x' : U₀.obj ⟨op (Over.mk a)⟩) (χ χ' : x ⟶ x'),
        χ.fst.down = χ'.fst.down → χ = χ') ∧
      (∀ (W : Scheme.{0}) (l : W ⟶ ξ.obj.of.obj.curve.total),
        ∃ x ψ, lam W ((l ≫ ξ.obj.of.obj.curve.toBase) ≫ c) (l ≫ ξ.obj.of.obj.curve.toBase)
          rfl x ψ = l) ∧
      (∀ (W a g ha x ψ) (i : Fin n)
        (_ : x ⟶ ((universalSections Y n β i).app ⟨op (Over.mk a)⟩).toFunctor.obj
          (ULiftHom.objUp
            ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ))),
        lam W a g ha x ψ = g ≫ ξ.obj.of.obj.curve.marking i) := by
  intro S M₀ U₀ T c ξ
  have := degreeStableMapProperty_isClosed Y n β
  obtain ⟨s, hsec, hmor, hres, hext, hlift, hsurj, hmark⟩ :=
    exists_tautologicalCurve_section Y n β
  let lam : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
      (x : U₀.obj ⟨op (Over.mk a)⟩),
      (ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩) x.fst ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) →
      (W ⟶ ξ.obj.of.obj.curve.total) := fun W a g ha x ψ =>
    s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst ξ.obj.of.obj.curve.toBase g
  have hbase : ∀ (W a g ha x ψ), lam W a g ha x ψ ≫ ξ.obj.of.obj.curve.toBase = g := by
    intro W a g ha x ψ
    have h1 : ψ.hom.hom.iso.hom.hom.curve.hom ≫ pullback.snd ξ.obj.of.obj.curve.toBase g =
        x.fst.obj.of.obj.curve.toBase := ψ.hom.hom.iso.hom.hom.curve.hom_comp_toBase
    change (s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫
      pullback.fst ξ.obj.of.obj.curve.toBase g) ≫ ξ.obj.of.obj.curve.toBase = g
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h1,
      reassoc_of% (hsec (Over.mk a) x)]
  -- the section of the base change of `ξ` defined by `x` and `ψ`
  have hsecψ : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a)
      (x : U₀.obj ⟨op (Over.mk a)⟩)
      (ψ : ULiftHom.objDown.{1, 1} (C := M₀.obj ⟨op (Over.mk a)⟩) x.fst ≅
        (M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ),
      (s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom) ≫
        pullback.snd ξ.obj.of.obj.curve.toBase g = 𝟙 W := by
    intro W a g ha x ψ
    have h1 : ψ.hom.hom.iso.hom.hom.curve.hom ≫ pullback.snd ξ.obj.of.obj.curve.toBase g =
        x.fst.obj.of.obj.curve.toBase := ψ.hom.hom.iso.hom.hom.curve.hom_comp_toBase
    rw [Category.assoc, h1]
    exact hsec (Over.mk a) x
  refine ⟨lam, hbase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W a g ha x ψ V v ha'
    have h3 := hres (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a) x
    have hcomp : ∀ {A B C : Over S} (f : B ⟶ A) (h : C ⟶ B)
        (X : MarkedMapObject Y.structureMap A.hom n),
        ((markedMapPullComp Y.structureMap n f h).inv.app X).iso.hom.hom.curve.hom ≫
            pullback.fst X.of.obj.curve.toBase (h.left ≫ f.left) =
          pullback.fst (pullback.snd X.of.obj.curve.toBase f.left) h.left ≫
            pullback.fst X.of.obj.curve.toBase f.left := by
      intro A B C f h X
      have e : ((markedMapPullComp Y.structureMap n f h).inv.app X).iso.hom.hom.curve.hom =
          (pullbackLeftPullbackSndIso X.of.obj.curve.toBase f.left h.left).hom := by
        simp only [markedMapPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso,
          Iso.symm_hom]
        erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
        simp
      rw [e]
      exact pullbackLeftPullbackSndIso_hom_fst _ _ _
    have hc := hcomp (Over.homMk g ha : Over.mk a ⟶ Over.mk c)
      (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a) ξ.obj
    have hm : ((markedMapPull Y.structureMap n (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a)).map
          ψ.hom.hom).iso.hom.hom.curve.hom ≫
          pullback.fst (pullback.snd ξ.obj.of.obj.curve.toBase g) v =
        pullback.fst x.fst.obj.of.obj.curve.toBase v ≫ ψ.hom.hom.iso.hom.hom.curve.hom := by
      simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
        ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
        PrestableMap.pullbackFunctor_map]
      dsimp only [PrestableMap.postcompFunctor]
      simp only [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
      exact pullback.lift_fst _ _ _
    change s (Over.mk (v ≫ a))
        (((tautologicalCurve Y n β).1.map
          (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj x) ≫
        (((markedMapPull Y.structureMap n (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a)).map
            ψ.hom.hom).iso.hom.hom.curve.hom ≫
          ((markedMapPullComp Y.structureMap n (Over.homMk g ha : Over.mk a ⟶ Over.mk c)
            (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a)).inv.app ξ.obj).iso.hom.hom.curve.hom) ≫
        pullback.fst ξ.obj.of.obj.curve.toBase (v ≫ g) =
      v ≫ s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫
        pullback.fst ξ.obj.of.obj.curve.toBase g
    rw [Category.assoc]
    erw [hc, reassoc_of% hm, reassoc_of% h3]
    rfl
  · intro W a g ha x x' ψ ψ' h
    have heq : s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom =
        s (Over.mk a) x' ≫ ψ'.hom.hom.iso.hom.hom.curve.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        exact h
      · exact (hsecψ W a g ha x ψ).trans (hsecψ W a g ha x' ψ').symm
    let θ : x.fst ⟶ x'.fst := ULift.up (ψ.hom ≫ ψ'.inv)
    have hinv : ψ'.hom.hom.iso.hom.hom.curve.hom ≫ ψ'.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.iso.hom.hom.curve.hom) ψ'.hom_inv_id
    have hθ : s (Over.mk a) x ≫ θ.down.hom.iso.hom.hom.curve.hom = s (Over.mk a) x' := by
      change s (Over.mk a) x ≫
        (ψ.hom.hom.iso.hom.hom.curve.hom ≫ ψ'.inv.hom.iso.hom.hom.curve.hom) = s (Over.mk a) x'
      rw [← Category.assoc, heq, Category.assoc, hinv]
      exact Category.comp_id _
    obtain ⟨χ, hχ⟩ := hlift (Over.mk a) x x' θ hθ
    refine ⟨χ, ?_⟩
    rw [hχ]
    change (ψ.hom ≫ ψ'.inv) ≫ ψ'.hom = ψ.hom
    rw [Category.assoc, ψ'.inv_hom_id, Category.comp_id]
  · intro W a g ha x x' ψ ψ' χ h
    have h2 := hmor (Over.mk a) x x' χ
    change s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫ _ =
      s (Over.mk a) x' ≫ ψ'.hom.hom.iso.hom.hom.curve.hom ≫ _
    rw [← h2, ← h, Category.assoc]
    rfl
  · intro W a x x' χ χ' h
    exact hext (Over.mk a) x x' χ χ' (ULift.down_injective h)
  · intro W l
    let g : W ⟶ T := l ≫ ξ.obj.of.obj.curve.toBase
    let P := (M₀.map (Over.homMk g rfl : Over.mk (g ≫ c) ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ
    let z : W ⟶ pullback ξ.obj.of.obj.curve.toBase g :=
      pullback.lift l (𝟙 W) (by rw [Category.id_comp])
    have hz : z ≫ P.obj.of.obj.curve.toBase = 𝟙 W := pullback.lift_snd _ _ _
    obtain ⟨x, e, he⟩ := hsurj (Over.mk (g ≫ c)) (ULiftHom.objUp P) z hz
    refine ⟨x, ⟨e.hom.down, e.inv.down, congrArg ULift.down e.hom_inv_id,
      congrArg ULift.down e.inv_hom_id⟩, ?_⟩
    change s (Over.mk (g ≫ c)) x ≫ e.hom.down.hom.iso.hom.hom.curve.hom ≫
      pullback.fst ξ.obj.of.obj.curve.toBase g = l
    rw [← Category.assoc]
    erw [he]
    exact pullback.lift_fst _ _ _
  · intro W a g ha x ψ i χ
    have h2 := hmor (Over.mk a) x _ χ
    have h7 := hmark i (Over.mk a) (ULiftHom.objUp
      ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ))
    have hinv := congrArg (fun f => f.hom.curve.hom) χ.fst.down.hom.iso.hom_inv_id
    have hm := χ.fst.down.hom.iso.inv.hom.curve.marking_comp_hom i
    have hx : s (Over.mk a) x = x.fst.obj.of.obj.curve.marking i := by
      calc s (Over.mk a) x = s (Over.mk a) x ≫
            (χ.fst.down.hom.iso.hom.hom.curve.hom ≫ χ.fst.down.hom.iso.inv.hom.curve.hom) :=
            ((congrArg (s (Over.mk a) x ≫ ·) hinv).trans (Category.comp_id _)).symm
        _ = x.fst.obj.of.obj.curve.marking i := by
            rw [← Category.assoc, h2, h7]
            exact hm
    have hψ := ψ.hom.hom.iso.hom.hom.curve.marking_comp_hom i
    change s (Over.mk a) x ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫
      pullback.fst ξ.obj.of.obj.curve.toBase g = g ≫ ξ.obj.of.obj.curve.marking i
    rw [hx, ← Category.assoc]
    erw [hψ]
    exact ξ.obj.of.obj.curve.pullback_marking_fst g i

end HodgeAtoms.Stack
