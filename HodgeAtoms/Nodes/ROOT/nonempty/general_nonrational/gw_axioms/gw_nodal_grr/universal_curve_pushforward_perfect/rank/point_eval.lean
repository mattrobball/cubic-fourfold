module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.section_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The identification of tautological points with points on the curve preserves evaluation. -/
theorem exists_tautologicalCurve_pointMap_eval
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
      ∀ W a g ha x ψ,
        ((universalTargetMorphism Y n β).app ⟨op (Over.mk a)⟩).toFunctor.obj x =
          ULift.up (Discrete.mk (lam W a g ha x ψ ≫ ξ.obj.of.obj.map ≫
            pullback.fst Y.structureMap (Over.mk c).hom)) := by
  intro S M₀ U₀ T c ξ
  have := degreeStableMapProperty_isClosed Y n β
  obtain ⟨s, hsec, hmor, hres, hext, hlift, hsurj, heval⟩ :=
    exists_tautologicalCurve_section_eval Y n β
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
  · intro W a g ha x ψ
    refine (heval (Over.mk a) x).trans ?_
    have hf := HilbertGraph.markedMapPull_map_fst Y.structureMap n
      (Over.homMk g ha : Over.mk a ⟶ Over.mk c) ξ.obj
    have hψ : ψ.hom.hom.iso.hom.hom.curve.hom ≫
        ((markedMapPull Y.structureMap n (Over.homMk g ha : Over.mk a ⟶ Over.mk c)).obj
          ξ.obj).of.obj.map = x.fst.obj.of.obj.map := ψ.hom.hom.iso.hom.hom.hom_comp_map
    apply congrArg (fun v : W ⟶ Y.scheme => ULift.up (Discrete.mk v))
    dsimp only [lam]
    rw [← hψ, Category.assoc, hf, Category.assoc, Category.assoc]
    rfl

end HodgeAtoms.Stack
