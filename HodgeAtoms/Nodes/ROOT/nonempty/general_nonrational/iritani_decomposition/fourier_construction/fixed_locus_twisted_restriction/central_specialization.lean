module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_family
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.RationalPointFibre
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- On a connected marked family with periodic lifts, it suffices that
one stable complex fibre maps into the scheme-theoretic fixed locus. -/
theorem bigJFixed_central_specialization (Y B : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    [IsLocallyNoetherian B.left] [PreconnectedSpace B.left] {n : ℕ}
    (F : MarkedMapObject Y.hom B.hom n) (s : Over.mk (𝟙 S) ⟶ B) :
    let C := F.of.obj.curve
    let U : Over S := Over.mk (C.toBase ≫ B.hom)
    let b : U ⟶ B := Over.homMk C.toBase rfl
    let ξ := (markedMapPull Y.hom n s).obj F
    ∀ (m : U ⟶ Y) (_ : F.of.obj.map ≫ Limits.pullback.fst _ _ = m.left)
      (_ : ξ.of.obj.IsStableMap)
      (_ : (Limits.pullback.fst b s ≫ m) ∈
        (fixedPointFunctor (T).X Y).obj (op (Limits.pullback b s)))
      (_ : ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
        ∃ e : C ≅ C, IsOfFinOrder (End.of e.hom.hom) ∧
          e.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫
            ((TargetPresheafAction.ofModObj T Y).act B (toUnit B ≫ g)).hom),
    m ∈ (fixedPointFunctor (T).X Y).obj (op U) := by
  intro C U b ξ m hm hξ hfix lift
  let t := s.left (IsLocalRing.closedPoint ℂ)
  let j := Stacks.AlgebraicGeometry.fibreAtRationalPointIsoFiber B.hom C.toBase s.left (Over.w s)
  let l := Limits.pullback.fst C.toBase s.left
  have hj : j.hom ≫ C.toBase.fiberι t = l :=
    Stacks.AlgebraicGeometry.fibreAtRationalPointIsoFiber_hom_fiberι B.hom C.toBase s.left (Over.w s)
  refine bigJFixed_central_family U Y m C.toBase t ξ hξ j ?_
  intro g hg
  obtain ⟨e,ht,he⟩ := lift g hg
  let v : U ⟶ U := Over.homMk e.hom.hom (by
    change e.hom.hom ≫ C.toBase ≫ B.hom = _
    rw [← Category.assoc,e.hom.hom_comp_toBase]; rfl)
  have hv : v ≫ m = (toUnit U ≫ g) • m := by
    apply Over.OverMorphism.ext
    change e.hom.hom ≫ m.left = _
    rw [← hm,← Category.assoc,he,Category.assoc,
      schemeTargetAction_point T Y B _ _ b m F.of.obj.w hm,← Category.assoc,comp_toUnit]
  let p := Limits.pullback.fst b s
  have fix : p ≫ v ≫ m = p ≫ m := by
    rw [hv,ModObj.comp_smul,Hom.smul_def]
    change _ ≫ ModObj.smul (M := (T).X) (X := Y) = p ≫ m
    change MonoidalCategory.whiskerLeft (T).X (p ≫ m) ≫ ModObj.smul (M := (T).X) (X := Y) =
      snd (T).X _ ≫ p ≫ m at hfix
    have h := congrArg (fun f => CartesianMonoidalCategory.lift (p ≫ toUnit U ≫ g)
      (𝟙 (Limits.pullback b s)) ≫ f) hfix
    simpa [CartesianMonoidalCategory.lift_whiskerLeft_assoc] using h
  have fl : l ≫ e.hom.hom ≫ m.left = l ≫ m.left := by
    let k := Limits.PreservesPullback.iso (Over.forget S) b s
    have a : k.inv ≫ p.left = l := Limits.PreservesPullback.iso_inv_fst _ _ _
    rw [← a,Category.assoc,Category.assoc]
    exact congrArg (fun f => k.inv ≫ f.left) fix
  let d := (PointedPrestableFamily.pullbackFunctor s.left).mapIso e
  have hd : d.hom.hom ≫ l = l ≫ e.hom.hom := by
    dsimp only [d,l,CategoryTheory.Functor.mapIso_hom]
    erw [PointedPrestableFamily.pullbackFunctor_map,PointedPrestableFamily.pullbackMap_hom,Limits.pullback.lift_fst]
  have eq : d.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map := by
    apply Limits.pullback.hom_ext
    · have q : ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (Over.mk (𝟙 S)).hom = l ≫ m.left := by
        rw [← hm]; exact HilbertGraph.markedMapPull_map_fst Y.hom n s F
      rw [Category.assoc,q,← Category.assoc,hd,Category.assoc,fl]
    · rw [Category.assoc,ξ.of.obj.w]
      exact d.hom.hom_comp_toBase
  let φ : Aut ξ := Aut.of (Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk d eq)))
  refine ⟨v,φ,e.hom.hom_comp_toBase,ht,hv,?_⟩
  erw [hj]
  unfold φ
  simp only [Core.isoMk_hom_iso,ObjectProperty.isoMk_hom,ObjectProperty.homMk_hom,
    PrestableMap.isoMk_hom_curve]
  exact hd.symm
end HodgeAtoms
