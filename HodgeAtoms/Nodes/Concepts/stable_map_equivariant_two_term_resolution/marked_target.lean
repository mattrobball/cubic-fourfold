module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_direct

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

/-- The underlying map on the total curve of a postcomposed marked map is the translate of the original target point by the section pulled back from the base. -/
theorem framePostcompositionTarget {S : Scheme} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (B : Over S) {n : ℕ} (v : MarkedMapObject Y.hom B.hom n) (t : B ⟶ T.X) :
    let C := v.of.obj.curve
    let U := Over.mk (C.toBase ≫ B.hom)
    let π : U ⟶ B := Over.homMk C.toBase
    let x : U ⟶ Y := Over.homMk (v.of.obj.map ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, v.of.obj.w] <;> rfl)
    let w := (markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n B t).obj v
    ((π ≫ t) • x).left = w.of.obj.map ≫ pullback.fst _ _ := by
  intro C U π x w
  let P := Over.mk (pullback.snd Y.hom B.hom ≫ B.hom)
  let q : P ⟶ B := Over.homMk (pullback.snd Y.hom B.hom)
  let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom B.hom) pullback.condition
  let i : U ⟶ P := Over.homMk v.of.obj.map (by
    change v.of.obj.map ≫ pullback.snd _ _ ≫ B.hom = C.toBase ≫ B.hom
    rw [← Category.assoc, v.of.obj.w])
  have hi : i ≫ q = π := Over.OverMorphism.ext v.of.obj.w
  have h : i ≫ ((q ≫ t) • y) = (π ≫ t) • x := by
    rw [ModObj.comp_smul, ← Category.assoc, hi]
    rfl
  change ((π ≫ t) • x).left =
    (v.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y).act B t).hom) ≫ pullback.fst _ _
  rw [Category.assoc, ofModObj_act_fst, ← h] <;> rfl


/-- A linearization of the target cube induces isomorphisms on the polarized direct images of the actual marked-map postcomposition functor. -/
theorem frameMarkedDirectImage {S : Scheme} (T : Grp (Over S)) {X : Scheme} (p : X ⟶ S)
    [ModObj T.X (Over.mk p)] (H : InvertibleSheaf X) (n : ℕ) :
    let Y := Over.mk p
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    CoherentLinearizationGeneral (G := T.X) p H₃.obj →
    ∀ (B : Over S) (v : MarkedMapObject Y.hom B.hom n) (t : B ⟶ T.X),
    let D := fun z : MarkedMapObject Y.hom B.hom n =>
      (Scheme.Modules.pushforward z.of.obj.curve.toBase).obj
        (stableMapPolarization z.of.obj.curve (z.of.obj.map ≫ pullback.fst _ _) H).obj
    let w := (markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n B t).obj v
    Nonempty (D w ≅ D v) := by
  intro Y H₃ lin B v t D w
  obtain ⟨L,_,_⟩ := framePolarizationDirectImage (G := T.X) p H n lin
  let C := v.of.obj.curve
  let U := Over.mk (C.toBase ≫ B.hom)
  let π : U ⟶ B := Over.homMk C.toBase
  let x : U ⟶ Y := Over.homMk (v.of.obj.map ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, v.of.obj.w] <;> rfl)
  have h : ((π ≫ t) • x).left = w.of.obj.map ≫ pullback.fst _ _ :=
    framePostcompositionTarget T Y B v t
  let y : U ⟶ Y := Over.homMk (w.of.obj.map ≫ pullback.fst _ _) (by
    exact (congrArg (fun f : U.left ⟶ Y.left => f ≫ Y.hom) h.symm).trans (Over.w _))
  exact ⟨L B C (π ≫ t) x y (Over.OverMorphism.ext h)⟩

/-- Transport to the translated direct image commutes with every change of basis of the source frame. -/
theorem framePostcompositionFrame {C : Type*} [Category* C] {X Y V : C} (e : Y ≅ X) :
    ∃ F : (V ≅ X) ≃ (V ≅ Y), (∀ f, (F f).hom = f.hom ≫ e.inv) ∧
      ∀ (g : V ≅ V) (f : V ≅ X), F (g ≪≫ f) = g ≪≫ F f := by
  refine ⟨⟨fun f => f ≪≫ e.symm, fun f => f ≪≫ e, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro f; ext; simp
  · intro f; ext; simp
  · intro g f; ext; simp

end HodgeAtoms
