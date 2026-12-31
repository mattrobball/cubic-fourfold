module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "U₀" => Over.mk (𝟙 S)

/-- A marked isomorphism from a translate supplies the desired source
automorphism, with the same direction of action as on the target. -/
theorem markedMapSourceLift (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (n : ℕ) (f : Stack.MarkedMapObject Y.hom (𝟙 S) n) (g : U₀ ⟶ T.X)
    (a : (markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U₀ g).obj f ⟶ f) :
    let F := f.of.obj
    let p : Over.mk F.curve.toBase ⟶ Y := Over.homMk
      (F.map ≫ pullback.fst Y.hom (𝟙 S))
      (by rw [Category.assoc, pullback.condition, Category.comp_id, F.w]; rfl)
    ∃ e : Over.mk F.curve.toBase ≅ Over.mk F.curve.toBase,
      (∀ i, F.curve.marking i ≫ e.hom.left = F.curve.marking i) ∧
      ∀ z : ComplexPoint (Over.mk F.curve.toBase), Point.map p (Point.map e.hom z) =
        g • Point.map p z := by
  intro F p
  let e₀ := PrestableMap.toCurve.mapIso ((ObjectProperty.ι _).mapIso a.iso)
  let e : F.curve ≅ F.curve := e₀
  refine ⟨PointedPrestableFamily.toOver.mapIso e, e.hom.marking_comp_hom, ?_⟩
  intro z
  have he : e.hom.hom ≫ F.map =
      F.map ≫ ((TargetPresheafAction.ofModObj T Y).act U₀ g).hom :=
    a.iso.hom.hom.hom_comp_map
  let P : Over S := Over.mk (pullback.snd Y.hom (𝟙 S) ≫ 𝟙 S)
  let q : P ⟶ U₀ := Over.homMk (pullback.snd Y.hom (𝟙 S))
  let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom (𝟙 S)) pullback.condition
  let i : Over.mk F.curve.toBase ⟶ P := Over.homMk F.map (by
    change F.map ≫ pullback.snd Y.hom (𝟙 S) ≫ 𝟙 S = F.curve.toBase
    rw [Category.comp_id, F.w])
  have hq : (z ≫ i) ≫ q = 𝟙 U₀ := by
    apply Over.OverMorphism.ext
    change (z.left ≫ F.map) ≫ pullback.snd Y.hom (𝟙 S) = 𝟙 S
    rw [Category.assoc, F.w]
    exact Over.w z
  have hy : (z ≫ i) ≫ y = Point.map p z := Category.assoc z i y
  have h : (z ≫ i) ≫ ((q ≫ g) • y) = g • Point.map p z := by
    rw [ModObj.comp_smul, ← Category.assoc, hq, Category.id_comp, hy]
  refine Eq.trans ?_ h
  apply Over.OverMorphism.ext
  change (z.left ≫ e.hom.hom) ≫ F.map ≫ pullback.fst Y.hom (𝟙 S) =
    (z.left ≫ F.map) ≫ ((q ≫ g) • y).left
  erw [Category.assoc z.left e.hom.hom, ← Category.assoc e.hom.hom, he,
    Category.assoc F.map, Category.assoc z.left F.map]
  exact congrArg (fun w => z.left ≫ F.map ≫ w) (ofModObj_act_fst T Y U₀ g)

end HodgeAtoms
