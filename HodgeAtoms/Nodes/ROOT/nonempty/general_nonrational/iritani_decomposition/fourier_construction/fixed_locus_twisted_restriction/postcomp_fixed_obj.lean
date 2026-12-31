module

public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition acts identically on an actual marked family whose map
factors through the fixed target, including over nonreduced bases. -/
theorem bigJFixed_postcomp_fixed_obj (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (F : Over S) (i : F ⟶ Y.over)
    (hi : ∀ {V : Over S} (g : V ⟶ T.X) (x : V ⟶ F), g • (x ≫ i) = x ≫ i)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩)
      (x : ξ.obj.of.obj.curve.total ⟶ F.left),
      x ≫ i.left = ξ.obj.of.obj.map ≫ pullback.fst _ _ →
      (degreeStableMapAct Y T hT n β U g).obj ξ = ξ := by
  intro ξ x hx
  let f := ξ.obj.of.obj
  let C := f.curve
  let A := TargetPresheafAction.ofModObj T Y.over
  let V := Over.mk (C.toBase ≫ U.hom)
  let P : Over S := Over.mk (pullback.snd Y.over.hom U.hom ≫ U.hom)
  let q : P ⟶ U := Over.homMk (pullback.snd Y.over.hom U.hom)
  let y : P ⟶ Y.over := Over.homMk (pullback.fst Y.over.hom U.hom) pullback.condition
  have hm : f.map ≫ (pullback.snd Y.over.hom U.hom ≫ U.hom) = V.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ U.hom) f.w)
  let m : V ⟶ P := Over.homMk f.map hm
  let z : V ⟶ F := Over.homMk x (by
    rw [← Over.w i, ← Category.assoc, hx]
    change (f.map ≫ pullback.fst Y.over.hom U.hom) ≫ Y.over.hom = V.hom
    rw [Category.assoc, pullback.condition]
    exact hm)
  have hz : m ≫ y = z ≫ i := Over.OverMorphism.ext hx.symm
  have e : f.map ≫ (A.act U g).hom = f.map := by
    apply pullback.hom_ext
    · rw [Category.assoc, ofModObj_act_fst T Y.over U (g : U ⟶ T.X)]
      change (m ≫ ((q ≫ (g : U ⟶ T.X)) • y)).left = (m ≫ y).left
      rw [ModObj.comp_smul, hz, hi]
    · rw [Category.assoc, A.act_snd]
  have he : f.postcomp (A.act U g).hom (A.act_snd U g) = f := by
    have hw := (f.postcomp (A.act U g).hom (A.act_snd U g)).w
    change (⟨C, f.map ≫ (A.act U g).hom, hw⟩ : PrestableMap (pullback.snd Y.over.hom U.hom) n) = f
    suffices ∀ (t : C.total ⟶ pullback Y.over.hom U.hom)
        (_ : t = f.map) (wt : t ≫ pullback.snd _ _ = C.toBase),
        (⟨C,t,wt⟩ : PrestableMap (pullback.snd Y.over.hom U.hom) n) = f from
      this _ e hw
    intro t ht wt
    subst t
    rfl
  apply ObjectProperty.FullSubcategory.ext
  apply congrArg Core.mk
  apply ObjectProperty.FullSubcategory.ext
  exact he
end HodgeAtoms
