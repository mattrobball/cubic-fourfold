module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.siteModuleGlue

public noncomputable section

open CategoryTheory Opposite
namespace HodgeAtoms

universe v w

set_option backward.isDefEq.respectTransparency false

/-- Glue a cocycle with an arbitrary index universe. Only the range in the site
is needed to construct the module. The remaining comparisons are forced by
the transition isomorphisms. -/
theorem sheafOfModules_glue_of_large_cocycle
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {ι : Type v} (U : ι → C)
    (M : ∀ i : ι, SheafOfModules.{w} (R.over (U i)))
    (t : ∀ (i j : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j),
      (M i).val.obj (op (Over.mk fi)) ≅ (M j).val.obj (op (Over.mk fj)))
    (t_nat : ∀ (i j : ι) {W' W : C} (h : W' ⟶ W) (fi : W ⟶ U i) (fj : W ⟶ U j)
      (x : (M i).val.obj (op (Over.mk fi))),
      (t i j (h ≫ fi) (h ≫ fj)).hom.hom
        (((M i).val.map (Over.homMk h rfl : Over.mk (h ≫ fi) ⟶ Over.mk fi).op).hom x) =
      ((M j).val.map (Over.homMk h rfl : Over.mk (h ≫ fj) ⟶ Over.mk fj).op).hom
        ((t i j fi fj).hom.hom x))
    (t_id : ∀ (i : ι) {W : C} (fi : W ⟶ U i), (t i i fi fi).hom = 𝟙 _)
    (t_comp : ∀ (i j k : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j) (fk : W ⟶ U k),
      (t i j fi fj).hom ≫ (t j k fj fk).hom = (t i k fi fk).hom) :
    ∃ (L : SheafOfModules.{w} R) (Φ : ∀ i : ι, L.over (U i) ≅ M i),
      ∀ (i j : ι) {W : C} (fi : W ⟶ U i) (fj : W ⟶ U j) (x : L.val.obj (op W)),
        (t i j fi fj).hom.hom (((Φ i).hom.val.app (op (Over.mk fi))).hom x) =
          ((Φ j).hom.val.app (op (Over.mk fj))).hom x := by
  classical
  let I := Set.range U
  let r (i : I) : ι := i.property.choose
  obtain ⟨L, φ, ht⟩ := sheafOfModules_glue_of_cocycle R (fun i : I => U (r i))
    (fun i => M (r i)) (fun i j => t (r i) (r j))
    (fun i j => t_nat (r i) (r j)) (fun i => t_id (r i))
    (fun i j k => t_comp (r i) (r j) (r k))
  let a (i : ι) : I := ⟨U i, i, rfl⟩
  let e (i : ι) : U i ⟶ U (r (a i)) := eqToHom (a i).property.choose_spec.symm
  let E (i : ι) {W : C} (fi : W ⟶ U i) :
      L.val.obj (op W) ≅ (M i).val.obj (op (Over.mk fi)) :=
    (SheafOfModules.evaluation _ (op (Over.mk (fi ≫ e i)))).mapIso (φ (a i)) ≪≫
      t (r (a i)) i (fi ≫ e i) fi
  have he (i : ι) {W : C} (fi : W ⟶ U i) (j : I) (g : W ⟶ U (r j))
      (x : L.val.obj (op W)) :
      (E i fi).hom.hom x =
        (t (r j) i g fi).hom.hom (((φ j).hom.val.app (op (Over.mk g))).hom x) := by
    change (t (r (a i)) i (fi ≫ e i) fi).hom.hom
      (((φ (a i)).hom.val.app (op (Over.mk (fi ≫ e i)))).hom x) = _
    rw [← ht j (a i) g (fi ≫ e i) x, ← t_comp (r j) (r (a i)) i g (fi ≫ e i) fi]
    rfl
  have hn (i : ι) {Z W : C} (h : Z ⟶ W) (fi : W ⟶ U i) (x : L.val.obj (op W)) :
      (E i (h ≫ fi)).hom.hom ((L.val.map h.op).hom x) =
        ((M i).val.map (Over.homMk h rfl : Over.mk (h ≫ fi) ⟶ Over.mk fi).op).hom
          ((E i fi).hom.hom x) := by
    let g := fi ≫ e i
    rw [he i _ (a i) (h ≫ g), he i fi (a i) g, ← t_nat]
    let k : Over.mk (h ≫ g) ⟶ Over.mk g := Over.homMk h rfl
    exact congrArg (t (r (a i)) i (h ≫ g) (h ≫ fi)).hom.hom
      (congrArg (fun f => ModuleCat.Hom.hom f x) ((φ (a i)).hom.val.naturality k.op))
  let ψ (i : ι) : (L.over (U i)).val ≅ (M i).val :=
    PresheafOfModules.isoMk (fun V => E i V.unop.hom) (by
      intro V W k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hh {A B : C} {fi : A ⟶ U i} {fj : B ⟶ U i}
          (h : B ⟶ A) (hw : h ≫ fi = fj) (m : Over.mk fj ⟶ Over.mk fi)
          (hm : m.left = h) (x : L.val.obj (op A)) :
          (E i fj).hom.hom ((L.val.map h.op).hom x) =
            ((M i).val.map m.op).hom ((E i fi).hom.hom x) := by
        subst fj
        have hm' : m = Over.homMk h rfl := Over.OverMorphism.ext hm
        rw [hm']
        exact hn i h fi x
      exact hh (fi := V.unop.hom) (fj := W.unop.hom) k.unop.left k.unop.w k.unop rfl x)
  refine ⟨L, fun i => (SheafOfModules.fullyFaithfulForget _).preimageIso (ψ i), ?_⟩
  intro i j W fi fj x
  change (t i j fi fj).hom.hom ((E i fi).hom.hom x) = (E j fj).hom.hom x
  rw [he i fi (a i) (fi ≫ e i), he j fj (a i) (fi ≫ e i),
    ← t_comp (r (a i)) i j (fi ≫ e i) fi fj]
  rfl

end HodgeAtoms
