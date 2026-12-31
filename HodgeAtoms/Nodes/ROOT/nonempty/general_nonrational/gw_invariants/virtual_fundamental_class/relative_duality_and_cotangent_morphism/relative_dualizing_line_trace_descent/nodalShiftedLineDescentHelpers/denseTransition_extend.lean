module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.moduleMap_of_coverDense
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms

universe w v u

/-- A natural family of linear maps between sections of two slice modules on pairs of arrows from a cover-dense family extends at every pair of arrows to a linear map whose restrictions recover the family. -/
theorem denseTransition_extend
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {B : Type u} (D : B → C)
    (hd : (inducedFunctor D).IsCoverDense J)
    {U V : C} (M : SheafOfModules.{w} (R.over U)) (N : SheafOfModules.{w} (R.over V))
    (t : ∀ (b : B) (i : D b ⟶ U) (j : D b ⟶ V),
      M.val.obj (op (Over.mk i)) ⟶ N.val.obj (op (Over.mk j)))
    (hn : ∀ (b c : B) (h : D c ⟶ D b) (i : D b ⟶ U) (j : D b ⟶ V)
      (i' : D c ⟶ U) (j' : D c ⟶ V) (hi : h ≫ i = i') (hj : h ≫ j = j')
      (x : M.val.obj (op (Over.mk i))),
      (t c i' j').hom ((M.val.map (Over.homMk h hi : Over.mk i' ⟶ Over.mk i).op).hom x) =
        (N.val.map (Over.homMk h hj : Over.mk j' ⟶ Over.mk j).op).hom ((t b i j).hom x))
    (W : C) (i : W ⟶ U) (j : W ⟶ V) :
    ∃ a : M.val.obj (op (Over.mk i)) ⟶ N.val.obj (op (Over.mk j)),
      ∀ (b : B) (h : D b ⟶ W) (i' : D b ⟶ U) (j' : D b ⟶ V)
        (hi : h ≫ i = i') (hj : h ≫ j = j') (x : M.val.obj (op (Over.mk i))),
        (t b i' j').hom ((M.val.map (Over.homMk h hi : Over.mk i' ⟶ Over.mk i).op).hom x) =
          (N.val.map (Over.homMk h hj : Over.mk j' ⟶ Over.mk j).op).hom (a.hom x) := by
  let I := Σ b : B, D b ⟶ W
  let F : I → Over W := fun b => Over.mk b.2
  let p := inducedFunctor F
  have hd' : p.IsCoverDense (J.over W) := by
    constructor
    intro Z
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ (hd.is_cover Z.left)
    intro T f hf
    obtain ⟨b, a, g, e⟩ := hf
    rw [Sieve.overEquiv_iff]
    let r : Over.mk (f ≫ Z.hom) ⟶ Over.mk (g ≫ Z.hom) :=
      Over.homMk a (by change a ≫ g ≫ Z.hom = f ≫ Z.hom; rw [← Category.assoc, e])
    exact ⟨⟨b, g ≫ Z.hom⟩, r, Over.homMk g rfl, by ext; exact e⟩
  let A := (SheafOfModules.overMap R i).obj M
  let B' := (SheafOfModules.overMap R j).obj N
  let φ (b : InducedCategory (Over W) F) :
      A.val.obj (op (p.obj b)) →+ B'.val.obj (op (p.obj b)) :=
    (t b.1 (b.2 ≫ i) (b.2 ≫ j)).hom.toAddMonoidHom
  have hnat : ∀ {b c : InducedCategory (Over W) F} (g : c ⟶ b) (x : A.val.obj (op (p.obj b))),
      φ c (A.val.map (p.map g).op x) = B'.val.map (p.map g).op (φ b x) := by
    intro b c g x
    have hw : (p.map g).left ≫ b.2 = c.2 := Over.w (p.map g)
    exact hn b.1 c.1 (p.map g).left (b.2 ≫ i) (b.2 ≫ j)
      (c.2 ≫ i) (c.2 ≫ j) (by rw [← Category.assoc, hw])
      (by rw [← Category.assoc, hw]) x
  obtain ⟨a, ha⟩ := Stack.exists_moduleMap_of_coverDense (J := J.over W) p A.val B'.val
    B'.isSheaf φ hnat (fun b r x => by
      let m : A.val.obj (op (p.obj b)) ⟶ B'.val.obj (op (p.obj b)) :=
        t b.1 (b.2 ≫ i) (b.2 ≫ j)
      exact m.hom.map_smul r x)
  have aux (Z : Over W) (u : Z.left ⟶ U) (v : Z.left ⟶ V)
      (hu : Z.hom ≫ i = u) (hv : Z.hom ≫ j = v) :
      ∃ l : M.val.obj (op (Over.mk u)) ⟶ N.val.obj (op (Over.mk v)),
        ∀ (b : B) (h : D b ⟶ Z.left) (u' : D b ⟶ U) (v' : D b ⟶ V)
          (hu' : h ≫ u = u') (hv' : h ≫ v = v') (x : M.val.obj (op (Over.mk u))),
          (t b u' v').hom ((M.val.map (Over.homMk h hu' : Over.mk u' ⟶ Over.mk u).op).hom x) =
            (N.val.map (Over.homMk h hv' : Over.mk v' ⟶ Over.mk v).op).hom (l.hom x) := by
    subst u v
    refine ⟨a.app (op Z), ?_⟩
    intro b h u' v' hu' hv' x
    have eu : (h ≫ Z.hom) ≫ i = u' := (Category.assoc ..).trans hu'
    have ev : (h ≫ Z.hom) ≫ j = v' := (Category.assoc ..).trans hv'
    cases eu
    cases ev
    let k : Over.mk (h ≫ Z.hom) ⟶ Z := Over.homMk h rfl
    have e := ha ⟨b, h ≫ Z.hom⟩ (A.val.map k.op x)
    exact e.symm.trans (PresheafOfModules.naturality_apply a k.op x)
  exact aux (Over.mk (𝟙 W)) i j (Category.id_comp _) (Category.id_comp _)

end HodgeAtoms
