module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.denseTransition_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.denseTransition_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.largeCocycle

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms

universe w v u

/-- Sheaves of modules on slices over a family of objects glue to one sheaf with the prescribed comparisons if transition maps are given on a cover-dense family of sources, commute with restriction there and satisfy identity and composition there. -/
theorem sheafOfModules_glue_of_dense_cocycle
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {B : Type u} (D : B → C)
    (hd : (inducedFunctor D).IsCoverDense J)
    {ι : Type v} (U : ι → C)
    (M : ∀ i : ι, SheafOfModules.{w} (R.over (U i)))
    (t : ∀ (i j : ι) (b : B) (fi : D b ⟶ U i) (fj : D b ⟶ U j),
      (M i).val.obj (op (Over.mk fi)) ⟶ (M j).val.obj (op (Over.mk fj)))
    (hn : ∀ (i j : ι) (b c : B) (h : D c ⟶ D b) (fi : D b ⟶ U i) (fj : D b ⟶ U j)
      (fi' : D c ⟶ U i) (fj' : D c ⟶ U j) (hi : h ≫ fi = fi') (hj : h ≫ fj = fj')
      (x : (M i).val.obj (op (Over.mk fi))),
      (t i j c fi' fj').hom (((M i).val.map (Over.homMk h hi : Over.mk fi' ⟶ Over.mk fi).op).hom x) =
        ((M j).val.map (Over.homMk h hj : Over.mk fj' ⟶ Over.mk fj).op).hom ((t i j b fi fj).hom x))
    (hid : ∀ (i : ι) (b : B) (fi : D b ⟶ U i), t i i b fi fi = 𝟙 _)
    (hc : ∀ (i j k : ι) (b : B) (fi : D b ⟶ U i) (fj : D b ⟶ U j) (fk : D b ⟶ U k),
      t i j b fi fj ≫ t j k b fj fk = t i k b fi fk) :
    ∃ (L : SheafOfModules.{w} R) (Φ : ∀ i : ι, L.over (U i) ≅ M i),
      ∀ (i j : ι) (b : B) (fi : D b ⟶ U i) (fj : D b ⟶ U j) (x : L.val.obj (op (D b))),
        (t i j b fi fj).hom (((Φ i).hom.val.app (op (Over.mk fi))).hom x) =
          ((Φ j).hom.val.app (op (Over.mk fj))).hom x := by
  classical
  choose a ha using fun i j => denseTransition_extend R D hd (M i) (M j) (t i j) (hn i j)
  have aid (i : ι) (W : C) (f : W ⟶ U i) : a i i W f f = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    refine denseTransition_ext R D hd (M i) f _ _ fun b g => ?_
    have e := ha i i W f f b g _ _ rfl rfl x
    rw [hid] at e
    exact e.symm
  have ac (i j k : ι) (W : C) (f : W ⟶ U i) (g : W ⟶ U j) (l : W ⟶ U k) :
      a i j W f g ≫ a j k W g l = a i k W f l := by
    apply ConcreteCategory.hom_ext
    intro x
    refine denseTransition_ext R D hd (M k) l _ _ fun b r => ?_
    refine (ha j k W g l b r _ _ rfl rfl ((a i j W f g).hom x)).symm.trans ?_
    refine (congrArg (fun z => (t j k b (r ≫ g) (r ≫ l)).hom z)
      (ha i j W f g b r _ _ rfl rfl x).symm).trans ?_
    refine Eq.trans ?_ (ha i k W f l b r _ _ rfl rfl x)
    exact ConcreteCategory.congr_hom (hc i j k b (r ≫ f) (r ≫ g) (r ≫ l))
      (((M i).val.map (Over.homMk r rfl : Over.mk (r ≫ f) ⟶ Over.mk f).op).hom x)
  let e (i j : ι) {W : C} (f : W ⟶ U i) (g : W ⟶ U j) :
      (M i).val.obj (op (Over.mk f)) ≅ (M j).val.obj (op (Over.mk g)) :=
    ⟨a i j W f g, a j i W g f, (ac i j i W f g f).trans (aid i W f),
      (ac j i j W g f g).trans (aid j W g)⟩
  have an (i j : ι) {Z W : C} (h : Z ⟶ W) (f : W ⟶ U i) (g : W ⟶ U j)
      (x : (M i).val.obj (op (Over.mk f))) :
      (a i j Z (h ≫ f) (h ≫ g)).hom
        (((M i).val.map (Over.homMk h rfl : Over.mk (h ≫ f) ⟶ Over.mk f).op).hom x) =
      ((M j).val.map (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g).op).hom
        ((a i j W f g).hom x) := by
    refine denseTransition_ext R D hd (M j) (h ≫ g) _ _ fun b r => ?_
    have aux (k : ι) (u : W ⟶ U k) (z : (M k).val.obj (op (Over.mk u))) :
        ((M k).val.map (Over.homMk r rfl : Over.mk (r ≫ h ≫ u) ⟶ Over.mk (h ≫ u)).op).hom
          (((M k).val.map (Over.homMk h rfl : Over.mk (h ≫ u) ⟶ Over.mk u).op).hom z) =
        ((M k).val.map (Over.homMk (r ≫ h) (Category.assoc r h u) :
          Over.mk (r ≫ h ≫ u) ⟶ Over.mk u).op).hom z :=
      (ConcreteCategory.congr_hom ((M k).val.presheaf.map_comp
        (Over.homMk h rfl : Over.mk (h ≫ u) ⟶ Over.mk u).op
        (Over.homMk r rfl : Over.mk (r ≫ h ≫ u) ⟶ Over.mk (h ≫ u)).op) z).symm
    refine (ha i j Z (h ≫ f) (h ≫ g) b r _ _ rfl rfl _).symm.trans ?_
    refine (congrArg (fun z => (t i j b (r ≫ h ≫ f) (r ≫ h ≫ g)).hom z) (aux i f x)).trans ?_
    refine Eq.trans ?_ (aux j g _).symm
    exact ha i j W f g b (r ≫ h) _ _ (Category.assoc ..) (Category.assoc ..) x
  obtain ⟨L, φ, hφ⟩ := sheafOfModules_glue_of_large_cocycle R U M e an
    (fun i _ f => aid i _ f) (fun i j k _ f g l => ac i j k _ f g l)
  refine ⟨L, φ, fun i j b f g x => ?_⟩
  have ae : a i j (D b) f g = t i j b f g := by
    apply ConcreteCategory.hom_ext
    intro z
    refine denseTransition_ext R D hd (M j) g _ _ fun c r => ?_
    exact (ha i j _ f g c r _ _ rfl rfl z).symm.trans (hn i j b c r f g _ _ rfl rfl z)
  rw [← ae]
  exact hφ i j f g x

end HodgeAtoms
