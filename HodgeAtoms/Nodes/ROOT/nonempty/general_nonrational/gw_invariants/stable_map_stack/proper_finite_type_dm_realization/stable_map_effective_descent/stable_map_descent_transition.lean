module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_pullback_component_square
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api

/-!
# The transition maps of the curves of a descent datum of stable maps
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

variable {B0 Y1 : Scheme.{0}} (sY : Y1 ⟶ B0) (n : ℕ)

private lemma pullback_pullHom_fst {C' C'' A₁ A₂ B₁ B₂ : Scheme.{0}} (p : C' ⟶ A₁)
    (p' : C'' ⟶ A₂) (k₁ : B₁ ⟶ A₁) (k₁' : B₁ ⟶ A₂) (k₂ : B₂ ⟶ B₁)
    (c : pullback p k₁ ⟶ pullback p' k₁')
    (hc : c ≫ pullback.snd _ _ = pullback.snd _ _) :
    ((pullbackLeftPullbackSndIso p k₁ k₂).inv ≫
      pullback.map (pullback.snd p k₁) k₂ (pullback.snd p' k₁') k₂ c (𝟙 _) (𝟙 _)
        (by simp [hc]) (by simp) ≫ (pullbackLeftPullbackSndIso p' k₁' k₂).hom) ≫
        pullback.fst p' (k₂ ≫ k₁') =
      pullback.map p (k₂ ≫ k₁) p k₁ (𝟙 _) k₂ (𝟙 _) (by simp) (by simp) ≫ c ≫
        pullback.fst p' k₁' := by
  have e : (pullbackLeftPullbackSndIso p k₁ k₂).hom ≫
      pullback.map p (k₂ ≫ k₁) p k₁ (𝟙 _) k₂ (𝟙 _) (by simp) (by simp) = pullback.fst _ _ := by
    apply pullback.hom_ext <;> simp [pullback.condition]
  rw [← cancel_epi (pullbackLeftPullbackSndIso p k₁ k₂).hom, reassoc_of% e]
  simp

/-- The curve map of a pulled back morphism between restrictions along two different maps,
followed by the first projection. -/
private lemma stableMapPullHom_curve_fst {A₁ A₂ B C : Over B0} (f₁ : B ⟶ A₁) (f₂ : B ⟶ A₂)
    (g : C ⟶ B) (gf₁ : C ⟶ A₁) (gf₂ : C ⟶ A₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (X : (stableMapSlicePseudofunctor sY n).obj ⟨op A₁⟩)
    (X' : (stableMapSlicePseudofunctor sY n).obj ⟨op A₂⟩)
    (φ : ((stableMapSlicePseudofunctor sY n).map f₁.op.toLoc).toFunctor.obj X ⟶
      ((stableMapSlicePseudofunctor sY n).map f₂.op.toLoc).toFunctor.obj X') :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := stableMapSlicePseudofunctor sY n)
      (X₁ := A₁) (X₂ := A₂) (M₁ := X) (M₂ := X') (f₁ := f₁) (f₂ := f₂) φ g gf₁ gf₂ h₁
        h₂).hom.iso.hom.hom.curve.hom ≫
        pullback.fst X'.obj.of.obj.curve.toBase gf₂.left =
      pullback.map X.obj.of.obj.curve.toBase gf₁.left X.obj.of.obj.curve.toBase f₁.left (𝟙 _)
          g.left (𝟙 _) (by simp) (by simp [← h₁]) ≫ φ.hom.iso.hom.hom.curve.hom ≫
        pullback.fst X'.obj.of.obj.curve.toBase f₂.left := by
  subst h₁ h₂
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  change (((markedMapPullComp sY n f₁ g).hom.app X.obj).iso.hom.hom.curve.hom ≫
      ((markedMapPull sY n g).map φ.hom).iso.hom.hom.curve.hom ≫
        ((markedMapPullComp sY n f₂ g).inv.app X'.obj).iso.hom.hom.curve.hom) ≫ _ = _
  exact (congrArg (· ≫ pullback.fst X'.obj.of.obj.curve.toBase (g.left ≫ f₂.left))
    (congrArg₂ (· ≫ ·) (MarkedMapPrestack.pullComp_hom_curve f₁ g X.obj)
      (congrArg₂ (· ≫ ·) (MarkedMapPrestack.pull_map_curve g φ.hom)
        (MarkedMapPrestack.pullComp_inv_curve f₂ g X'.obj)))).trans
    (pullback_pullHom_fst _ _ _ _ _ _ φ.hom.iso.hom.hom.curve.hom_comp_toBase)

/-- The curve map of the unit comparison is the first projection. -/
private lemma stableMapMapId_curve {A : Over B0}
    (X : (stableMapSlicePseudofunctor sY n).obj ⟨op A⟩) :
    (((stableMapSlicePseudofunctor sY n).mapId ⟨op A⟩).hom.toNatTrans.app
        X).hom.iso.hom.hom.curve.hom =
      pullback.fst X.obj.of.obj.curve.toBase (𝟙 A.left) := by
  change ((markedMapPullId sY n A).hom.app X.obj).iso.hom.hom.curve.hom = _
  simp only [markedMapPullId]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  exact PointedPrestableFamily.pullbackIdIso_hom_hom _

variable {S : Over B0} {R : Sieve S}
  (D : (stableMapSlicePseudofunctor sY n).DescentData
    (fun i : R.arrows.category => i.obj.hom))

/-- The transition map between the curves of a descent datum of stable maps along an arrow
of the sieve. -/
@[blueprint "stable_map_descent_curve_map"]
def stableMapDescentCurveMap {i j : R.arrows.category} (u : i ⟶ j) :
    (D.obj i).obj.of.obj.curve.total ⟶ (D.obj j).obj.of.obj.curve.total :=
  stableMapComponentMap sY n u.hom.left (D.obj j) (D.obj i)
    ((D.iso i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _) (Over.w u.hom)).symm ≪≫
      (Cat.Hom.toNatIso ((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩)).app
        (D.obj i))

/-- The transition map is Cartesian over the arrow of the sieve. -/
theorem stableMapDescentCurveMap_isPullback {i j : R.arrows.category} (u : i ⟶ j) :
    IsPullback (stableMapDescentCurveMap sY n D u) (D.obj i).obj.of.obj.curve.toBase
      (D.obj j).obj.of.obj.curve.toBase u.hom.left.left :=
  stableMapComponentMap_isPullback sY n _ _ _ _

/-- The transition map preserves markings. -/
theorem stableMapDescentCurveMap_marking {i j : R.arrows.category} (u : i ⟶ j) (k : Fin n) :
    (D.obj i).obj.of.obj.curve.marking k ≫ stableMapDescentCurveMap sY n D u =
      u.hom.left.left ≫ (D.obj j).obj.of.obj.curve.marking k :=
  stableMapComponentMap_marking sY n _ _ _ _ k

/-- The transition map commutes with the maps to the target. -/
theorem stableMapDescentCurveMap_map {i j : R.arrows.category} (u : i ⟶ j) :
    stableMapDescentCurveMap sY n D u ≫
        ((D.obj j).obj.of.obj.map ≫ pullback.fst sY j.obj.left.hom) =
      (D.obj i).obj.of.obj.map ≫ pullback.fst sY i.obj.left.hom :=
  stableMapComponentMap_map sY n _ _ _ _

/-- The descent isomorphism from the identity to an arrow is the transition map. -/
private lemma stableMapDescentCurveMap_hom {i j : R.arrows.category} (u : i ⟶ j) :
    (D.hom i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _)
        (Over.w u.hom)).hom.iso.hom.hom.curve.hom ≫
        pullback.fst (D.obj j).obj.of.obj.curve.toBase u.hom.left.left =
      pullback.fst (D.obj i).obj.of.obj.curve.toBase (𝟙 i.obj.left.left) ≫
        stableMapDescentCurveMap sY n D u := by
  have h : (((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩).hom.toNatTrans.app
        (D.obj i)) ≫
      ((D.iso i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _) (Over.w u.hom)).symm ≪≫
        (Cat.Hom.toNatIso ((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩)).app
          (D.obj i)).inv =
      D.hom i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _) (Over.w u.hom) := by
    exact Iso.hom_inv_id_assoc ((Cat.Hom.toNatIso
      ((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩)).app (D.obj i)) _
  have h' := congrArg (fun t => t.hom.iso.hom.hom.curve.hom) h
  change (((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩).hom.toNatTrans.app
        (D.obj i)).hom.iso.hom.hom.curve.hom ≫
      ((D.iso i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _) (Over.w u.hom)).symm ≪≫
        (Cat.Hom.toNatIso ((stableMapSlicePseudofunctor sY n).mapId ⟨op i.obj.left⟩)).app
          (D.obj i)).inv.hom.iso.hom.hom.curve.hom = _ at h'
  exact (congrArg (· ≫ pullback.fst (D.obj j).obj.of.obj.curve.toBase u.hom.left.left)
    h').symm.trans ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·)
      (stableMapMapId_curve sY n (D.obj i)) (stableMapComponentMap_def sY n _ _ _ _).symm))

/-- The descent isomorphism between a map and its composite with an arrow of the sieve is the
base change of the transition map. -/
private lemma stableMapDescentCurveMap_hom_comp {i j : R.arrows.category} (u : i ⟶ j)
    {V : Over B0} (q : V ⟶ S) (g : V ⟶ i.obj.left) (hg : g ≫ i.obj.hom = q) :
    (D.hom q g (g ≫ u.hom.left) hg
        (by rw [Category.assoc, Over.w u.hom, hg])).hom.iso.hom.hom.curve.hom ≫
        pullback.fst (D.obj j).obj.of.obj.curve.toBase (g ≫ u.hom.left).left =
      pullback.fst (D.obj i).obj.of.obj.curve.toBase g.left ≫
        stableMapDescentCurveMap sY n D u := by
  subst hg
  have h := D.pullHom_hom g i.obj.hom (g ≫ i.obj.hom) rfl (𝟙 _) u.hom.left
    (Category.id_comp _) (Over.w u.hom) g (g ≫ u.hom.left) (Category.comp_id _) rfl
  rw [← h, stableMapPullHom_curve_fst]
  refine (congrArg (_ ≫ ·) (stableMapDescentCurveMap_hom sY n D u)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ stableMapDescentCurveMap sY n D u)
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _))))

/-- Transition maps compose. -/
theorem stableMapDescentCurveMap_comp {i j k : R.arrows.category} (u : i ⟶ j) (v : j ⟶ k) :
    stableMapDescentCurveMap sY n D (u ≫ v) =
      stableMapDescentCurveMap sY n D u ≫ stableMapDescentCurveMap sY n D v := by
  have h := D.hom_comp i.obj.hom (𝟙 _) u.hom.left (u ≫ v).hom.left (Category.id_comp _)
    (Over.w u.hom) (Over.w (u ≫ v).hom)
  have h' := congrArg (fun t => t.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (D.obj k).obj.of.obj.curve.toBase (u ≫ v).hom.left.left) h
  change ((D.hom i.obj.hom (𝟙 _) u.hom.left (Category.id_comp _)
        (Over.w u.hom)).hom.iso.hom.hom.curve.hom ≫
      (D.hom i.obj.hom u.hom.left (u.hom.left ≫ v.hom.left) (Over.w u.hom)
        (Over.w (u ≫ v).hom)).hom.iso.hom.hom.curve.hom) ≫
      pullback.fst (D.obj k).obj.of.obj.curve.toBase (u.hom.left ≫ v.hom.left).left = _ at h'
  have h1 := stableMapDescentCurveMap_hom_comp sY n D v i.obj.hom u.hom.left (Over.w u.hom)
  have h2 := stableMapDescentCurveMap_hom sY n D u
  have h3 := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ stableMapDescentCurveMap sY n D v) h2.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (h'.trans (stableMapDescentCurveMap_hom sY n D (u ≫ v)))))))
  have : IsIso (pullback.fst (D.obj i).obj.of.obj.curve.toBase (𝟙 i.obj.left.left)) :=
    inferInstance
  exact ((cancel_epi _).mp h3).symm

/-- A cocone on the curves of a descent datum compatible with the transition maps is compatible
with all the descent isomorphisms. -/
theorem stableMapDescentData_hom_cocone {C : Scheme.{0}}
    (A : ∀ i : R.arrows.category, (D.obj i).obj.of.obj.curve.total ⟶ C)
    (hA : ∀ {i j : R.arrows.category} (u : i ⟶ j),
      stableMapDescentCurveMap sY n D u ≫ A j = A i)
    {V : Over B0} (q : V ⟶ S) (i₁ i₂ : R.arrows.category) (g : V ⟶ i₁.obj.left)
    (h : V ⟶ i₂.obj.left) (hg : g ≫ i₁.obj.hom = q) (hh : h ≫ i₂.obj.hom = q) :
    (D.hom q g h hg hh).hom.iso.hom.hom.curve.hom ≫
        pullback.fst (D.obj i₂).obj.of.obj.curve.toBase h.left ≫ A i₂ =
      pullback.fst (D.obj i₁).obj.of.obj.curve.toBase g.left ≫ A i₁ := by
  have hq : R.arrows q := hg ▸ R.downward_closed i₁.property g
  set i₀ : R.arrows.category := ⟨Over.mk q, hq⟩ with i₀_def
  set u₁ : i₀ ⟶ i₁ := ObjectProperty.homMk (Over.homMk g hg : Over.mk q ⟶ i₁.obj) with u₁_def
  set u₂ : i₀ ⟶ i₂ := ObjectProperty.homMk (Over.homMk h hh : Over.mk q ⟶ i₂.obj) with u₂_def
  have key : ∀ (l : R.arrows.category) (u : i₀ ⟶ l),
      (D.hom i₀.obj.hom (𝟙 _) u.hom.left (Category.id_comp _)
          (Over.w u.hom)).hom.iso.hom.hom.curve.hom ≫
          pullback.fst (D.obj l).obj.of.obj.curve.toBase u.hom.left.left ≫ A l =
        pullback.fst (D.obj i₀).obj.of.obj.curve.toBase (𝟙 i₀.obj.left.left) ≫ A i₀ := by
    intro l u
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ A l) (stableMapDescentCurveMap_hom sY n D u)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hA u))))
  have c1 := D.hom_comp i₀.obj.hom u₁.hom.left (𝟙 _) u₂.hom.left (Over.w u₁.hom)
    (Category.id_comp _) (Over.w u₂.hom)
  have c2 := D.hom_comp i₀.obj.hom u₁.hom.left (𝟙 _) u₁.hom.left (Over.w u₁.hom)
    (Category.id_comp _) (Over.w u₁.hom)
  rw [D.hom_self i₀.obj.hom u₁.hom.left (Over.w u₁.hom)] at c2
  have c1' := congrArg (fun t => t.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (D.obj i₂).obj.of.obj.curve.toBase u₂.hom.left.left ≫ A i₂) c1
  have c2' := congrArg (fun t => t.hom.iso.hom.hom.curve.hom ≫
    pullback.fst (D.obj i₁).obj.of.obj.curve.toBase u₁.hom.left.left ≫ A i₁) c2
  change ((D.hom i₀.obj.hom u₁.hom.left (𝟙 _) (Over.w u₁.hom)
        (Category.id_comp _)).hom.iso.hom.hom.curve.hom ≫
      (D.hom i₀.obj.hom (𝟙 _) u₂.hom.left (Category.id_comp _)
        (Over.w u₂.hom)).hom.iso.hom.hom.curve.hom) ≫
      pullback.fst (D.obj i₂).obj.of.obj.curve.toBase u₂.hom.left.left ≫ A i₂ =
    (D.hom i₀.obj.hom u₁.hom.left u₂.hom.left (Over.w u₁.hom)
        (Over.w u₂.hom)).hom.iso.hom.hom.curve.hom ≫
      pullback.fst (D.obj i₂).obj.of.obj.curve.toBase u₂.hom.left.left ≫ A i₂ at c1'
  change ((D.hom i₀.obj.hom u₁.hom.left (𝟙 _) (Over.w u₁.hom)
        (Category.id_comp _)).hom.iso.hom.hom.curve.hom ≫
      (D.hom i₀.obj.hom (𝟙 _) u₁.hom.left (Category.id_comp _)
        (Over.w u₁.hom)).hom.iso.hom.hom.curve.hom) ≫
      pullback.fst (D.obj i₁).obj.of.obj.curve.toBase u₁.hom.left.left ≫ A i₁ =
    𝟙 _ ≫ pullback.fst (D.obj i₁).obj.of.obj.curve.toBase u₁.hom.left.left ≫ A i₁ at c2'
  exact c1'.symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((key i₂ u₂).trans (key i₁ u₁).symm)).trans
      ((Category.assoc _ _ _).symm.trans (c2'.trans (Category.id_comp _)))))

end HodgeAtoms.HilbertGraph
