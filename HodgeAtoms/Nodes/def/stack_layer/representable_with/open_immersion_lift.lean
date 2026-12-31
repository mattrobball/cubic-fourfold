module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- For a map representable by open immersions, an object over a scheme lifts if it lifts at
every point after a morphism of schemes reaching that point. -/
theorem exists_obj_of_openImmersion_of_points {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G}
    (hf : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => IsOpenImmersion g) q) f)
    (T : Scheme.{u}) (z : G.obj ⟨op T⟩)
    (h : ∀ w : T, ∃ (L : Scheme.{u}) (q : L ⟶ T), w ∈ Set.range q ∧ ∃ x : F.obj ⟨op L⟩,
      Nonempty ((f.app ⟨op L⟩).toFunctor.obj x ≅ (G.map q.op.toLoc).toFunctor.obj z)) :
    ∃ x : F.obj ⟨op T⟩, Nonempty ((f.app ⟨op T⟩).toFunctor.obj x ≅ z) := by
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans G :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} G T z
  obtain ⟨R, hR⟩ := hf.2.2 T t
  have pb := hR.1.isPullback (𝟙 (yoneda.obj T))
  have : IsIso (hR.1.fst (𝟙 (yoneda.obj T))) := pb.isIso_fst_of_isIso
  have hj : IsOpenImmersion (hR.1.snd (𝟙 (yoneda.obj T))) := hR.2 _ _ _ pb
  let U := hR.1.pullback (𝟙 (yoneda.obj T))
  let j : U ⟶ T := hR.1.snd (𝟙 (yoneda.obj T))
  let k : yoneda.obj U ⟶ R.space := hR.1.fst (𝟙 (yoneda.obj T))
  have : IsIso k := ‹IsIso (hR.1.fst (𝟙 (yoneda.obj T)))›
  have hk : k ≫ R.toBase = yoneda.map j := by
    refine pb.w.trans ?_
    exact Category.comp_id _
  have hbase (b : Scheme.{u}ᵒᵖ) (y : R.space.obj b) : (inv k).app b y ≫ j = R.toBase.app b y := by
    have h1 : inv k ≫ yoneda.map j = R.toBase := by rw [← hk, IsIso.inv_hom_id_assoc]
    have h2 := NatTrans.congr_app h1 b
    exact ConcreteCategory.congr_hom h2 y
  have hsurj : Function.Surjective j := by
    intro w
    obtain ⟨L, q, ⟨l, hl⟩, x, ⟨α⟩⟩ := h w
    let o : CategoricalPullback (f.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      { fst := x
        snd := ⟨⟨q⟩⟩
        iso := α }
    have := R.isEquivalence (op L)
    let y := (R.equiv (op L)).objPreimage o
    have β : (R.equiv (op L)).obj y ≅ o := (R.equiv (op L)).objObjPreimageIso o
    have hy : R.toBase.app (op L) y.down.as = q := by
      rw [R.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) β.hom.snd
    let v : L ⟶ U := (inv k).app (op L) y.down.as
    refine ⟨v l, ?_⟩
    have h2 : v ≫ j = q := (hbase _ _).trans hy
    rw [← hl, ← h2]
    rfl
  have : Surjective j := ⟨hsurj⟩
  have : IsIso j := by
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top j ?_
    ext w
    exact ⟨fun _ => trivial, fun _ => hsurj w⟩
  let v : T ⟶ U := inv j
  let y : R.space.obj (op T) := k.app (op T) v
  have hy : R.toBase.app (op T) y = 𝟙 T := by
    have h0 := NatTrans.congr_app hk (op T)
    have h1 := ConcreteCategory.congr_hom h0 v
    exact h1.trans (IsIso.inv_hom_id j)
  let o := R.objOf y
  have hs : o.snd = (⟨⟨𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ T))) := by
    refine ULift.ext (Discrete.ext ?_)
    exact (R.toBase_app (op T) y).symm.trans hy
  refine ⟨o.fst, ⟨o.iso ≪≫ (t.app ⟨op T⟩).toFunctor.mapIso (eqToIso hs) ≪≫ ?_⟩⟩
  exact (Cat.Hom.toNatIso (G.mapId ⟨op T⟩)).app z

end HodgeAtoms.Stack
