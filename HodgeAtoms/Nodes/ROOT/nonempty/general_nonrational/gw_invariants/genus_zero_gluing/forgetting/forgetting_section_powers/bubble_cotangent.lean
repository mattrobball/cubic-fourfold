module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.coordinate_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.constant_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.coordinate_square
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A natural coordinate on a marked stack curve which parametrizes values
avoiding one and vanishes at the marking trivializes its cotangent line. -/
theorem trivial_section_of_bubble_tests {P M : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (.of ℂ))))
    (π : StackInGroupoids.Hom P M) (t : StackInGroupoids.Hom M P)
    (ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (t.vcomp π) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor))
    (w : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → Γ(T, ⊤))
    (unit : ∀ T x, IsUnit (w T x - 1))
    (zero : ∀ (T : Scheme.{0}) (x : M.toSchPseudofunctor.obj ⟨op T⟩),
      w T ((t.app ⟨op T⟩).toFunctor.obj x) = 0)
    (inv : ∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (x ⟶ y) → w T x = w T y)
    (nat : ∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f.appTop (w T x))
    (arrows : ∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩), w T x = w T y →
      ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
        ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f)
    (points : ∀ (T : Scheme.{0}) (x : M.toSchPseudofunctor.obj ⟨op T⟩)
      (v : Γ(T, ⊤)), IsUnit (v - 1) →
      ∃ y : P.toSchPseudofunctor.obj ⟨op T⟩, w T y = v ∧
        Nonempty ((π.app ⟨op T⟩).toFunctor.obj y ≅ x)) :
    Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).obj
      (stackSectionCotangentModule hM hP π t) ≅
        SheafOfModules.unit (structureSheaf M.toSchPseudofunctor)) := by
  obtain ⟨D,q,X,z,sm,hu,hz,ez,lift⟩ := exists_smooth_coordinate_avoiding_one (Spec (.of ℂ))
  let p := π.vcomp s
  let base := fun (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) =>
    ((p.app ⟨op T⟩).toFunctor.obj x).down.as
  have spec (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) :=
    lift T (base T x) (w T x) (unit T x)
  let k := fun (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) =>
    Classical.choose (spec T x).exists
  have hk (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) :
      k T x ≫ q = base T x ∧ (k T x).appTop X = w T x :=
    Classical.choose_spec (spec T x).exists
  let K : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, P.toSchPseudofunctor.obj a →
      (yoneda.obj D).obj a.as := fun a => k a.as.unop
  have km (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : P.toSchPseudofunctor.obj a)
      (f : x ⟶ y) : K a x = K a y := by
    have e : base a.as.unop x = base a.as.unop y :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((p.app a).toFunctor.map f)
    exact (spec _ x).unique (hk _ x) ⟨(hk _ y).1.trans e.symm,
      (hk _ y).2.trans (inv _ x y f).symm⟩
  have kn {a b : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : a ⟶ b) (x : P.toSchPseudofunctor.obj a) :
      K b ((P.toSchPseudofunctor.map f).toFunctor.obj x) = (yoneda.obj D).map f.as (K a x) := by
    let y := (P.toSchPseudofunctor.map f).toFunctor.obj x
    have e : base b.as.unop y = f.as.unop ≫ base a.as.unop x :=
      Pseudofunctor.ofPresheaf.eq_of_hom (((p.naturality f).hom.toNatTrans).app x)
    change k _ y = f.as.unop ≫ k _ x
    refine (spec _ y).unique (hk _ y) ⟨?_,?_⟩
    · rw [Category.assoc, (hk _ x).1, e]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, (hk _ x).2]
      exact (nat _ _ f.as.unop x).symm
  let r : StackInGroupoids.Hom P (schemeStack D) :=
    strongTransToOfPresheaf.{1} (M := P.toSchPseudofunctor) (P := yoneda.obj D) K km kn
  have er (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) :
      ((r.app ⟨op T⟩).toFunctor.obj x).down.as = k T x :=
    strongTransToOfPresheaf_obj.{1} (M := P.toSchPseudofunctor) (P := yoneda.obj D) K km kn _ x
  have comm : r.vcomp (HodgeAtoms.schemeStackMap q) = p := by
    apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (.of ℂ)))
    intro T x
    exact (congrArg (· ≫ q) (er T x)).trans (hk T x).1
  have cart : IsTwoCartesian r π (HodgeAtoms.schemeStackMap q) s := by
    refine isTwoCartesian_of_coordinate q s π r comm ?_ ?_
    · intro T x y h
      rw [er,er] at h
      apply arrows T x y
      rw [← (hk T x).2, h, (hk T y).2]
    · intro T x g hg
      have hw : IsUnit (g.appTop X - 1) := by
        change IsUnit (g.appTop.hom X - 1)
        rw [← map_one g.appTop.hom, ← map_sub]
        exact hu.map g.appTop.hom
      obtain ⟨y,hy,⟨e⟩⟩ := points T x _ hw
      have ey : base T y = ((s.app ⟨op T⟩).toFunctor.obj x).down.as :=
        Pseudofunctor.ofPresheaf.eq_of_hom ((s.app ⟨op T⟩).toFunctor.map e.hom)
      refine ⟨y,?_,⟨e⟩⟩
      rw [er]
      exact (spec T y).unique (hk T y) ⟨hg.trans ey.symm,hy.symm⟩
  have e : t.vcomp r = s.vcomp (HodgeAtoms.schemeStackMap z) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj D)
    intro T x
    let y := (t.app ⟨op T⟩).toFunctor.obj x
    let u := ((s.app ⟨op T⟩).toFunctor.obj x).down.as
    have ey : base T y = u := Pseudofunctor.ofPresheaf.eq_of_hom
      ((s.app ⟨op T⟩).toFunctor.map ((ht.hom.as.app ⟨op T⟩).toNatTrans.app x))
    refine (er T y).trans ((spec T y).unique (hk T y) ?_)
    change (u ≫ z) ≫ q = base T y ∧ (u ≫ z).appTop X = w T y
    rw [Category.assoc, hz, Category.comp_id, ey, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, ez, map_zero]
    exact ⟨rfl,(zero T x).symm⟩
  exact trivial_section_of_constant_coordinate ℂ D q z hM hP s π r cart t (eqToIso e)

end HodgeAtoms.Stack
