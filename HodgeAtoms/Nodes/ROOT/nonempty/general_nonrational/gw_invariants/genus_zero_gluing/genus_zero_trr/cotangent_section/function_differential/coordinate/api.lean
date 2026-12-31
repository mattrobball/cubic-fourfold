module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import all HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_hom_ext
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory


open HodgeAtoms.SeidelVarietyHelpers
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
set_option quotPrecheck false
local notation "X₀" => (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X

/-- The universal property of the affine line with a prescribed base morphism. -/
theorem affineLine_existsUnique_point (T : Scheme.{0}) (p : T ⟶ S₀) (w : Γ(T, ⊤)) :
    ∃! a : T ⟶ 𝔸, a ≫ a₀ = p ∧ a.appTop X₀ = w := by
  let a := a1Of (Over.mk p) w
  have ha : a.left.appTop X₀ = w := a1Fun_a1Of (Over.mk p) w
  refine ⟨a.left, ⟨a.w, ha⟩, ?_⟩
  rintro b ⟨hb,hb'⟩
  let c : Over.mk p ⟶ Scheme.asOver 𝔸 S₀ := Over.homMk b hb
  let d : Over.mk p ⟶ Scheme.asOver 𝔸 S₀ := Over.homMk a.left a.w
  exact congrArg (fun r : Over.mk p ⟶ Scheme.asOver 𝔸 S₀ => r.left)
    (HodgeAtoms.affineLine_hom_ext c d (hb'.trans ha.symm))

/-- A natural function on all test objects defines a morphism to the affine line
over the specified base. -/
theorem naturalFunction_affineLine {P : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P (schemeStack S₀))
    (w : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → Γ(T, ⊤))
    (inv : ∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (x ⟶ y) → w T x = w T y)
    (nat : ∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f.appTop (w T x)) :
    ∃ r : StackInGroupoids.Hom P (schemeStack 𝔸),
      r.vcomp (HodgeAtoms.schemeStackMap a₀) = p ∧
      ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
        (((r.app ⟨op T⟩).toFunctor.obj x).down.as : T ⟶ 𝔸).appTop X₀ = w T x := by
  let D := 𝔸
  let q : D ⟶ S₀ := a₀
  let X : Γ(D, ⊤) := X₀
  let base := fun (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) =>
    ((p.app ⟨op T⟩).toFunctor.obj x).down.as
  have spec (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) :=
    affineLine_existsUnique_point T (base T x) (w T x)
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
  refine ⟨r,comm,?_⟩
  intro T x
  rw [er]
  exact (hk T x).2

end HodgeAtoms.Stack
