module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_cartesian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Restriction of a marked lift along an augmented split test is unique. -/
theorem markedLift_restrict {n : ℕ} (i : Fin n) :
      let obj {R : CommRingCat.{u}} (x : Family n (Spec R)) :
          (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
            (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ v : markedCurveInfinitesimalLifts (familyOf y) i N,
              let arrow := (familyHom t.fiber).left.hom ≫
                pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              ∃! w : markedCurveInfinitesimalLifts (familyOf x) i P,
                arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) w.val =
                  (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op v.val := by
  intro obj
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro R A f x y t ht N P g hl hr v arrow
  let T := Spec (CommRingCat.of (TrivSqZeroExt A P))
  let p := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom A P))
  let q := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
  let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom)
  let l := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
  let m := Spec.map (CommRingCat.ofHom g)
  have hp : m ≫ q = p ≫ t.base := by
    rw [ht, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hl)
  have hk : k ≫ m = t.base ≫ l := by
    rw [ht, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change (g z).fst = f z.fst
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z, map_add, hl]
    rw [TrivSqZeroExt.fst_add, hr, add_zero]
    rfl
  obtain ⟨sq, mark⟩ := markedLift_arrow_cartesian t
  let ev (U : Scheme.{u}) := (evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op U)
  let a := (familyOf y).space.left.obj.map m.op v.val
  have ha : (familyOf y).space.hom.hom.app (op T) a = p ≫ t.base := by
    have h := congrArg (fun r => r v.val) ((familyOf y).space.hom.hom.naturality m.op)
    refine h.trans ?_
    change m ≫ (familyOf y).space.hom.hom.app _ v.val = _
    exact (congrArg (fun z => m ≫ z) v.property.1).trans hp
  obtain ⟨w, hw, hb⟩ := Types.exists_of_isPullback (sq.map (ev T)) a p ha
  change arrow.app (op T) w = a at hw
  change (familyOf x).space.hom.hom.app (op T) w = p at hb
  refine ⟨⟨w, hb, ?_⟩, hw, ?_⟩
  · apply Types.ext_of_isPullback (sq.map (ev (Spec A)))
    · refine (congrArg (fun r => r w) (arrow.naturality k.op)).trans ?_
      change (familyOf y).space.left.obj.map k.op (arrow.app _ w) = _
      rw [hw]
      dsimp only [a]
      rw [← Functor.map_comp_apply, ← op_comp, hk, op_comp, Functor.map_comp_apply, v.property.2]
      refine (congrArg (fun r => r (𝟙 (Spec R))) ((familyOf y).marking i |>.hom.naturality t.base.op)).symm.trans ?_
      refine Eq.trans ?_ (congrArg (fun r => r.app (op (Spec A)) (𝟙 _)) (mark i)).symm
      change ((familyOf y).marking i).hom.app _ (t.base ≫ 𝟙 _) = ((familyOf y).marking i).hom.app _ (𝟙 _ ≫ t.base)
      rw [Category.comp_id, Category.id_comp]
    · refine (congrArg (fun r => r w) ((familyOf x).space.hom.hom.naturality k.op)).trans ?_
      change k ≫ (familyOf x).space.hom.hom.app _ w = _
      refine (congrArg (fun z => k ≫ z) hb).trans ?_
      refine Eq.trans ?_ (congrArg (fun r => r.hom.app (op (Spec A)) (𝟙 _))
        ((familyOf x).marking_comp_hom i)).symm
      change k ≫ p = 𝟙 (Spec A)
      rw [← Spec.map_comp]
      exact Spec.map_id A
  · intro z hz
    apply Subtype.ext
    exact Types.ext_of_isPullback (sq.map (ev T)) (hz.trans hw.symm) (z.property.1.trans hb.symm)

end HodgeAtoms.Stack
