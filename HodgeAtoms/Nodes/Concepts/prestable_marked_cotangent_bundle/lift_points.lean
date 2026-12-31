module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.ideal_inclusion
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zero section is surjective on points, so the underlying map of a lift
in a scheme presentation is the underlying map of the constant lift. -/
theorem markedLift_chart_points {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) (N : ModuleCat.{u} R)
    {Y : Scheme.{u}} (a : Spec R ⟶ Y)
    (e : C.space.left.obj ≅ yoneda.obj Y)
    (hm : yoneda.map a ≫ e.inv = (C.marking i).hom)
    (v : markedCurveInfinitesimalLifts C i N) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let T := Spec (CommRingCat.of (TrivSqZeroExt R N))
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let t : T ⟶ Y := e.hom.app (op T) v.val
    ∀ y : T, t y = (r ≫ a) y := by
  intro T r t y
  let : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
  obtain ⟨hk, hr, _⟩ := markedSplitIdealInclusion R N
  have : IsFirstOrderThickening k :=
    (isFirstOrderThickening_iff k).mpr ⟨hk.1, by rw [← pow_two, hk.2, Scheme.IdealSheafData.zero_eq_bot]⟩
  have hs : e.hom.app (op (Spec R)) (C.space.left.obj.map k.op v.val) = k ≫ t :=
    congrArg (fun l => l v.val) (e.hom.naturality k.op)
  have h₀ : e.inv.app (op (Spec R)) a = (C.marking i).hom.app (op (Spec R)) (𝟙 _) := by
    have h := congrArg (fun l => l.app (op (Spec R)) (𝟙 _)) hm
    change e.inv.app (op (Spec R)) (𝟙 _ ≫ a) = _ at h
    rw [Category.id_comp] at h
    exact h
  have H : k ≫ t = k ≫ r ≫ a := by
    rw [← Category.assoc, hr, Category.id_comp, ← hs, v.property.2, ← h₀]
    exact (e.app (op (Spec R))).toEquiv.apply_symm_apply a
  obtain ⟨z, rfl⟩ := k.surjective y
  exact congrArg (fun m : Spec R ⟶ Y => m z) H

end HodgeAtoms.Stack
