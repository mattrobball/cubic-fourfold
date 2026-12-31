module
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

/-- The universal first-order vector of a marking distinguishes coefficient
maps and is compatible with every change of affine test. -/
theorem bigJFixed_branch_universal {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    let obj {R : CommRingCat.{0}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let sections {R : CommRingCat.{0}} (x : Family n (Spec R)) : ModuleCat.{0} R :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    ∃ v : ∀ (R : CommRingCat.{0}) (x : Family n (Spec R)),
        markedCurveInfinitesimalLifts (familyOf x) i (sections x),
      (∀ (R : CommRingCat.{0}) (x : Family n (Spec R)) (P : ModuleCat.{0} R),
        Function.Injective (fun φ : sections x ⟶ P =>
          (familyOf x).space.left.obj.map (Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.map φ.hom).toRingHom)).op (v R x).val)) ∧
      ∀ {R A : CommRingCat.{0}} (f : R ⟶ A) (x : Family n (Spec A)) (y : Family n (Spec R))
        (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
        (g : TrivSqZeroExt R (sections y) →+* TrivSqZeroExt A (sections x)),
        (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
        (∀ s, L.carrier.val.map t.op s = (g (TrivSqZeroExt.inr s)).snd) →
        (HodgeAtoms.markedCurveTotalMap t).app _ (v A x).val =
          (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (v R y).val := by
  intro obj sections
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨_,e,he⟩ := (isPrestableMarkedCotangentRepresentation_iff i hG hS).mp h
  refine ⟨fun R x => e R x (sections x) (𝟙 _), ?_, ?_⟩
  · intro R x P
    have H (φ : sections x ⟶ P) :
        (familyOf x).space.left.obj.map (Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.map φ.hom).toRingHom)).op (e R x (sections x) (𝟙 _)).val =
          (e R x P φ).val := by
      have H := he (𝟙 R) x x (𝟙 (obj x)) (by simp [obj]) (sections x) P
        (TrivSqZeroExt.map φ.hom).toRingHom (fun r => TrivSqZeroExt.map_inl φ.hom r)
        (fun s => by simp) (𝟙 _) φ (fun a => by
          have hid : L.carrier.val.map (𝟙 (obj x)).op a = a := by
            rw [op_id]
            exact congrArg (fun m => m.hom a) (L.carrier.val.map_id (op (obj x)))
          rw [hid]
          exact (TrivSqZeroExt.snd_map φ.hom (TrivSqZeroExt.inr a)).symm)
      exact H.symm.trans (congrArg (fun m => m.app _ (e R x P φ).val)
        (HodgeAtoms.markedCurveTotalMap_id (obj x)))
    intro φ ψ heq
    exact (e R x P).injective (Subtype.ext ((H φ).symm.trans (heq.trans (H ψ))))
  · intro R A f x y t ht g hl hr hm
    exact he f x y t ht _ _ g hl hr (𝟙 _) (𝟙 _) hm
end HodgeAtoms.Stack
