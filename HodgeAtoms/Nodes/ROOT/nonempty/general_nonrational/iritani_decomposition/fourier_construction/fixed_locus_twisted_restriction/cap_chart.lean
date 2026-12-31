module
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- In a split chart a closed inclusion admitting lifts at the marking
identifies all split square-zero lifts of that marking. -/
theorem bigJFixed_cap_chart {R : CommRingCat.{0}} {n m : ℕ}
    (F : MarkedCurveFamily (Spec R) n) (G : MarkedCurveFamily (Spec R) m)
    (i : Fin n) (j : Fin m) (c : F.space.left.obj ⟶ G.space.left.obj)
    (over : c ≫ G.space.hom.hom = F.space.hom.hom)
    (mark : (F.marking i).hom ≫ c = (G.marking j).hom)
    {X Y : Scheme.{0}} (a : X ⟶ Y) [Mono a]
    (e : F.space.left.obj ≅ yoneda.obj X) (d : G.space.left.obj ≅ yoneda.obj Y)
    (square : c ≫ d.hom = e.hom ≫ yoneda.map a)
    (s : Spec R ⟶ X) (hs : e.hom.app _ ((F.marking i).hom.app (op (Spec R)) (𝟙 _)) = s)
    (lift : ∀ (T : Scheme.{0}) (z : Spec R ⟶ T) [Surjective z] (v : T ⟶ Y),
      z ≫ v = s ≫ a → ∃ w : T ⟶ X, w ≫ a = v)
    (N : ModuleCat.{0} R) :
    ∃ l : markedCurveInfinitesimalLifts F i N ≃ markedCurveInfinitesimalLifts G j N,
      ∀ v, (l v).val = c.app _ v.val := by
  let : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let W := Spec (CommRingCat.of (TrivSqZeroExt R N))
  let z : Spec R ⟶ W := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
  have eq (T : Scheme.{0}) (p : F.space.left.obj.obj (op T)) :
      d.hom.app _ (c.app _ p) = e.hom.app _ p ≫ a :=
    congrArg (fun k => k.app (op T) p) square
  have inj (T : Scheme.{0}) : Function.Injective (c.app (op T)) := by
    intro p q h
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).1
    apply (cancel_mono a).mp
    rw [← eq, ← eq, h]
  have hm : c.app _ ((F.marking i).hom.app (op (Spec R)) (𝟙 _)) =
      (G.marking j).hom.app (op (Spec R)) (𝟙 _) :=
    congrArg (fun k => k.app (op (Spec R)) (𝟙 _)) mark
  let f (v : markedCurveInfinitesimalLifts F i N) : markedCurveInfinitesimalLifts G j N :=
    ⟨c.app _ v.val, (congrArg (fun k => k.app (op W) v.val) over).trans v.property.1,
      (congrArg (fun k => k v.val) (c.naturality z.op).symm).trans
        ((congrArg (c.app _) v.property.2).trans hm)⟩
  refine ⟨Equiv.ofBijective f ⟨fun v w h => Subtype.ext (inj W (congrArg Subtype.val h)), ?_⟩, fun _ => rfl⟩
  intro v
  have hz : z ≫ d.hom.app (op W) v.val = s ≫ a := by
    refine (congrArg (fun k => k v.val) (d.hom.naturality z.op).symm).trans ?_
    change d.hom.app _ (G.space.left.obj.map z.op v.val) = _
    rw [show G.space.left.obj.map z.op v.val = _ from v.property.2, ← hm, eq, hs]
  have hz₀ : IsFirstOrderThickening z := IsFirstOrderThickening.SpecMap_fstHom
  have : Surjective z := (IsFirstOrderThickening.isThickening z).toSurjective
  obtain ⟨u,hu⟩ := lift W z _ hz
  obtain ⟨p,hp⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (op W))).2 u
  have hc : c.app _ p = v.val := by
    apply (ConcreteCategory.bijective_of_isIso (d.hom.app (op W))).1
    rw [eq, hp, hu]
  refine ⟨⟨p, ?_, ?_⟩, Subtype.ext hc⟩
  · exact (congrArg (fun k => k.app (op W) p) over).symm.trans
      ((congrArg (G.space.hom.hom.app _) hc).trans v.property.1)
  · apply inj (Spec R)
    exact (congrArg (fun k => k p) (c.naturality z.op)).trans
      ((congrArg (G.space.left.obj.map z.op) hc).trans (v.property.2.trans hm.symm))
end HodgeAtoms
