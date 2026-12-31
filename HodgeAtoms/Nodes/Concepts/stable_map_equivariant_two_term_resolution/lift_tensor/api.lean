module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L K : MarkedLineSystem Y n}

/-- Tensor products of two linearized systems of lines on marked curves inherit a linearization. -/
@[blueprint "HodgeAtoms.frameLiftTensor"]
theorem frameLiftTensor (V : FrameLineLift G L) (W : FrameLineLift G K) :
    Nonempty (FrameLineLift G (L.tensor K)) := by
  have ht_refl : ∀ {X : Scheme.{0}} {A B' : InvertibleSheaf X},
      MarkedLineSystem.tensorIso (Iso.refl A) (Iso.refl B') =
        Iso.refl (A.tensorProduct B') := by
    intro X A B'
    unfold MarkedLineSystem.tensorIso
    rw [InvertibleSheaf.tensorProductCongrLeft_refl,
      InvertibleSheaf.tensorProductCongrRight_refl, Iso.refl_trans]
  have key : ∀ {C₁ C₂ : Scheme.{0}} (f : C₁ ⟶ C₂)
      {A₂ A₁ B₂ B₁ : InvertibleSheaf C₂} {M₂ M₁ N₂ N₁ : InvertibleSheaf C₁}
      (α₂ : A₂ ≅ A₁) (β₂ : B₂ ≅ B₁) (α₁ : M₂ ≅ M₁) (β₁ : N₂ ≅ N₁)
      (α : (InvertibleSheaf.pullback f).obj A₂ ≅ M₂)
      (β : (InvertibleSheaf.pullback f).obj B₂ ≅ N₂)
      (u : (InvertibleSheaf.pullback f).obj A₁ ≅ M₁)
      (v : (InvertibleSheaf.pullback f).obj B₁ ≅ N₁),
      (InvertibleSheaf.pullback f).mapIso α₂ ≪≫ u = α ≪≫ α₁ →
      (InvertibleSheaf.pullback f).mapIso β₂ ≪≫ v = β ≪≫ β₁ →
      (InvertibleSheaf.pullback f).mapIso (MarkedLineSystem.tensorIso α₂ β₂)
        ≪≫ (InvertibleSheaf.pullbackTensorProductIso f A₁ B₁
          ≪≫ MarkedLineSystem.tensorIso u v)
      = (InvertibleSheaf.pullbackTensorProductIso f A₂ B₂
          ≪≫ MarkedLineSystem.tensorIso α β)
        ≪≫ MarkedLineSystem.tensorIso α₁ β₁ := by
    intro C₁ C₂ f A₂ A₁ B₂ B₁ M₂ M₁ N₂ N₁ α₂ β₂ α₁ β₁ α β u v hα hβ
    rw [← Iso.trans_assoc, MarkedLineSystem.pullback_tensorIso, Iso.trans_assoc,
      ← MarkedLineSystem.tensorIso_trans, hα, hβ, MarkedLineSystem.tensorIso_trans,
      ← Iso.trans_assoc]
  refine ⟨{
    iso := fun g x y e => MarkedLineSystem.tensorIso (V.iso g x y e) (W.iso g x y e)
    unit := ?_
    mul := ?_
    natural := ?_ }⟩
  · intro S C x e
    show MarkedLineSystem.tensorIso (V.iso 1 x x e) (W.iso 1 x x e) = Iso.refl _
    rw [V.unit x e, W.unit x e]
    exact ht_refl
  · intro S C g h x y z ex ey ez
    show MarkedLineSystem.tensorIso (V.iso (g * h) x z ez) (W.iso (g * h) x z ez)
      = MarkedLineSystem.tensorIso (V.iso g y z ey) (W.iso g y z ey)
        ≪≫ MarkedLineSystem.tensorIso (V.iso h x y ex) (W.iso h x y ex)
    rw [V.mul g h x y z ex ey ez, W.mul g h x y z ex ey ez, MarkedLineSystem.tensorIso_trans]
  · intro S T C D a g h hg x y u v e e' k sq hm ex ey
    exact key k (V.iso g x y e) (W.iso g x y e) (V.iso h u v e') (W.iso h u v e')
      (L.iso (⟨k, sq, hm, ey⟩ : MarkedCartesianMap a v.marked y.marked))
      (K.iso (⟨k, sq, hm, ey⟩ : MarkedCartesianMap a v.marked y.marked))
      (L.iso (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked))
      (K.iso (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked))
      (V.natural hg e e' k sq hm ex ey) (W.natural hg e e' k sq hm ex ey)

end HodgeAtoms
