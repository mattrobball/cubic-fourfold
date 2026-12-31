module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L : MarkedLineSystem Y n}

/-- Every nonnegative tensor power of a linearized system of lines on marked curves inherits a linearization. -/
@[blueprint "HodgeAtoms.frameLiftPower"]
theorem frameLiftPower (V : FrameLineLift G L) (r : ℕ) :
    Nonempty (FrameLineLift G (L.power r)) := by
  have key : ∀ {C₁ C₂ : Scheme.{0}} (k : C₁ ⟶ C₂)
      {M₁ M₂ : InvertibleSheaf C₂} {N₁ N₂ : InvertibleSheaf C₁}
      (α : M₂ ≅ M₁) (β : N₂ ≅ N₁)
      (Lc : (InvertibleSheaf.pullback k).obj M₁ ≅ N₁)
      (Ld : (InvertibleSheaf.pullback k).obj M₂ ≅ N₂)
      (h : (InvertibleSheaf.pullback k).mapIso α ≪≫ Lc = Ld ≪≫ β),
      (InvertibleSheaf.pullback k).mapIso (TauCeti.tensorPowMapIso α r) ≪≫
          ((InvertibleSheaf.pullback k).mapTensorPowIso M₁ r ≪≫
            TauCeti.tensorPowMapIso Lc r) =
        ((InvertibleSheaf.pullback k).mapTensorPowIso M₂ r ≪≫
          TauCeti.tensorPowMapIso Ld r) ≪≫ TauCeti.tensorPowMapIso β r := by
    intro C₁ C₂ k M₁ M₂ N₁ N₂ α β Lc Ld h
    rw [← Iso.trans_assoc, Functor.mapTensorPowIso_naturality, Iso.trans_assoc,
      ← MarkedLineSystem.tensorPowMapIso_trans
        ((InvertibleSheaf.pullback k).mapIso α) Lc r,
      h, MarkedLineSystem.tensorPowMapIso_trans Ld β r, Iso.trans_assoc]
  refine ⟨{
    iso := fun {S C} g x y e => TauCeti.tensorPowMapIso (V.iso g x y e) r
    unit := by
      intro S C x e
      rw [V.unit x e]
      exact TauCeti.tensorPowMapIso_refl _ r
    mul := by
      intro S C g h x y z ex ey ez
      rw [V.mul g h x y z ex ey ez, MarkedLineSystem.tensorPowMapIso_trans]
      exact rfl
    natural := by
      intro S T C D a g h hg x y u v e e' k sq hm ex ey
      exact key k _ _ _ _ (V.natural (_hg := hg) e e' k sq hm ex ey)
  }⟩

end HodgeAtoms
