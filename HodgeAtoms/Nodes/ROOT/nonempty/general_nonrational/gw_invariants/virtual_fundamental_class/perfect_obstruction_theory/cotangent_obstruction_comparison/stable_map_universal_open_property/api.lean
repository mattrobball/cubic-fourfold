module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Unfolding equation for `stableMapUniversalOpenProperty`. -/
theorem stableMapUniversalOpenProperty_iff {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y)) :
    stableMapUniversalOpenProperty y p q h F ↔
      (∀ (T' : Scheme.{u}) (h' : StackInGroupoids.Hom (schemeStack T') B)
        (v' : T' ⟶ S)
        (_hv' : Cell(twoFibreProductStack q h', schemeStack S;
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
        (R' : SpaceRep q h'),
        (∀ (V : Scheme.{u}) (v : V ⟶ T')
          (a₁ a₂ : moduli.X.toSchPseudofunctor.obj ⟨op V⟩)
          (η₁ : (p.app ⟨op V⟩).toFunctor.obj a₁ ≅
            (h'.app ⟨op V⟩).toFunctor.obj
              (ULift.up (Discrete.mk v) : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
          (η₂ : (p.app ⟨op V⟩).toFunctor.obj a₂ ≅
            (h'.app ⟨op V⟩).toFunctor.obj
              (ULift.up (Discrete.mk v) : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩)),
          (∀ (W : Scheme.{u}) (w : W ⟶ V) (z : R'.space.obj (op W))
            (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
              (ULift.up (Discrete.mk (w ≫ v)) :
                (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
            stableMapInducedYPoint p q F h' V v a₁ η₁ R' W w z hz =
              stableMapInducedYPoint p q F h' V v a₂ η₂ R' W w z hz) →
          ∃! φ : a₁ ≅ a₂, ((p.app ⟨op V⟩).toFunctor.mapIso φ).hom ≫ η₂.hom = η₁.hom) ∧
        (∀ (V : Scheme.{u}) (v : V ⟶ T')
          (k : Limits.pullback R'.toBase (yoneda.map v) ⟶ yoneda.obj Y),
          k ≫ yoneda.map y =
            (Limits.pullback.snd R'.toBase (yoneda.map v)) ≫ yoneda.map (v ≫ v') →
          ∃ V0 : V.Opens, ∀ (W : Scheme.{u}) (w : W ⟶ V),
            ((∃ (a : moduli.X.toSchPseudofunctor.obj ⟨op W⟩)
              (η : (p.app ⟨op W⟩).toFunctor.obj a ≅
                (h'.app ⟨op W⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (w ≫ v)) :
                    (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
              ∀ (D : Scheme.{u}) (d : D ⟶ W)
                (z : R'.space.obj (op D))
                (hz : ((R'.equiv (op D)).obj (ULift.up (Discrete.mk z))).snd =
                  (ULift.up (Discrete.mk (d ≫ w ≫ v)) :
                    (schemeStack T').toSchPseudofunctor.obj ⟨op D⟩))
                (pt : (Limits.pullback R'.toBase (yoneda.map v)).obj (op D)),
                (Limits.pullback.snd R'.toBase (yoneda.map v)).app (op D) pt = d ≫ w →
                (Limits.pullback.fst R'.toBase (yoneda.map v)).app (op D) pt = z →
                (stableMapInducedYPoint p q F h' W (w ≫ v) a η R' D d z
                    (by simpa [Category.assoc] using hz)).down.as =
                  k.app (op D) pt) ↔
             ∃ g : W ⟶ V0.toScheme, g ≫ V0.ι = w))) := by
  rfl

end HodgeAtoms.Stack
