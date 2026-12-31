module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_cap_unique
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Transport on the source of a bivariant class pushes the cap on its own
target along the same isomorphism. -/
@[blueprint "HodgeAtoms.trrChow_transport_cap"]
theorem trrChow_transport_cap (C : ChowSituation.{0}) {A B W : Scheme}
    (sA : A ⟶ C.S) [LocallyOfFiniteType sA]
    (sB : B ⟶ C.S) [LocallyOfFiniteType sB]
    (sW : W ⟶ C.S) [LocallyOfFiniteType sW]
    (v : A ⟶ W) [LocallyOfFiniteType v] (hv : v ≫ sW = sA)
    (u : B ⟶ W) [LocallyOfFiniteType u] (hu : u ≫ sW = sB)
    (θ : A ≅ B) (hθ : θ.hom ≫ u = v) (hb : θ.hom ≫ sB = sA) (p : ℤ)
    (c : BivariantClass C (gysinSystemOfInvertible C) sA sW v hv p)
    (n : ℤ) (z : chowGroup C sW n) :
    (bivariantTransport C (gysinSystemOfInvertible C) sA sB sW v hv u hu θ hθ p
      (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) c).capTarget C
        (gysinSystemOfInvertible C) sB sW u hu p n z =
      chowPushforwardOfIso C sA sB θ.hom hb (n - p)
        (c.capTarget C (gysinSystemOfInvertible C) sA sW v hv p n z) := by
  rw [BivariantClass.capTarget, BivariantClass.capTarget, bivariantTransport_cap,
    bivariantTransportCap, AddMonoidHom.comp_apply, chowPushforwardOfIso_comp_apply,
    chowPushforwardOfIso_comp_apply]
  apply chowPushforwardOfIso_congr_apply
  simp only [pullbackIdIso_inv_eq_fst, transportPullbackIso_hom_fst]

/-- A test of a bivariant class on a smooth scheme whose fibre is smooth of
expected dimension computes the ordinary Gysin map if it takes the fundamental
class to the fundamental class. -/
@[blueprint "HodgeAtoms.trrChow_restrict_gysin"]
theorem trrChow_restrict_gysin {k : Type} [Field k] {X Y T W : Scheme}
    (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX]
    (sY : Y ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ sY = sX)
    (g : T ⟶ Y) [LocallyOfFiniteType g] [Smooth (g ≫ sY)]
    (sW : W ⟶ (fieldChowSituation k).S) [Smooth sW]
    (u : W ⟶ T) [LocallyOfFiniteType u] (hu : u ≫ (g ≫ sY) = sW)
    (θ : Limits.pullback f g ≅ W) (hθ : θ.hom ≫ u = pullback.snd f g)
    (hb : θ.hom ≫ sW = pullback.fst f g ≫ sX) (d e : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension sW d)
    (he : Stacks.AlgebraicGeometry.RelativeDimension (g ≫ sY) e)
    (p : ℤ) (hp : p = (e : ℤ) - d)
    (c : BivariantClass (fieldChowSituation k) (gysinSystemOfInvertible (fieldChowSituation k))
      sX sY f hf p)
    (hc : c.cap g e (fundamentalChowClass (fieldChowSituation k) (g ≫ sY) e) =
      fundamentalChowClass (fieldChowSituation k) (pullback.fst f g ≫ sX) (e - p))
    (n : ℤ) (z : chowGroup (fieldChowSituation k) (g ≫ sY) n) :
    chowPushforwardOfIso (fieldChowSituation k) (pullback.fst f g ≫ sX) sW θ.hom hb
      (n - p) (c.cap g n z) =
      smoothGysinChow (fieldChowSituation k) sW (g ≫ sY) hu p n z := by
  subst p
  let C := fieldChowSituation k
  let G := gysinSystemOfInvertible C
  have hG : G.IsNaturalUnderBaseChangeIso := gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C
  let v := pullback.snd f g
  let sA := pullback.fst f g ≫ sX
  have hv : v ≫ (g ≫ sY) = sA := pullbackSnd_comp_structureMorphism_eq C sX sY f hf g
  let q := (e : ℤ) - d
  let a := bivariantRestriction C G sX sY f hf g q hG c
  let b := bivariantTransport C G sA sW (g ≫ sY) v hv u hu θ hθ q hG a
  have act (m : ℤ) (x : chowGroup C (g ≫ sY) m) :
      b.capTarget C G sW (g ≫ sY) u hu q m x =
        chowPushforwardOfIso C sA sW θ.hom hb (m - q) (c.cap g m x) := by
    exact (trrChow_transport_cap C sA sW (g ≫ sY) v hv u hu θ hθ hb q a m x).trans
      (congrArg _ (bivariantRestriction_capTarget hG c g m x))
  have hfund := act e (fundamentalChowClass C (g ≫ sY) e)
  rw [hc, chowPushforwardOfIso_fundamentalChowClass, BivariantClass.capTarget,
    chowGroupCongr_fundamentalChowClass] at hfund
  have heq : b = smoothGysinClass C sW (g ≫ sY) hu q := by
    refine trrChow_cap_gysin sW (g ≫ sY) hu e he d hd b ?_
    apply chowPushforwardOfIso_injective C (pullback.fst u (𝟙 T) ≫ sW) sW
      (pullbackIdIso u).inv (pullbackIdIso_inv_comp _ _) _
    rw [chowPushforwardOfIso_fundamentalChowClass]
    exact hfund
  have hz := (act n z).symm
  rw [heq] at hz
  exact hz

end HodgeAtoms
