module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.expansion_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.kirwan_eval

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- Agreement of localized loops on the center and special fibre determines the
constant equivariant coefficient at infinity at every loop order. -/
theorem masterBorel_expansion_eval_zero_infinity_eq
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let ρ := masterBorelRestriction (R := ℂ) X I g
    ∀ (eX : Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint X) ℂ),
      eX Polynomial.X = borelLambda (ComplexPoint X) ℂ →
      ∀ (v w : LocalizedBorelLoopCohomology (ComplexPoint W) ℂ)
        (a b : ℤ → BorelCohomologyRing (ComplexPoint W) ℂ),
        BorelLoopExpansionAtInfinity (ComplexPoint W) ℂ v a →
        BorelLoopExpansionAtInfinity (ComplexPoint W) ℂ w b →
        (masterBorelRestrictionHom X I g v).2 = (masterBorelRestrictionHom X I g w).2 →
        ∀ i, (eX.symm (ρ (a i)).1).coeff 0 = (eX.symm (ρ (b i)).1).coeff 0 := by
  dsimp only
  intro eX heX v w a b ha hb heq i
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let ρ := masterBorelRestriction (R := ℂ) X I g
  have hd : BorelLoopExpansionAtInfinity (ComplexPoint W) ℂ (v - w) (fun j => a j - b j) := by
    simpa only [neg_one_zsmul, sub_eq_add_neg] using
      borelLoopExpansionAtInfinity_add (ComplexPoint W) ℂ ha
        (borelLoopExpansionAtInfinity_zsmul (ComplexPoint W) ℂ (-1) hb)
  have hzero : (masterBorelRestrictionHom X I g (v - w)).2 = 0 := by
    rw [map_sub, Prod.snd_sub, heq, sub_self]
  rw [masterBorelRestrictionHom_apply] at hzero
  apply masterBorel_eval_zero_infinity_eq_of_restrictions_eq X I r hr hcodim g eX heX
  · have hf : ∀ (t : ℂˣ) (x : ComplexPoint Z),
        Point.continuousMap g.centerComponent (t • x) = t • Point.continuousMap g.centerComponent x :=
      masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
    have hz : localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) hf (v - w) = 0 :=
      congrArg Prod.fst hzero
    have ht : ∀ (t : ℂˣ) (x : ComplexPoint Z), t • x = x := fun _ _ => rfl
    have hp := borelLoopExpansionAtInfinity_pullback (ComplexPoint Z) ht
      (Point.continuousMap g.centerComponent) hf _ _ hd
    rw [hz] at hp
    have hc := borelLoopExpansionAtInfinity_zero_coeff_of_trivial (ComplexPoint Z) ht hp i
    rw [masterBorelRestriction_apply, masterBorelRestriction_apply]
    exact sub_eq_zero.mp ((map_sub (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap g.centerComponent) hf) (a i) (b i)).symm.trans hc)
  · have hf : ∀ (t : ℂˣ) (x : ComplexPoint Xt),
        Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x :=
      masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)
    have hz : localizedBorelPullback (R := ℂ) (Point.continuousMap g.special) hf (v - w) = 0 :=
      congrArg Prod.snd hzero
    have ht : ∀ (t : ℂˣ) (x : ComplexPoint Xt), t • x = x := fun _ _ => rfl
    have hp := borelLoopExpansionAtInfinity_pullback (ComplexPoint Xt) ht
      (Point.continuousMap g.special) hf _ _ hd
    rw [hz] at hp
    have hc := borelLoopExpansionAtInfinity_zero_coeff_of_trivial (ComplexPoint Xt) ht hp i
    rw [masterBorelRestriction_apply, masterBorelRestriction_apply]
    exact sub_eq_zero.mp ((map_sub (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap g.special) hf) (a i) (b i)).symm.trans hc)

end HodgeAtoms
