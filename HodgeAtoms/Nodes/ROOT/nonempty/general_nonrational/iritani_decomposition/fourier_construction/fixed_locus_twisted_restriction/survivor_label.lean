module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_character

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_ordinary
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
/-- The label formula transports along identifications of its base, group,
source, target, cocone, bundle and scalar function. -/
theorem bigJFixed_label_congr {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
    {Y : StackInGroupoids.{0}}
    {p : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor.comp
        ((Over.forget S).op.toPseudofunctor.comp Y.toSchPseudofunctor)}
    {K : StackFiniteLocallyFreeModule Y} {v : ∀ U : Over S, (U ⟶ H.X) → Γ(U.left, ⊤)}
    (h : BigJFixedLabelWeight H X Y p K v)
    {S' : Scheme.{0}} {H' : Grp (Over S')} {X' : FppfSliceStack S'}
    {Y' : StackInGroupoids.{0}}
    {p' : (trivialCoherentAction (yonedaGrp.obj H') X'.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H'))).toPseudofunctor.comp
        ((Over.forget S').op.toPseudofunctor.comp Y'.toSchPseudofunctor)}
    {K' : StackFiniteLocallyFreeModule Y'} {v' : ∀ U : Over S', (U ⟶ H'.X) → Γ(U.left, ⊤)}
    (hs : S = S') (hh : H ≍ H') (hx : X ≍ X') (hy : Y = Y') (hp : p ≍ p')
    (hk : K ≍ K') (hv : v ≍ v') : BigJFixedLabelWeight H' X' Y' p' K' v' := by
  subst hs hy
  cases hh
  cases hx
  cases hp
  cases hk
  cases hv
  exact h

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
attribute [local irreducible] stackActionQuotientSlicePresentation

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "split" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm

/-- A character decomposition on the quotient gives both the ordinary
line of the fixed map and the scalar on each label of its marked curve. -/
theorem bigJFixed_survivor_label (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let m := (coherentActionUnderlyingMap T F A X.stack X.action α).left
    ∀ {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F A (𝟙 _) d)
      (E : StackFiniteLocallyFreeModule (OnBase F).X) (χ : ULift.{0} (Fin 1) →₀ ℤ),
    let p := (trivialActionQuotientProjection T F d hd).left
    let r := (stackActionQuotientForget T F A).left
    Nonempty ((PB q L).carrier ≅ (stackFiniteLocallyFree_tensor (PB p E)
      (PB r (torusCharacterLine split χ))).carrier) →
    ∀ {D : PrestableTheory Y n β} (μ₁ : D.CurveModel),
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
      BigJFixedLabelWeight T F ⟨markedCurveStack n,hG,hS⟩ (a ≫ c) N
        (fun U g => (charUnit split χ (𝟙 U ≫ g)).val) ∧
      Nonempty (E.carrier ≅ (PB m (stackFiniteLocallyFree_pullback (Z := (stableMapDMRealization Y n β).X)
        (Y := ⟨markedCurveStack n,hG,hS⟩) (D.p ≫ μ₁.b) N)).carrier) := by
  intro X F A α Q q L hL B c m d hd E χ p r h D μ₁
  let V := stackActionQuotientSlicePresentation T F A
  obtain ⟨w⟩ := stackActionQuotientLabelledCell_exists T F T (Iso.refl T) _ _ rfl rfl
  obtain ⟨j,hj⟩ := exists_isSliceInclusion V.1
  have hw := bigJFixed_twist_weight (k := ℂ) F w hj hd E split χ
  have H := bigJFixed_marked_label Y hT n β i F α L hL w hj _ h.some
    (fun U g => (charUnit split χ (𝟙 U ≫ g)).val)
    (bigJFixed_label_congr hw rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl)
  refine H.elim fun a u => u.elim fun hG u => u.elim fun hS u => u.elim fun N u => ?_
  refine ⟨a,hG,hS,N,u.1,u.2.1,u.2.2,?_⟩
  have z := bigJFixed_survivor_atlas F X.stack X.action α hd E χ L h
  have k := bigJFixed_survivor_ordinary Y hT n β i L hL μ₁ u.2.1
  exact ⟨z.some ≪≫ stackFiniteLocallyFree_pullbackCarrierIso m k.some⟩

end HodgeAtoms.Stack
