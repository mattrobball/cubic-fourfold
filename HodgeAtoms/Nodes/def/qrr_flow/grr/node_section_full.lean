module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- Inserting the extra mark at the attaching section is fully faithful on the matched fibres. -/
theorem qrrFlowGRRSectionFull (A : SmoothProjectiveComplexVariety)
    (n : ℕ) (I : Finset (Fin n)) (d₁ d₂ : H₂(A))
    (U : StackOver B₀)
    (hU : IsSeparatedDMFiniteType U)
    (left : StackOver.Hom U M(A,I.card+1,d₁))
    (right : StackOver.Hom U M(A,Iᶜ.card+2,d₂))
    (matched : IsTwoCartesian left.left right.left ev(A,I.card+1,d₁,Fin.last I.card)
    ev(A,Iᶜ.card+2,d₂,0))
    (W : StackOver B₀)
    (wideLeft : StackOver.Hom W M(A,I.card+2,d₁))
    (wideRight : StackOver.Hom W M(A,Iᶜ.card+2,d₂))
    (wideMatched : IsTwoCartesian wideLeft.left wideRight.left
    ev(A,I.card+2,d₁,Fin.last (I.card+1)) ev(A,Iᶜ.card+2,d₂,0))
    (stableLeft : d₁ ≠ 0 ∨ 3 ≤ I.card + 1)
    (sec : ForgettingMarkedSection A (I.card+1) d₁ stableLeft (Fin.last I.card))
    (toWide : StackOver.Hom U W)
    (toWide_left : Nonempty ((toWide.left ≫ wideLeft.left :
    U.X.toSchPseudofunctor ⟶ M(A,I.card+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left))
    (toWide_right : Nonempty ((toWide.left ≫ wideRight.left :
    U.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ right.left))
    (T : Scheme.{0}) :
    (toWide.left.app ⟨op T⟩).toFunctor.Full ∧ (toWide.left.app ⟨op T⟩).toFunctor.Faithful := by
  let s : ∀ i : Fin (I.card+1), ForgettingMarkedSection A (I.card+1) d₁ stableLeft i :=
    fun i => if h : Fin.last I.card = i then h ▸ sec else
      Classical.choice (show Nonempty (ForgettingMarkedSection A (I.card+1) d₁ stableLeft i) from by
        obtain ⟨t, u, ht, hu⟩ := forgettingMarkedSection_exists A _ d₁ stableLeft i
        exact ⟨⟨u, t, ht, hu⟩⟩)
  have h := (forgettingSectionDivisors A _ d₁ stableLeft s
    (stableMapDMRealization_dm A _ d₁) (stableMapDMRealization_dm A _ d₁)).2.1 (Fin.last I.card)
  have he : s (Fin.last I.card) = sec := by simp [s]
  dsimp only at h
  rw [he] at h
  obtain ⟨hsf,hsl⟩ := isClosedImmersion_fibrewise_fullyFaithful sec.hom.left
    ((isStackRegularClosedImmersionOfCodimension_iff 1 _).mp h).1 T
  let L := (left.left.app ⟨op T⟩).toFunctor
  let R := (right.left.app ⟨op T⟩).toFunctor
  let S := (sec.hom.left.app ⟨op T⟩).toFunctor
  let G := (toWide.left.app ⟨op T⟩).toFunctor
  let P := (wideLeft.left.app ⟨op T⟩).toFunctor
  let Q := (wideRight.left.app ⟨op T⟩).toFunctor
  obtain ⟨el⟩ := toWide_left
  obtain ⟨er⟩ := toWide_right
  let a : G ⋙ P ≅ L ⋙ S := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp el ⟨op T⟩)
  let b : G ⋙ Q ≅ R := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp er ⟨op T⟩)
  have al {x y} (f : x ⟶ y) :
      a.inv.app x ≫ P.map (G.map f) ≫ a.hom.app y = S.map (L.map f) := by
    change a.inv.app x ≫ (G ⋙ P).map f ≫ a.hom.app y = (L ⋙ S).map f
    rw [a.hom.naturality, Iso.inv_hom_id_app_assoc]
  have ar {x y} (f : x ⟶ y) :
      b.inv.app x ≫ Q.map (G.map f) ≫ b.hom.app y = R.map f := by
    change b.inv.app x ≫ (G ⋙ Q).map f ≫ b.hom.app y = R.map f
    rw [b.hom.naturality, Iso.inv_hom_id_app_assoc]
  change G.Full ∧ G.Faithful
  constructor
  · constructor
    intro x y f
    let l := a.inv.app x ≫ P.map f ≫ a.hom.app y
    let r := b.inv.app x ≫ Q.map f ≫ b.hom.app y
    obtain ⟨u, ⟨hu, hv⟩, _⟩ := qrrMatchingLift matched T x y (S.preimage l) r
    change L.map u = S.preimage l at hu
    change R.map u = r at hv
    refine ⟨u, (qrrMatchingLift wideMatched T (G.obj x) (G.obj y) (P.map f) (Q.map f)).unique
      ⟨?_, ?_⟩ ⟨rfl,rfl⟩⟩
    · apply (cancel_epi (a.inv.app x)).mp
      apply (cancel_mono (a.hom.app y)).mp
      rw [Category.assoc, Category.assoc, al, hu, S.map_preimage]
    · apply (cancel_epi (b.inv.app x)).mp
      apply (cancel_mono (b.hom.app y)).mp
      rw [Category.assoc, Category.assoc, ar, hv]
  · constructor
    intro x y f g e
    refine (qrrMatchingLift matched T x y (L.map g) (R.map g)).unique ⟨?_,?_⟩ ⟨rfl,rfl⟩
    · apply S.map_injective
      change S.map (L.map f) = S.map (L.map g)
      rw [← al, ← al, e]
    · change R.map f = R.map g
      rw [← ar, ← ar, e]

end HodgeAtoms
