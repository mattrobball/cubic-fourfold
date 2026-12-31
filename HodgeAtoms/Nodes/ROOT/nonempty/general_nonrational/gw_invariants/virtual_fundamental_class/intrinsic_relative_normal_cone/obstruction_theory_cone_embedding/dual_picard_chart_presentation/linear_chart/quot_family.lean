module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_mul
public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (l : QuotientScalarWitness O d.hom L)

local notation "Tr(" U ", " x ")" =>
  trivialQuotientObject J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom U x
local notation "Pt(" U ", " W ")" =>
  abelianSheafToGrpSheafObjEquiv ((Arr(O, d)).left.over U) (op W) (Multiplicative.ofAdd 0)

/-- Trivial objects of the quotient carry compatible scalar comparisons
on all sections, with their canonical restriction arrows. -/
theorem chartScalarFamily_of_quotient (hl : QuotientScalarLaws O d.hom L l) :
    Nonempty (ChartScalarFamily L d.right (fun U b => Tr(U, b))
      (fun {_ _} f b b' h => (trivialQuotientObjectPullbackIso J
        (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom f b b' h).hom)) := by
  obtain ⟨e, he, hr⟩ := chartMarkedScalarNaturality O d L l hl
  choose z hz using quotientScalarMarked_zero O d L l hl
  refine ⟨⟨e, z, ?_, ?_, @hr⟩⟩
  · intro U b h
    exact hz U Tr(U, b) (fun W => Pt(U, W)) (e U 0 b 0 h).hom (he U 0 b 0 h)
  · intro U s t b c a h k m
    exact quotientScalarMarked_mul O d L l hl U s t Tr(U, b) Tr(U, c) Tr(U, a)
      (fun W => Pt(U, W)) (fun W => Pt(U, W)) (fun W => Pt(U, W))
      (e U t b c h).hom (e U s c a k).hom (e U (s * t) b a m).hom
      (he U t b c h) (he U s c a k) (he U (s * t) b a m)

end HodgeAtoms.Stack
