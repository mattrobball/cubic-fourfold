module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.sections.api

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

local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

/-- Multiplying a trivial quotient object gives the trivial object at the
scaled section, with the transferred zero generator as its marking. -/
theorem quotientScalar_markedIso (V : C) (s : O.obj.obj (op V))
    (b c : d.right.val.obj (op V)) (hc : c = (show (ringCatSheaf O).obj.obj (op V) from s) • b) :
    let A := (Arr(O, d)).left
    let B := (Arr(O, d)).right
    let x := trivialQuotientObject J A B (Arr(O, d)).hom V b
    let y := trivialQuotientObject J A B (Arr(O, d)).hom V c
    ∃ e : (L.scalar V s).obj x ≅ y, ∀ W : Over V,
      let p := abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd 0)
      Sec(e.hom, W) (Sec((l.chi V s).inv.app x, W) (moduleScalarGen d.hom V s x W p)) = p := by
  have he : c = (_root_.SheafOfModules.sliceSMul d.right V s).hom.app (op (Over.mk (𝟙 V))) b := by
    change c = ((ringCatSheaf O).obj.map (𝟙 (op V)) s) • b
    rw [(ringCatSheaf O).obj.map_id]
    exact hc
  clear hc
  subst c
  intro A B x y
  obtain ⟨e, _, h⟩ := quotientPicardLinear_trivial_scalar_iso (O := O) d.hom V s b
  refine ⟨(l.chi V s).app x ≪≫ e, ?_⟩
  intro W p
  let g := moduleScalarGen d.hom V s x W p
  have cancel := congrArg (fun k => k.toIso.hom.hom.hom.app (op W) g)
    ((l.chi V s).app x).inv_hom_id
  have hz := h W 0
  have zero : (_root_.SheafOfModules.sliceSMul d.left V s).hom.app (op W) 0 = 0 :=
    map_zero ((_root_.SheafOfModules.sliceSMul d.left V s).hom.app (op W)).hom
  rw [zero] at hz
  exact (congrArg (Sec(e.hom, W)) cancel).trans hz

end HodgeAtoms.Stack
