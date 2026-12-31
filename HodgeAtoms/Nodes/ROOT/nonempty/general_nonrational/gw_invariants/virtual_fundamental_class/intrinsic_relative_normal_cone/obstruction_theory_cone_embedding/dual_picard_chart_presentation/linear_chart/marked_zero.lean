module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_section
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
local notation "Gen(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi V s).inv.app x, W) (moduleScalarGen d.hom V s x W p)

/-- The zero-labelled trivial torsor identifies with the Picard unit by
one map compatible with every marked scalar-zero comparison, independently
of the original torsor and the choice of its marking. -/
theorem quotientScalarMarked_zero (hl : QuotientScalarLaws O d.hom L l) (V : C) :
    let A := (Arr(O, d)).left
    let B := (Arr(O, d)).right
    let m := (Arr(O, d)).hom
    let y := trivialQuotientObject J A B m V 0
    let q := fun W : Over V =>
      abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd 0)
    ∃ z : y ≅ (L.monoidal V).tensorUnit,
      ∀ (x : sliceQuotientObjects J A B m V)
        (p : ∀ W : Over V, x.torsor.sheaf.obj.obj (op W))
        (e : (L.scalar V 0).obj x ⟶ y),
        (∀ W, Sec(e, W) (Gen(V, 0, x, W, p W)) = q W) →
        e ≫ z.hom = (L.scalarZero V).hom.app x := by
  intro A B m y q
  obtain ⟨i, hi⟩ := quotientScalar_markedIso O d L l V 0 0 0 (by rw [smul_zero])
  let z : y ≅ (L.monoidal V).tensorUnit := i.symm ≪≫ (L.scalarZero V).app y
  refine ⟨z, ?_⟩
  intro x p e he
  refine sliceQuotient_hom_ext_of_local J A B m V (fun _ => Unit)
    (fun X => ⟨⊤, (J.over V).top_mem X, fun _ _ _ => ⟨()⟩⟩)
    (fun W _ => Gen(V, 0, x, W, p W)) ?_
  intro W _
  let g := Gen(V, 0, y, W, q W)
  have h : Sec(i.inv, W) (q W) = g := by
    have h₀ : Sec(i.hom, W) g = q W := hi W
    exact (congrArg (Sec(i.inv, W)) h₀.symm).trans
      (show Sec(i.hom ≫ i.inv, W) g = g by rw [i.hom_inv_id]; rfl)
  have h₁ := scalarPushforwardInterchange_zero_section O d.hom L l hl V x W (p W)
  have h₂ := scalarPushforwardInterchange_zero_section O d.hom L l hl V y W (q W)
  exact (congrArg (Sec(z.hom, W)) (he W)).trans
    ((congrArg (Sec((L.scalarZero V).hom.app y, W)) h).trans (h₂.trans h₁.symm))

end HodgeAtoms.Stack
