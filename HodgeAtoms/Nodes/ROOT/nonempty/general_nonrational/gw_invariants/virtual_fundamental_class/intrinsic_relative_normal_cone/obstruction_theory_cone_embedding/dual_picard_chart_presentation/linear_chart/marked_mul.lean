module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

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

/-- On marked quotient objects, three scalar comparisons carrying
the transferred generators to the respective markings necessarily
satisfy the multiplication diagram. -/
theorem quotientScalarMarked_mul (hl : QuotientScalarLaws O d.hom L l)
    (V : C) (s t : O.obj.obj (op V))
    (x y z : sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom V)
    (p : ∀ W : Over V, x.torsor.sheaf.obj.obj (op W))
    (q : ∀ W : Over V, y.torsor.sheaf.obj.obj (op W))
    (r : ∀ W : Over V, z.torsor.sheaf.obj.obj (op W))
    (a : (L.scalar V t).obj x ⟶ y) (b : (L.scalar V s).obj y ⟶ z)
    (c : (L.scalar V (s * t)).obj x ⟶ z)
    (ha : ∀ W, Sec(a, W) (Gen(V, t, x, W, p W)) = q W)
    (hb : ∀ W, Sec(b, W) (Gen(V, s, y, W, q W)) = r W)
    (hc : ∀ W, Sec(c, W) (Gen(V, s * t, x, W, p W)) = r W) :
    c = (L.scalarMul V s t).hom.app x ≫ (L.scalar V s).map a ≫ b := by
  refine sliceQuotient_hom_ext_of_local J _ _ _ V (fun _ => Unit)
    (fun X => ⟨⊤, (J.over V).top_mem X, fun _ _ _ => ⟨()⟩⟩)
    (fun W _ => Gen(V, s * t, x, W, p W)) ?_
  intro W _
  have h := quotientScalarCompat_mul_gen O (ringCatSheaf O).property d.hom V
    (l.comm V) (L.scalar V) (l.chi V) (L.scalarMul V)
    (hl.operations V).2.2.1 s t x W (p W)
  have k := quotientScalar_map_gen O d L l V s a W (Gen(V, t, x, W, p W))
  have m := (congrArg (Sec((L.scalar V s).map a, W)) h).trans k
  have n := m.trans (congrArg (fun u => Gen(V, s, y, W, u)) (ha W))
  exact (hc W).trans ((congrArg (Sec(b, W)) n).trans (hb W)).symm

end HodgeAtoms.Stack
