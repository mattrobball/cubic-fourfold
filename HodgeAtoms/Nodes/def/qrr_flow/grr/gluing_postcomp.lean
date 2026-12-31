module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The isomorphism of source curves induced by an isomorphism of families of marked maps.
Transparent (`abbrev`) so that its forward and backward maps are definitionally the curve
maps of the corresponding arrows. -/
noncomputable abbrev markedMapCurveIsoOfIso {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    {a b : Fam(sY, n)} (θ : a ≅ b) :
    a.fiber.of.obj.curve.total ≅ b.fiber.of.obj.curve.total :=
  ⟨markedMapCurveMap θ.hom, markedMapCurveMap θ.inv,
    by rw [← markedMapCurveMap_comp, θ.hom_inv_id, markedMapCurveMap_id],
    by rw [← markedMapCurveMap_comp, θ.inv_hom_id, markedMapCurveMap_id]⟩

/-- The forward map of `markedMapCurveIsoOfIso` is the curve map of the forward arrow. -/
theorem markedMapCurveIsoOfIso_hom {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ} {a b : Fam(sY, n)}
    (θ : a ≅ b) : (markedMapCurveIsoOfIso θ).hom = markedMapCurveMap θ.hom := rfl

/-- The backward map of `markedMapCurveIsoOfIso` is the curve map of the backward arrow. -/
theorem markedMapCurveIsoOfIso_inv {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ} {a b : Fam(sY, n)}
    (θ : a ≅ b) : (markedMapCurveIsoOfIso θ).inv = markedMapCurveMap θ.inv := rfl

/-- Gluing data can be carried along curve and base isomorphisms to families over another
target, when the isomorphisms preserve markings, projections and maps to the target. -/
theorem OneNodeGlued.transportPostcomp {S Y A : Scheme.{u}} {sY : Y ⟶ S} {sA : A ⟶ S}
    {j : Y ⟶ A} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ : Fam(sY,n₁)} {a₂ : Fam(sY,n₂)} {a : Fam(sY,k)}
    {a₁' : Fam(sA,n₁)} {a₂' : Fam(sA,n₂)} {a' : Fam(sA,k)}
    (g : OneNodeGlued i₁ i₂ e a₁ a₂ a)
    (ca : a₁.fiber.of.obj.curve.total ≅ a₁'.fiber.of.obj.curve.total)
    (cb : a₂.fiber.of.obj.curve.total ≅ a₂'.fiber.of.obj.curve.total)
    (cc : a.fiber.of.obj.curve.total ≅ a'.fiber.of.obj.curve.total)
    (ba : a₁.base ≅ a₁'.base) (bb : a₂.base ≅ a₂'.base) (bc : a.base ≅ a'.base)
    (hpa : ca.hom ≫ a₁'.fiber.of.obj.curve.toBase =
      a₁.fiber.of.obj.curve.toBase ≫ ba.hom.left)
    (hpb : cb.hom ≫ a₂'.fiber.of.obj.curve.toBase =
      a₂.fiber.of.obj.curve.toBase ≫ bb.hom.left)
    (hpc : cc.hom ≫ a'.fiber.of.obj.curve.toBase =
      a.fiber.of.obj.curve.toBase ≫ bc.hom.left)
    (hma : ∀ i, a₁.fiber.of.obj.curve.marking i ≫ ca.hom =
      ba.hom.left ≫ a₁'.fiber.of.obj.curve.marking i)
    (hmb : ∀ i, a₂.fiber.of.obj.curve.marking i ≫ cb.hom =
      bb.hom.left ≫ a₂'.fiber.of.obj.curve.marking i)
    (hmc : ∀ i, a.fiber.of.obj.curve.marking i ≫ cc.hom =
      bc.hom.left ≫ a'.fiber.of.obj.curve.marking i)
    (hva : ca.hom ≫ a₁'.fiber.of.obj.map ≫ pullback.fst sA a₁'.base.hom =
      a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom ≫ j)
    (hvb : cb.hom ≫ a₂'.fiber.of.obj.map ≫ pullback.fst sA a₂'.base.hom =
      a₂.fiber.of.obj.map ≫ pullback.fst sY a₂.base.hom ≫ j)
    (hvc : cc.hom ≫ a'.fiber.of.obj.map ≫ pullback.fst sA a'.base.hom =
      a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom ≫ j) :
    ∃ g' : OneNodeGlued i₁ i₂ e a₁' a₂' a',
      g'.left = ca.inv ≫ g.left ≫ cc.hom ∧ g'.right = cb.inv ≫ g.right ≫ cc.hom ∧
      g'.baseLeft.hom = ba.inv ≫ g.baseLeft.hom ≫ bc.hom ∧
      g'.baseRight.hom = bb.inv ≫ g.baseRight.hom ≫ bc.hom := by
  have LI {X Y' : Over S} (e : X ≅ Y') : e.hom.left ≫ e.inv.left = 𝟙 _ := by
    have h := congrArg (fun f : Over.Hom X X => f.left) e.hom_inv_id
    simpa using h
  have IL {X Y' : Over S} (e : X ≅ Y') : e.inv.left ≫ e.hom.left = 𝟙 _ := by
    have h := congrArg (fun f : Over.Hom Y' Y' => f.left) e.inv_hom_id
    simpa using h
  have keyA : ca.inv ≫ a₁.fiber.of.obj.curve.toBase =
      a₁'.fiber.of.obj.curve.toBase ≫ ba.inv.left := by
    rw [Iso.inv_comp_eq, ← Category.assoc ca.hom a₁'.fiber.of.obj.curve.toBase ba.inv.left,
      hpa, Category.assoc, LI ba, Category.comp_id]
  have keyB : cb.inv ≫ a₂.fiber.of.obj.curve.toBase =
      a₂'.fiber.of.obj.curve.toBase ≫ bb.inv.left := by
    rw [Iso.inv_comp_eq, ← Category.assoc cb.hom a₂'.fiber.of.obj.curve.toBase bb.inv.left,
      hpb, Category.assoc, LI bb, Category.comp_id]
  have hma' : ∀ i, a₁'.fiber.of.obj.curve.marking i ≫ ca.inv =
      ba.inv.left ≫ a₁.fiber.of.obj.curve.marking i := by
    intro i
    rw [← cancel_mono ca.hom, Category.assoc, Category.assoc, ca.inv_hom_id, Category.comp_id,
      hma i, ← Category.assoc ba.inv.left ba.hom.left, IL ba, Category.id_comp]
  have hmb' : ∀ i, a₂'.fiber.of.obj.curve.marking i ≫ cb.inv =
      bb.inv.left ≫ a₂.fiber.of.obj.curve.marking i := by
    intro i
    rw [← cancel_mono cb.hom, Category.assoc, Category.assoc, cb.inv_hom_id, Category.comp_id,
      hmb i, ← Category.assoc bb.inv.left bb.hom.left, IL bb, Category.id_comp]
  have hexpL : (ba.symm ≪≫ g.baseLeft ≪≫ bc).inv.left =
      bc.inv.left ≫ g.baseLeft.inv.left ≫ ba.hom.left := by
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
      Category.assoc]
  have hexpR : (bb.symm ≪≫ g.baseRight ≪≫ bc).inv.left =
      bc.inv.left ≫ g.baseRight.inv.left ≫ bb.hom.left := by
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
      Category.assoc]
  have hexpLh : (ba.symm ≪≫ g.baseLeft ≪≫ bc).hom.left =
      ba.inv.left ≫ g.baseLeft.hom.left ≫ bc.hom.left := by
    simp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc]
  have hexpRh : (bb.symm ≪≫ g.baseRight ≪≫ bc).hom.left =
      bb.inv.left ≫ g.baseRight.hom.left ≫ bc.hom.left := by
    simp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc]
  have hexpL' : (ba.symm ≪≫ g.baseLeft ≪≫ bc).hom =
      ba.inv ≫ g.baseLeft.hom ≫ bc.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hexpR' : (bb.symm ≪≫ g.baseRight ≪≫ bc).hom =
      bb.inv ≫ g.baseRight.hom ≫ bc.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have commf : (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ≫ ca.hom =
      bc.hom.left ≫ ((ba.symm ≪≫ g.baseLeft ≪≫ bc).inv.left ≫
        a₁'.fiber.of.obj.curve.marking i₁) := by
    rw [hexpL, Category.assoc, Category.assoc, hma i₁,
      ← Category.assoc bc.hom.left bc.inv.left, LI bc, Category.id_comp, Category.assoc]
  have commg : (g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂) ≫ cb.hom =
      bc.hom.left ≫ ((bb.symm ≪≫ g.baseRight ≪≫ bc).inv.left ≫
        a₂'.fiber.of.obj.curve.marking i₂) := by
    rw [hexpR, Category.assoc, Category.assoc, hmb i₂,
      ← Category.assoc bc.hom.left bc.inv.left, LI bc, Category.id_comp, Category.assoc]
  have comminl : g.left ≫ cc.hom = ca.hom ≫ (ca.inv ≫ g.left ≫ cc.hom) := by
    rw [← Category.assoc ca.hom ca.inv (g.left ≫ cc.hom), ca.hom_inv_id, Category.id_comp]
  have comminr : g.right ≫ cc.hom = cb.hom ≫ (cb.inv ≫ g.right ≫ cc.hom) := by
    rw [← Category.assoc cb.hom cb.inv (g.right ≫ cc.hom), cb.hom_inv_id, Category.id_comp]
  have hpush : IsPushout ((ba.symm ≪≫ g.baseLeft ≪≫ bc).inv.left ≫
        a₁'.fiber.of.obj.curve.marking i₁)
      ((bb.symm ≪≫ g.baseRight ≪≫ bc).inv.left ≫ a₂'.fiber.of.obj.curve.marking i₂)
      (ca.inv ≫ g.left ≫ cc.hom) (cb.inv ≫ g.right ≫ cc.hom) :=
    IsPushout.of_iso g.isPushout ((Over.forget S).mapIso bc) ca cb cc commf commg comminl comminr
  refine ⟨{
    baseLeft := ba.symm ≪≫ g.baseLeft ≪≫ bc
    baseRight := bb.symm ≪≫ g.baseRight ≪≫ bc
    left := ca.inv ≫ g.left ≫ cc.hom
    right := cb.inv ≫ g.right ≫ cc.hom
    isPushout := hpush
    left_base := by
      calc (ca.inv ≫ g.left ≫ cc.hom) ≫ a'.fiber.of.obj.curve.toBase
          = ca.inv ≫ g.left ≫ cc.hom ≫ a'.fiber.of.obj.curve.toBase := by
            simp only [Category.assoc]
        _ = ca.inv ≫ g.left ≫ a.fiber.of.obj.curve.toBase ≫ bc.hom.left := by rw [hpc]
        _ = ca.inv ≫ a₁.fiber.of.obj.curve.toBase ≫ g.baseLeft.hom.left ≫ bc.hom.left := by
            rw [← Category.assoc g.left a.fiber.of.obj.curve.toBase bc.hom.left, g.left_base,
              Category.assoc]
        _ = a₁'.fiber.of.obj.curve.toBase ≫ (ba.symm ≪≫ g.baseLeft ≪≫ bc).hom.left := by
            rw [hexpLh, ← Category.assoc ca.inv a₁.fiber.of.obj.curve.toBase, keyA,
              Category.assoc]
    right_base := by
      calc (cb.inv ≫ g.right ≫ cc.hom) ≫ a'.fiber.of.obj.curve.toBase
          = cb.inv ≫ g.right ≫ cc.hom ≫ a'.fiber.of.obj.curve.toBase := by
            simp only [Category.assoc]
        _ = cb.inv ≫ g.right ≫ a.fiber.of.obj.curve.toBase ≫ bc.hom.left := by rw [hpc]
        _ = cb.inv ≫ a₂.fiber.of.obj.curve.toBase ≫ g.baseRight.hom.left ≫ bc.hom.left := by
            rw [← Category.assoc g.right a.fiber.of.obj.curve.toBase bc.hom.left, g.right_base,
              Category.assoc]
        _ = a₂'.fiber.of.obj.curve.toBase ≫ (bb.symm ≪≫ g.baseRight ≪≫ bc).hom.left := by
            rw [hexpRh, ← Category.assoc cb.inv a₂.fiber.of.obj.curve.toBase, keyB,
              Category.assoc]
    left_map := by
      calc (ca.inv ≫ g.left ≫ cc.hom) ≫ a'.fiber.of.obj.map ≫ pullback.fst sA a'.base.hom
          = ca.inv ≫ g.left ≫ cc.hom ≫ a'.fiber.of.obj.map ≫
              pullback.fst sA a'.base.hom := by simp only [Category.assoc]
        _ = ca.inv ≫ g.left ≫ a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom ≫ j := by
            rw [hvc]
        _ = ca.inv ≫ a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom ≫ j := by
            rw [← Category.assoc a.fiber.of.obj.map (pullback.fst sY a.base.hom) j,
              ← Category.assoc g.left (a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom) j,
              g.left_map, Category.assoc]
        _ = a₁'.fiber.of.obj.map ≫ pullback.fst sA a₁'.base.hom := by
            rw [← hva, ← Category.assoc ca.inv ca.hom, ca.inv_hom_id, Category.id_comp]
    right_map := by
      calc (cb.inv ≫ g.right ≫ cc.hom) ≫ a'.fiber.of.obj.map ≫ pullback.fst sA a'.base.hom
          = cb.inv ≫ g.right ≫ cc.hom ≫ a'.fiber.of.obj.map ≫
              pullback.fst sA a'.base.hom := by simp only [Category.assoc]
        _ = cb.inv ≫ g.right ≫ a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom ≫ j := by
            rw [hvc]
        _ = cb.inv ≫ a₂.fiber.of.obj.map ≫ pullback.fst sY a₂.base.hom ≫ j := by
            rw [← Category.assoc a.fiber.of.obj.map (pullback.fst sY a.base.hom) j,
              ← Category.assoc g.right (a.fiber.of.obj.map ≫ pullback.fst sY a.base.hom) j,
              g.right_map, Category.assoc]
        _ = a₂'.fiber.of.obj.map ≫ pullback.fst sA a₂'.base.hom := by
            rw [← hvb, ← Category.assoc cb.inv cb.hom, cb.inv_hom_id, Category.id_comp]
    left_mark := fun t => by
      calc a₁'.fiber.of.obj.curve.marking t.1 ≫ (ca.inv ≫ g.left ≫ cc.hom)
          = ba.inv.left ≫ a₁.fiber.of.obj.curve.marking t.1 ≫ g.left ≫ cc.hom := by
            rw [← Category.assoc (a₁'.fiber.of.obj.curve.marking t.1) ca.inv (g.left ≫ cc.hom),
              hma' t.1, Category.assoc]
        _ = ba.inv.left ≫ g.baseLeft.hom.left ≫
              a.fiber.of.obj.curve.marking (e (.inl t)) ≫ cc.hom := by
            rw [← Category.assoc (a₁.fiber.of.obj.curve.marking t.1) g.left cc.hom, g.left_mark t,
              Category.assoc]
        _ = ba.inv.left ≫ g.baseLeft.hom.left ≫ bc.hom.left ≫
              a'.fiber.of.obj.curve.marking (e (.inl t)) := by rw [hmc (e (.inl t))]
        _ = (ba.symm ≪≫ g.baseLeft ≪≫ bc).hom.left ≫
              a'.fiber.of.obj.curve.marking (e (.inl t)) := by
            simp only [hexpLh, Category.assoc]
    right_mark := fun t => by
      calc a₂'.fiber.of.obj.curve.marking t.1 ≫ (cb.inv ≫ g.right ≫ cc.hom)
          = bb.inv.left ≫ a₂.fiber.of.obj.curve.marking t.1 ≫ g.right ≫ cc.hom := by
            rw [← Category.assoc (a₂'.fiber.of.obj.curve.marking t.1) cb.inv (g.right ≫ cc.hom),
              hmb' t.1, Category.assoc]
        _ = bb.inv.left ≫ g.baseRight.hom.left ≫
              a.fiber.of.obj.curve.marking (e (.inr t)) ≫ cc.hom := by
            rw [← Category.assoc (a₂.fiber.of.obj.curve.marking t.1) g.right cc.hom, g.right_mark t,
              Category.assoc]
        _ = bb.inv.left ≫ g.baseRight.hom.left ≫ bc.hom.left ≫
              a'.fiber.of.obj.curve.marking (e (.inr t)) := by rw [hmc (e (.inr t))]
        _ = (bb.symm ≪≫ g.baseRight ≪≫ bc).hom.left ≫
              a'.fiber.of.obj.curve.marking (e (.inr t)) := by
            simp only [hexpRh, Category.assoc] },
    rfl, rfl, hexpL', hexpR'⟩

/-- Composing a postcomposition curve isomorphism with a family isomorphism preserves the
projection, marking and value laws. -/
theorem postcompCurveIso_laws {S Y A : Scheme.{u}} {sY : Y ⟶ S} {sA : A ⟶ S} {j : Y ⟶ A}
    {n : ℕ} {a₁ : Fam(sY,n)} {R a₁' : Fam(sA,n)} {θ : R ≅ a₁'}
    {ca : a₁.fiber.of.obj.curve.total ≅ R.fiber.of.obj.curve.total} {ba : a₁.base ≅ R.base}
    (hpa : ca.hom ≫ R.fiber.of.obj.curve.toBase =
      a₁.fiber.of.obj.curve.toBase ≫ ba.hom.left)
    (hma : ∀ i, a₁.fiber.of.obj.curve.marking i ≫ ca.hom =
      ba.hom.left ≫ R.fiber.of.obj.curve.marking i)
    (hva : ca.hom ≫ R.fiber.of.obj.map ≫ pullback.fst sA R.base.hom =
      a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom ≫ j) :
    ((ca ≪≫ markedMapCurveIsoOfIso θ).hom ≫ a₁'.fiber.of.obj.curve.toBase =
      a₁.fiber.of.obj.curve.toBase ≫
        (ba ≪≫ (Pseudofunctor.CoGrothendieck.forget
          (markedMapSlicePseudofunctor sA n)).mapIso θ).hom.left) ∧
    (∀ i, a₁.fiber.of.obj.curve.marking i ≫ (ca ≪≫ markedMapCurveIsoOfIso θ).hom =
      (ba ≪≫ (Pseudofunctor.CoGrothendieck.forget
        (markedMapSlicePseudofunctor sA n)).mapIso θ).hom.left ≫
        a₁'.fiber.of.obj.curve.marking i) ∧
    ((ca ≪≫ markedMapCurveIsoOfIso θ).hom ≫ a₁'.fiber.of.obj.map ≫
        pullback.fst sA a₁'.base.hom =
      a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom ≫ j) := by
  have hcart := markedMapCurveMap_cartesian θ.hom
  refine ⟨?_, ?_, ?_⟩
  · calc (ca ≪≫ markedMapCurveIsoOfIso θ).hom ≫ a₁'.fiber.of.obj.curve.toBase
        = ca.hom ≫ (markedMapCurveMap θ.hom ≫ a₁'.fiber.of.obj.curve.toBase) := by
          simp only [Iso.trans_hom, markedMapCurveIsoOfIso_hom, Category.assoc]
      _ = ca.hom ≫ (R.fiber.of.obj.curve.toBase ≫ θ.hom.base.left) := by rw [hcart.1.w]
      _ = a₁.fiber.of.obj.curve.toBase ≫ ba.hom.left ≫ θ.hom.base.left := by
          rw [← Category.assoc ca.hom R.fiber.of.obj.curve.toBase θ.hom.base.left, hpa,
            Category.assoc]
      _ = a₁.fiber.of.obj.curve.toBase ≫
          (ba ≪≫ (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor sA n)).mapIso θ).hom.left := by
          simp only [Iso.trans_hom, Over.comp_left, Functor.mapIso_hom,
            Pseudofunctor.CoGrothendieck.forget_map, Category.assoc]
  · intro i
    calc a₁.fiber.of.obj.curve.marking i ≫ (ca ≪≫ markedMapCurveIsoOfIso θ).hom
        = a₁.fiber.of.obj.curve.marking i ≫ (ca.hom ≫ markedMapCurveMap θ.hom) := by
          simp only [Iso.trans_hom, markedMapCurveIsoOfIso_hom]
      _ = ba.hom.left ≫ R.fiber.of.obj.curve.marking i ≫ markedMapCurveMap θ.hom := by
          rw [← Category.assoc (a₁.fiber.of.obj.curve.marking i) ca.hom, hma i, Category.assoc]
      _ = ba.hom.left ≫ θ.hom.base.left ≫ a₁'.fiber.of.obj.curve.marking i := by
          rw [hcart.2.1 i]
      _ = (ba ≪≫ (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor sA n)).mapIso θ).hom.left ≫
            a₁'.fiber.of.obj.curve.marking i := by
          simp only [Iso.trans_hom, Over.comp_left, Functor.mapIso_hom,
            Pseudofunctor.CoGrothendieck.forget_map, Category.assoc]
  · calc (ca ≪≫ markedMapCurveIsoOfIso θ).hom ≫ a₁'.fiber.of.obj.map ≫
          pullback.fst sA a₁'.base.hom
        = ca.hom ≫ (markedMapCurveMap θ.hom ≫ a₁'.fiber.of.obj.map ≫
            pullback.fst sA a₁'.base.hom) := by
          simp only [Iso.trans_hom, markedMapCurveIsoOfIso_hom, Category.assoc]
      _ = ca.hom ≫ (R.fiber.of.obj.map ≫ pullback.fst sA R.base.hom) := by rw [hcart.2.2]
      _ = a₁.fiber.of.obj.map ≫ pullback.fst sY a₁.base.hom ≫ j := by rw [hva]

/-- Gluing commutes with a change of target that preserves the marked curves. -/
theorem qrrGluingPostcomp {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
  {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q : StackOver (Spec (.of ℂ))}
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
    {g : StackOver.Hom Q M(Y,k,β)}
    {A : SmoothProjectiveComplexVariety} {j : Y.over ⟶ A.over} {d₁ d₂ d : H₂(A)}
    {a : StackOver.Hom M(Y,n₁,β₁) M(A,n₁,d₁)}
    {b : StackOver.Hom M(Y,n₂,β₂) M(A,n₂,d₂)}
    {c : StackOver.Hom M(Y,k,β) M(A,k,d)}
    (ha : QrrFlowGRRPostcomp j a) (hb : QrrFlowGRRPostcomp j b) (hc : QrrFlowGRRPostcomp j c)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    Nonempty (OneNodeCutGluing A i₁ i₂ e
      (show Q.toOver ⟶ M(A,n₁,d₁).toOver from x ≫ a)
      (show Q.toOver ⟶ M(A,n₂,d₂).toOver from y ≫ b)
      (show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c)) := by
  obtain ⟨ca, ba, hba, hpa, hma, hva, hna⟩ := (qrrFlowGRRPostcomp_iff j a).mp ha
  obtain ⟨cb, bb, hbb, hpb, hmb, hvb, hnb⟩ := (qrrFlowGRRPostcomp_iff j b).mp hb
  obtain ⟨cc, bc, hbc, hpc, hmc, hvc, hnc⟩ := (qrrFlowGRRPostcomp_iff j c).mp hc
  obtain ⟨ηx, hx⟩ := cutGluingFamilyIso x a
    (show Q.toOver ⟶ M(A,n₁,d₁).toOver from x ≫ a) (Iso.refl _)
  obtain ⟨ηy, hy⟩ := cutGluingFamilyIso y b
    (show Q.toOver ⟶ M(A,n₂,d₂).toOver from y ≫ b) (Iso.refl _)
  obtain ⟨ηg, hg⟩ := cutGluingFamilyIso g c
    (show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c) (Iso.refl _)
  have hθxinv : ∀ z, (ηx.symm.app z).inv = ηx.hom.app z := fun z => rfl
  have hθyinv : ∀ z, (ηy.symm.app z).inv = ηy.hom.app z := fun z => rfl
  have hθghom : ∀ z, (ηg.symm.app z).hom = ηg.inv.app z := fun z => rfl
  have invEq : ∀ {T : Scheme.{0}} {U V : Over T} (e : U ≅ V) {h : U.left = V.left},
      e.hom.left = eqToHom h → e.inv.left = eqToHom h.symm := by
    intro T U V e h he
    have hh : e.inv.left ≫ e.hom.left = 𝟙 _ := by
      have hh := congrArg (fun f : Over.Hom V V => f.left) e.inv_hom_id
      simpa using hh
    rw [he] at hh
    calc e.inv.left = e.inv.left ≫ eqToHom h ≫ eqToHom h.symm := by simp [eqToHom_trans]
      _ = eqToHom h.symm := by rw [← Category.assoc, hh, Category.id_comp]
  have hex : ∀ z, ∃ g' : OneNodeGlued i₁ i₂ e
      (fam(show Q.toOver ⟶ M(A,n₁,d₁).toOver from x ≫ a, A, n₁, d₁).obj z)
      (fam(show Q.toOver ⟶ M(A,n₂,d₂).toOver from y ≫ b, A, n₂, d₂).obj z)
      (fam(show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c, A, k, d).obj z),
      g'.left = (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
          markedMapCurveIsoOfIso (ηx.symm.app z)).inv ≫ (G.glue z).left ≫
        (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          markedMapCurveIsoOfIso (ηg.symm.app z)).hom ∧
      g'.right = (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
          markedMapCurveIsoOfIso (ηy.symm.app z)).inv ≫ (G.glue z).right ≫
        (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          markedMapCurveIsoOfIso (ηg.symm.app z)).hom ∧
      g'.baseLeft.hom =
        (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso
            (ηx.symm.app z)).inv ≫
        (G.glue z).baseLeft.hom ≫
        (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap k)).mapIso
            (ηg.symm.app z)).hom ∧
      g'.baseRight.hom =
        (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso
            (ηy.symm.app z)).inv ≫
        (G.glue z).baseRight.hom ≫
        (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap k)).mapIso
            (ηg.symm.app z)).hom := by
    intro z
    have hxlaw := postcompCurveIso_laws (θ := ηx.symm.app z)
      (hpa ((Pseudofunctor.CoGrothendieck.map x.left).obj z))
      (hma ((Pseudofunctor.CoGrothendieck.map x.left).obj z))
      (hva ((Pseudofunctor.CoGrothendieck.map x.left).obj z))
    have hylaw := postcompCurveIso_laws (θ := ηy.symm.app z)
      (hpb ((Pseudofunctor.CoGrothendieck.map y.left).obj z))
      (hmb ((Pseudofunctor.CoGrothendieck.map y.left).obj z))
      (hvb ((Pseudofunctor.CoGrothendieck.map y.left).obj z))
    have hglaw := postcompCurveIso_laws (θ := ηg.symm.app z)
      (hpc ((Pseudofunctor.CoGrothendieck.map g.left).obj z))
      (hmc ((Pseudofunctor.CoGrothendieck.map g.left).obj z))
      (hvc ((Pseudofunctor.CoGrothendieck.map g.left).obj z))
    exact (G.glue z).transportPostcomp
      (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
        markedMapCurveIsoOfIso (ηx.symm.app z))
      (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
        markedMapCurveIsoOfIso (ηy.symm.app z))
      (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
        markedMapCurveIsoOfIso (ηg.symm.app z))
      (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
        (Pseudofunctor.CoGrothendieck.forget
          (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso (ηx.symm.app z))
      (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
        (Pseudofunctor.CoGrothendieck.forget
          (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso (ηy.symm.app z))
      (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
        (Pseudofunctor.CoGrothendieck.forget
          (markedMapSlicePseudofunctor A.structureMap k)).mapIso (ηg.symm.app z))
      hxlaw.1 hylaw.1 hglaw.1 hxlaw.2.1 hylaw.2.1 hglaw.2.1 hxlaw.2.2 hylaw.2.2 hglaw.2.2
  choose glue' hglue' using hex
  refine ⟨⟨glue', ?_, ?_, ?_, ?_⟩⟩
  · intro z
    obtain ⟨e₁, h₁⟩ := (hx z).1
    obtain ⟨e₂, h₂⟩ := G.baseLeft z
    obtain ⟨e₅, h₅⟩ := hba ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
    obtain ⟨e₃, h₃⟩ := hbc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)
    obtain ⟨e₄, h₄⟩ := (hg z).2
    refine ⟨e₁.trans (e₅.symm.trans (e₂.trans (e₃.trans e₄))), ?_⟩
    have h₁' : (ηx.symm.app z).inv.base.left = eqToHom e₁ := h₁
    have h₄' : (ηg.symm.app z).hom.base.left = eqToHom e₄ := h₄
    have hexpX : (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso
            (ηx.symm.app z)).inv.left =
        (ηx.symm.app z).inv.base.left ≫
          (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).inv.left := by
      simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
        Pseudofunctor.CoGrothendieck.forget_map, Over.comp_left]
    have hexpG : (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap k)).mapIso
            (ηg.symm.app z)).hom.left =
        (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom.left ≫
          (ηg.symm.app z).hom.base.left := by
      simp only [Iso.trans_hom, Functor.mapIso_hom,
        Pseudofunctor.CoGrothendieck.forget_map, Over.comp_left]
    have hexpAll : ((ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
            (Pseudofunctor.CoGrothendieck.forget
              (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso
              (ηx.symm.app z)).inv ≫ (G.glue z).baseLeft.hom ≫
          (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
            (Pseudofunctor.CoGrothendieck.forget
              (markedMapSlicePseudofunctor A.structureMap k)).mapIso
              (ηg.symm.app z)).hom).left =
        (ηx.symm.app z).inv.base.left ≫
          (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).inv.left ≫
          (G.glue z).baseLeft.hom.left ≫
          (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom.left ≫
          (ηg.symm.app z).hom.base.left := by
      have e1 : ((ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso
                (ηx.symm.app z)).inv ≫ (G.glue z).baseLeft.hom ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom).left =
          (ba ((Pseudofunctor.CoGrothendieck.map x.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap n₁)).mapIso
                (ηx.symm.app z)).inv.left ≫
            ((G.glue z).baseLeft.hom ≫
              (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
                (Pseudofunctor.CoGrothendieck.forget
                  (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                  (ηg.symm.app z)).hom).left := Over.comp_left _ _
      have e2 : ((G.glue z).baseLeft.hom ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom).left =
          (G.glue z).baseLeft.hom.left ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom.left := Over.comp_left _ _
      rw [e1, e2, hexpX, hexpG, Category.assoc]
    rw [(hglue' z).2.2.1, hexpAll]
    simp only [Category.assoc]
    rw [h₁', invEq _ h₅, h₂, h₃, h₄', eqToHom_trans, eqToHom_trans, eqToHom_trans,
      eqToHom_trans]
  · intro z
    obtain ⟨e₁, h₁⟩ := (hy z).1
    obtain ⟨e₂, h₂⟩ := G.baseRight z
    obtain ⟨e₅, h₅⟩ := hbb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
    obtain ⟨e₃, h₃⟩ := hbc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)
    obtain ⟨e₄, h₄⟩ := (hg z).2
    refine ⟨e₁.trans (e₅.symm.trans (e₂.trans (e₃.trans e₄))), ?_⟩
    have h₁' : (ηy.symm.app z).inv.base.left = eqToHom e₁ := h₁
    have h₄' : (ηg.symm.app z).hom.base.left = eqToHom e₄ := h₄
    have hexpY : (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso
            (ηy.symm.app z)).inv.left =
        (ηy.symm.app z).inv.base.left ≫
          (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).inv.left := by
      simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
        Pseudofunctor.CoGrothendieck.forget_map, Over.comp_left]
    have hexpG : (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
          (Pseudofunctor.CoGrothendieck.forget
            (markedMapSlicePseudofunctor A.structureMap k)).mapIso
            (ηg.symm.app z)).hom.left =
        (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom.left ≫
          (ηg.symm.app z).hom.base.left := by
      simp only [Iso.trans_hom, Functor.mapIso_hom,
        Pseudofunctor.CoGrothendieck.forget_map, Over.comp_left]
    have hexpAll : ((bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
            (Pseudofunctor.CoGrothendieck.forget
              (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso
              (ηy.symm.app z)).inv ≫ (G.glue z).baseRight.hom ≫
          (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
            (Pseudofunctor.CoGrothendieck.forget
              (markedMapSlicePseudofunctor A.structureMap k)).mapIso
              (ηg.symm.app z)).hom).left =
        (ηy.symm.app z).inv.base.left ≫
          (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).inv.left ≫
          (G.glue z).baseRight.hom.left ≫
          (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom.left ≫
          (ηg.symm.app z).hom.base.left := by
      have e1 : ((bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso
                (ηy.symm.app z)).inv ≫ (G.glue z).baseRight.hom ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom).left =
          (bb ((Pseudofunctor.CoGrothendieck.map y.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap n₂)).mapIso
                (ηy.symm.app z)).inv.left ≫
            ((G.glue z).baseRight.hom ≫
              (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
                (Pseudofunctor.CoGrothendieck.forget
                  (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                  (ηg.symm.app z)).hom).left := Over.comp_left _ _
      have e2 : ((G.glue z).baseRight.hom ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom).left =
          (G.glue z).baseRight.hom.left ≫
            (bc ((Pseudofunctor.CoGrothendieck.map g.left).obj z) ≪≫
              (Pseudofunctor.CoGrothendieck.forget
                (markedMapSlicePseudofunctor A.structureMap k)).mapIso
                (ηg.symm.app z)).hom.left := Over.comp_left _ _
      rw [e1, e2, hexpY, hexpG, Category.assoc]
    rw [(hglue' z).2.2.2, hexpAll]
    simp only [Category.assoc]
    rw [h₁', invEq _ h₅, h₂, h₃, h₄', eqToHom_trans, eqToHom_trans, eqToHom_trans,
      eqToHom_trans]
  · intro z w f
    have ha := congrArg markedMapCurveMap (ηx.hom.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at ha
    have hηg := congrArg markedMapCurveMap (ηg.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at hηg
    have hb : (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).inv ≫
          markedMapCurveMap (fam(x,Y,n₁,β₁).map f) =
        markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map x.left ⋙
          fam(a,A,n₁,d₁)).map f) ≫
          (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj w)).inv := by
      have hnat := hna ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
        ((Pseudofunctor.CoGrothendieck.map x.left).obj w)
        ((Pseudofunctor.CoGrothendieck.map x.left).map f)
      rw [← cancel_mono (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj w)).hom,
        Category.assoc, Category.assoc,
        (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj w)).inv_hom_id,
        Functor.comp_map, ← hnat,
        ← Category.assoc (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).inv
          (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).hom,
        (ca ((Pseudofunctor.CoGrothendieck.map x.left).obj z)).inv_hom_id, Category.id_comp,
        Functor.comp_map (F := Pseudofunctor.CoGrothendieck.map x.left)
          (G := fam(a,A,n₁,d₁)) f]
      exact (Category.comp_id _).symm
    have hc : markedMapCurveMap (fam(x,Y,n₁,β₁).map f) ≫ ((G.glue w).left ≫
          (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
          markedMapCurveMap (ηg.inv.app w)) =
        ((G.glue z).left ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
          markedMapCurveMap (ηg.inv.app z)) ≫
          markedMapCurveMap (fam(show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c, A, k, d).map f) := by
      have hccnat := hnc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)
        ((Pseudofunctor.CoGrothendieck.map g.left).obj w)
        ((Pseudofunctor.CoGrothendieck.map g.left).map f)
      have hlc := G.left_comm f
      calc markedMapCurveMap (fam(x,Y,n₁,β₁).map f) ≫ ((G.glue w).left ≫
            (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
            markedMapCurveMap (ηg.inv.app w))
          = (G.glue z).left ≫ markedMapCurveMap (fam(g,Y,k,β).map f) ≫
            (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
            markedMapCurveMap (ηg.inv.app w) := by
            rw [← Category.assoc _ (G.glue w).left, ← hlc]; simp only [Category.assoc]
        _ = (G.glue z).left ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
            markedMapCurveMap (fam(c,A,k,d).map
              ((Pseudofunctor.CoGrothendieck.map g.left).map f)) ≫
            markedMapCurveMap (ηg.inv.app w) := by
            rw [Functor.comp_map,
              ← Category.assoc (markedMapCurveMap (stableMapFamily Y k β |>.map
                ((Pseudofunctor.CoGrothendieck.map g.left).map f)))
              (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom, ← hccnat]
            simp only [Category.assoc]
        _ = ((G.glue z).left ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
              markedMapCurveMap (ηg.inv.app z)) ≫
            markedMapCurveMap (fam(show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c, A, k, d).map f) := by
            rw [← Functor.comp_map, hηg]; simp only [Category.assoc]
    rw [(hglue' z).1, (hglue' w).1, Iso.trans_inv, Iso.trans_inv, Iso.trans_hom,
      Iso.trans_hom, markedMapCurveIsoOfIso_inv, markedMapCurveIsoOfIso_inv,
      markedMapCurveIsoOfIso_hom, markedMapCurveIsoOfIso_hom, hθxinv z, hθxinv w,
      hθghom z, hθghom w]
    simpa only [Category.assoc] using cutGluingNaturality ha hb hc
  · intro z w f
    have ha := congrArg markedMapCurveMap (ηy.hom.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at ha
    have hηg := congrArg markedMapCurveMap (ηg.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at hηg
    have hb : (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).inv ≫
          markedMapCurveMap (fam(y,Y,n₂,β₂).map f) =
        markedMapCurveMap ((Pseudofunctor.CoGrothendieck.map y.left ⋙
          fam(b,A,n₂,d₂)).map f) ≫
          (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj w)).inv := by
      have hnat := hnb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
        ((Pseudofunctor.CoGrothendieck.map y.left).obj w)
        ((Pseudofunctor.CoGrothendieck.map y.left).map f)
      rw [← cancel_mono (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj w)).hom,
        Category.assoc, Category.assoc,
        (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj w)).inv_hom_id,
        Functor.comp_map, ← hnat,
        ← Category.assoc (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).inv
          (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).hom,
        (cb ((Pseudofunctor.CoGrothendieck.map y.left).obj z)).inv_hom_id, Category.id_comp,
        Functor.comp_map (F := Pseudofunctor.CoGrothendieck.map y.left)
          (G := fam(b,A,n₂,d₂)) f]
      exact (Category.comp_id _).symm
    have hc : markedMapCurveMap (fam(y,Y,n₂,β₂).map f) ≫ ((G.glue w).right ≫
          (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
          markedMapCurveMap (ηg.inv.app w)) =
        ((G.glue z).right ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
          markedMapCurveMap (ηg.inv.app z)) ≫
          markedMapCurveMap (fam(show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c, A, k, d).map f) := by
      have hccnat := hnc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)
        ((Pseudofunctor.CoGrothendieck.map g.left).obj w)
        ((Pseudofunctor.CoGrothendieck.map g.left).map f)
      have hrc := G.right_comm f
      calc markedMapCurveMap (fam(y,Y,n₂,β₂).map f) ≫ ((G.glue w).right ≫
            (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
            markedMapCurveMap (ηg.inv.app w))
          = (G.glue z).right ≫ markedMapCurveMap (fam(g,Y,k,β).map f) ≫
            (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom ≫
            markedMapCurveMap (ηg.inv.app w) := by
            rw [← Category.assoc _ (G.glue w).right, ← hrc]; simp only [Category.assoc]
        _ = (G.glue z).right ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
            markedMapCurveMap (fam(c,A,k,d).map
              ((Pseudofunctor.CoGrothendieck.map g.left).map f)) ≫
            markedMapCurveMap (ηg.inv.app w) := by
            rw [Functor.comp_map,
              ← Category.assoc (markedMapCurveMap (stableMapFamily Y k β |>.map
                ((Pseudofunctor.CoGrothendieck.map g.left).map f)))
              (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj w)).hom, ← hccnat]
            simp only [Category.assoc]
        _ = ((G.glue z).right ≫ (cc ((Pseudofunctor.CoGrothendieck.map g.left).obj z)).hom ≫
              markedMapCurveMap (ηg.inv.app z)) ≫
            markedMapCurveMap (fam(show Q.toOver ⟶ M(A,k,d).toOver from g ≫ c, A, k, d).map f) := by
            rw [← Functor.comp_map, hηg]; simp only [Category.assoc]
    rw [(hglue' z).2.1, (hglue' w).2.1, Iso.trans_inv, Iso.trans_inv, Iso.trans_hom,
      Iso.trans_hom, markedMapCurveIsoOfIso_inv, markedMapCurveIsoOfIso_inv,
      markedMapCurveIsoOfIso_hom, markedMapCurveIsoOfIso_hom, hθyinv z, hθyinv w,
      hθghom z, hθghom w]
    simpa only [Category.assoc] using cutGluingNaturality ha hb hc

end HodgeAtoms
