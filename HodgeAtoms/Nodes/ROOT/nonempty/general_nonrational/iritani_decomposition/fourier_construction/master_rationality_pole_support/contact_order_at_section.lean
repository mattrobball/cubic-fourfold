module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marked_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_closed_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_quotient_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_action_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_unit_section
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- The contact condition in the slice extension pulls back on the underlying tests. -/
theorem contact_order_slice_pull
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    ∀ (E U : Scheme.{0}) (a : U ⟶ E) (x : M.X.toSchPseudofunctor.obj ⟨op E⟩),
      let w := (M.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x
      ∀ (j : ℕ) (u : U),
        HasContactOrderGe w.1.fiber.obj.of.obj.curve idx
          (w.1.fiber.obj.of.obj.map ≫ pullback.fst Y.over.hom w.1.base.hom) D j (eqToHom w.2.symm u) ↔
        HasContactOrderGe x.1.fiber.obj.of.obj.curve idx
          (x.1.fiber.obj.of.obj.map ≫ pullback.fst Y.over.hom x.1.base.hom) D j (eqToHom x.2.symm (a u)) := by
  intro X M E U a x w j u
  let A := TargetPresheafAction.ofModObj G Y.over
  let l := Pseudofunctor.CoGrothendieck.cartesianLift (F := M.X.toSchPseudofunctor) x a
  let b : w.1 ⟶ x.1 := (sliceExtensionTotalComparison X.stack.val).map l
  have i : (markedMapPull Y.over.hom n b.base ⋙ markedMapPostcompAct A n w.1.base 1).obj
      x.1.fiber.obj ⟶ w.1.fiber.obj := by
    rw [markedMapPostcompAct_one]
    exact ⟨b.fiber.hom.iso.symm⟩
  have hh := contactOrderGe_markedMap A D hD b.base 1 (hact _ _) x.1.fiber.obj
    w.1.fiber.obj i idx j (eqToHom w.2.symm u)
  have he : eqToHom w.2.symm ≫ b.base.left ≫ eqToHom x.2 = a :=
    sliceExtensionTotalComparison_map_base_left X.stack.val l
  have he' : eqToHom w.2.symm ≫ b.base.left = a ≫ eqToHom x.2.symm := by
    apply (cancel_mono (eqToHom x.2)).mp
    rw [Category.assoc, he, Category.assoc, eqToHom_trans x.2.symm x.2,
      eqToHom_refl, Category.comp_id]
  have hp : b.base.left (eqToHom w.2.symm u) = eqToHom x.2.symm (a u) :=
    congrArg (fun l : U ⟶ x.1.base.left => l u) he'
  rwa [hp] at hh

set_option backward.isDefEq.respectTransparency false in
/-- Contact on the quotient chart is detected by evaluation at a torsor section. -/
theorem contact_order_at_section
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    let P := stackActionQuotientSlicePresentation G X.stack X.action
    let B := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let χ := (actionQuotientUnderlyingTestMarking G X.stack X.action).val
    ∀ (k : StackInGroupoids.Hom M.X Q.X), ContactAtlasLift G X.stack X.action k →
      ∀ (E : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op E⟩),
      let y := (Pseudofunctor.CoGrothendieck.map k).obj ⟨E, x⟩
      let v := B.obj y
      ∀ (s : v.base.base ⟶ ((torsorTotalSpace G).obj v.base).X), s ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at G X.action ((torsorTotalSpace G).obj v.base)
        v.base.base s v.fiber
      ∀ (j : ℕ) (t : v.base.base.left),
        HasContactOrderGe z.obj.of.obj.curve idx
          (z.obj.of.obj.map ≫ pullback.fst Y.over.hom v.base.base.hom) D j t ↔
        HasContactOrderGe x.1.fiber.obj.of.obj.curve idx
          (x.1.fiber.obj.of.obj.map ≫ pullback.fst Y.over.hom x.1.base.hom) D j
            (eqToHom x.2.symm (χ.hom.app y t)) := by
  intro X M Q P B χ k hk E x y v s hs z j t
  let A := TargetPresheafAction.ofModObj G Y.over
  let r : E := χ.hom.app y t
  let U := Spec (E.residueField r)
  let a := E.fromSpecResidueField r
  let u : U := IsLocalRing.closedPoint (E.residueField r)
  let w := (M.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x
  let l := Pseudofunctor.CoGrothendieck.cartesianLift (F := M.X.toSchPseudofunctor) x a
  have hh := contact_order_slice_pull Y hG n β idx D hD hact E U a x j u
  rw [show a u = r from Scheme.fromSpecResidueField_apply _ _] at hh
  let K := Pseudofunctor.CoGrothendieck.map k
  let y' := K.obj ⟨U, w⟩
  let v' := B.obj y'
  let m : v' ⟶ v := B.map (K.map l)
  obtain ⟨s', hs', h⟩ := contact_aligned_section G m.base s hs
  let z' : X.stack.val.CoGrothendieck := ⟨v'.base.base,
    coherentEquivariantMap_at G X.action ((torsorTotalSpace G).obj v'.base)
      v'.base.base s' v'.fiber⟩
  obtain ⟨e⟩ := coherentEquivariantMap_at_aligned G X.action ((torsorTotalSpace G).map m.base)
    v'.fiber v.fiber m.fiber m.base.base s' s h (X.stack.property.1 _)
  have i' : (markedMapPull Y.over.hom n m.base.base ⋙
      markedMapPostcompAct A n v'.base.base 1).obj z.obj ⟶ z'.fiber.obj := by
    rw [markedMapPostcompAct_one]
    exact e.inv.hom
  obtain ⟨f⟩ := hk U w v' (𝟙 _) s' hs'
  let c := v'.fiber.val.obj (unitLabel s')
  have hc : c.base = (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op v'.base.base) :=
    Functor.congr_obj v'.fiber.property (unitLabel s')
  have hc' : X.action.action.obj ⟨c.base⟩ = X.stack.val.obj ⟨op v'.base.base⟩ :=
    (congrArg (fun a => X.action.action.obj ⟨a⟩) hc).trans
      (congrArg (fun F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} =>
        F.obj ⟨op v'.base.base⟩) X.action.restrict)
  obtain ⟨d, _⟩ := (nonempty_fiberIso_iff_actionSectionFunctor X.action X.stack.property.1
    c v'.base.base z'.fiber hc hc').mp ⟨Iso.refl _⟩
  obtain ⟨p, g, ⟨o⟩⟩ := stableMapAction_arrow Y G hG n β (𝟙 G) z' w.1 (d.inv ≫ f)
  have hw := contactOrderGe_markedMap A D hD p g (hact _ _) z'.fiber.obj w.1.fiber.obj
    o idx j (eqToHom w.2.symm u)
  let t' := p.left (eqToHom w.2.symm u)
  have ht : m.base.base.left t' = t := by
    have nat : m.base.base.left ≫ χ.hom.app y = χ.hom.app y' ≫ a :=
      χ.hom.naturality (K.map l)
    apply (Scheme.Hom.homeomorph (χ.hom.app y)).injective
    have ht' : a (χ.hom.app y' t') = r := Scheme.fromSpecResidueField_apply _ _
    exact (congrArg (fun l : v'.base.base.left ⟶ E => l t') nat).trans ht'
  have hz := contactOrderGe_markedMap A D hD m.base.base 1 (hact _ _) z.obj z'.fiber.obj
    i' idx j t'
  rw [ht] at hz
  exact hz.symm.trans (hw.symm.trans hh)

end HodgeAtoms.Stack
