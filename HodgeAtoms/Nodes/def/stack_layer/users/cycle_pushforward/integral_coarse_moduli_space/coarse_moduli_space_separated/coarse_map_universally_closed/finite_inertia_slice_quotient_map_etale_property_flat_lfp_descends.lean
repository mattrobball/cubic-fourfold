module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Flatness and local finite presentation descend along a representably flat surjective chart map
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Flatness and local finite presentation descend along `φ`: if `qB` is flat and locally of
finite presentation on some étale presentation (via the presentation `πB`), `qR` is a morphism
from an algebraic space, `φ` is over the base, and every scheme point of the target of `φ`
lifts through `φ` and through any étale presentation of the source of `φ` after a flat, locally
of finite presentation surjective base change of schemes, with the lifted scheme an étale
presentation of the fibre product, then `qR` is flat and locally of finite presentation on the
chosen étale presentation of its source: the composite from the lifted scheme to the base is
flat and locally of finite presentation (it factors through the étale map to `Bsp` followed by
the flat base-change morphism), so both properties descend along the flat surjective locally
finitely presented base change. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_flat_lfp_descends"]
theorem holdsViaSome_flat_lfp_of_phi_chart {Bsp Rsp : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hRsp : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace Rsp)
    (qB : Bsp ⟶ yoneda.obj T) (qR : Rsp ⟶ yoneda.obj T) (φ : Bsp ⟶ Rsp)
    (hφ : φ ≫ qR = qB)
    (hchart : ∀ (S : Scheme.{u}) (g : yoneda.obj S ⟶ Rsp) (πB : EtalePresentation Bsp),
      ∃ (W : Scheme.{u}) (p : W ⟶ S) (d : W ⟶ πB.U)
        (hcomm : (yoneda.map d ≫ πB.a) ≫ φ = yoneda.map p ≫ g),
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
          EtaleAtlas (pullback.lift (yoneda.map d ≫ πB.a) (yoneda.map p) hcomm))
    (hB : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) qB) :
    HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) qR := by
  obtain ⟨πB, hπB⟩ := hB
  obtain ⟨VR, aR, haR⟩ := hRsp.exists_etaleAtlas
  obtain ⟨W, p, d, hcomm, hpflat, hplfp, hpsurj, hatlas⟩ := hchart VR aR πB
  set vB : πB.U ⟶ T := yoneda.preimage (πB.a ≫ qB) with hvBdef
  set r : VR ⟶ T := yoneda.preimage (aR ≫ qR) with hrdef
  set b : yoneda.obj W ⟶ Bsp := yoneda.map d ≫ πB.a with hbdef
  have hb_et : MorphismProperty.presheaf @Etale b := by
    have hEtcomp : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hcomp : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    have hbase : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    have hfst : MorphismProperty.presheaf @Etale (pullback.fst φ aR) :=
      MorphismProperty.pullback_fst φ aR haR.etale
    have hcomp' := MorphismProperty.comp_mem _ _ _ hatlas.etale hfst
    rwa [pullback.lift_fst] at hcomp'
  have key : Flat (yoneda.preimage (b ≫ qB)) ∧
      LocallyOfFinitePresentation (yoneda.preimage (b ≫ qB)) := by
    let hr := πB.isEtaleAtlas.relativelyRepresentable
    let W2 : Scheme.{u} := hr.pullback b
    let e2 : W2 ⟶ W := hr.snd b
    let d2 : W2 ⟶ πB.U := hr.fst' b
    have he2et : Etale e2 := πB.isEtaleAtlas.etale_snd b
    have he2surj : Surjective e2 := πB.isEtaleAtlas.surjective_snd b
    have hd2et : Etale d2 := by
      have hbase : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
      have hpres : MorphismProperty.presheaf @Etale (yoneda.map d2) := by
        rw [show yoneda.map d2 = hr.fst b from hr.map_fst' b]
        exact MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback
          (hr.isPullback b).flip hb_et
      exact MorphismProperty.of_relative_map hpres
    have hcomp_eq : e2 ≫ yoneda.preimage (b ≫ qB) = d2 ≫ vB := by
      apply yoneda.map_injective
      calc yoneda.map (e2 ≫ yoneda.preimage (b ≫ qB))
          = yoneda.map e2 ≫ (b ≫ qB) := by
            rw [Functor.map_comp, yoneda.map_preimage]
        _ = (yoneda.map e2 ≫ b) ≫ qB := by rw [← Category.assoc]
        _ = (hr.fst b ≫ πB.a) ≫ qB := by rw [hr.w b]
        _ = yoneda.map d2 ≫ (πB.a ≫ qB) := by
            rw [hr.map_fst' b, Category.assoc]
        _ = yoneda.map (d2 ≫ vB) := by
            rw [Functor.map_comp,
              show yoneda.map vB = πB.a ≫ qB from yoneda.map_preimage _]
    haveI : Etale e2 := he2et
    haveI : Surjective e2 := he2surj
    haveI : Etale d2 := hd2et
    haveI : Flat vB := hπB.1
    haveI : LocallyOfFinitePresentation vB := hπB.2
    have hlfp2 : LocallyOfFinitePresentation (e2 ≫ yoneda.preimage (b ≫ qB)) := by
      rw [hcomp_eq]; infer_instance
    haveI : LocallyOfFinitePresentation (e2 ≫ yoneda.preimage (b ≫ qB)) := hlfp2
    have hr_lfp : LocallyOfFinitePresentation (yoneda.preimage (b ≫ qB)) :=
      Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp_of_fppf e2 _
    have hflat2 : Flat (e2 ≫ yoneda.preimage (b ≫ qB)) := by
      rw [hcomp_eq]; infer_instance
    haveI : Flat (e2 ≫ yoneda.preimage (b ≫ qB)) := hflat2
    haveI : LocallyOfFinitePresentation (yoneda.preimage (b ≫ qB)) := hr_lfp
    exact ⟨AlgebraicGeometry.Flat.of_comp_surjective e2 _, hr_lfp⟩
  have hcomp : p ≫ r = yoneda.preimage (b ≫ qB) := by
    apply yoneda.map_injective
    calc yoneda.map (p ≫ r) = yoneda.map p ≫ (aR ≫ qR) := by
          rw [Functor.map_comp,
            show yoneda.map r = aR ≫ qR from yoneda.map_preimage _]
      _ = (yoneda.map p ≫ aR) ≫ qR := by rw [← Category.assoc]
      _ = (b ≫ φ) ≫ qR := by rw [hcomm]
      _ = b ≫ qB := by rw [Category.assoc, hφ]
      _ = yoneda.map (yoneda.preimage (b ≫ qB)) := by rw [yoneda.map_preimage]
  haveI : Flat p := hpflat
  haveI : Surjective p := hpsurj
  haveI : LocallyOfFinitePresentation p := hplfp
  have hlfppr : LocallyOfFinitePresentation (p ≫ r) := by rw [hcomp]; exact key.2
  have hflatpr : Flat (p ≫ r) := by rw [hcomp]; exact key.1
  have hr_lfp : LocallyOfFinitePresentation r := by
    haveI : LocallyOfFinitePresentation (p ≫ r) := hlfppr
    exact Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp_of_fppf p r
  have hr_flat : Flat r := by
    haveI : LocallyOfFinitePresentation r := hr_lfp
    haveI : Flat (p ≫ r) := hflatpr
    exact AlgebraicGeometry.Flat.of_comp_surjective p r
  exact ⟨⟨VR, aR, haR⟩, ⟨hr_flat, hr_lfp⟩⟩

end HodgeAtoms.Stack
