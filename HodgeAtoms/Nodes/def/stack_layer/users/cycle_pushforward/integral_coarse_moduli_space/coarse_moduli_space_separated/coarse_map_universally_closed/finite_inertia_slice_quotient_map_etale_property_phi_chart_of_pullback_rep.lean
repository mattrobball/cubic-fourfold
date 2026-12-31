module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-!
# Scheme charts for a representably flat, locally finitely presented surjective map of presheaves
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If `φ` is representably flat, locally of finite presentation and surjective (every
fibre product along a scheme point is an algebraic space with those properties over the
scheme on some étale presentation), then every scheme point lifts through an étale
presentation of the source after a flat, locally of finite presentation surjective base
change of schemes, and the lifted scheme presents the fibre product. The map `d` to the
presenting scheme has no claimed property. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_phi_chart_of_pullback_rep"]
theorem phiChart_of_pullbackRep {Bsp Rsp : SchemePresheaf.{u}} (φ : Bsp ⟶ Rsp)
    (hrep : ∀ (S : Scheme.{u}) (g : yoneda.obj S ⟶ Rsp),
      IsAlgebraicSpace (pullback φ g) ∧
        HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) (pullback.snd φ g) ∧
        HoldsViaSome @Surjective (pullback.snd φ g)) :
    ∀ (S : Scheme.{u}) (g : yoneda.obj S ⟶ Rsp) (πB : EtalePresentation Bsp),
      ∃ (W : Scheme.{u}) (p : W ⟶ S) (d : W ⟶ πB.U)
        (hcomm : (yoneda.map d ≫ πB.a) ≫ φ = yoneda.map p ≫ g),
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
          EtaleAtlas (pullback.lift (yoneda.map d ≫ πB.a) (yoneda.map p) hcomm) := by
  intro S g πB
  obtain ⟨hQalg, hQflatlfp, hQsurj⟩ := hrep S g
  obtain ⟨W0, aQ, haQ⟩ := hQalg.exists_etaleAtlas
  set p0 : W0 ⟶ S := yoneda.preimage (aQ ≫ pullback.snd φ g) with hp0def
  have hp0eq : yoneda.map p0 = aQ ≫ pullback.snd φ g := yoneda.map_preimage _
  have hp0flat : Flat p0 :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) hQalg
      (pullback.snd φ g)).mp (by obtain ⟨π, hπ⟩ := hQflatlfp; exact ⟨π, hπ.1⟩) ⟨W0, aQ, haQ⟩
  have hp0lfp : LocallyOfFinitePresentation p0 :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hQalg
      (pullback.snd φ g)).mp (by obtain ⟨π, hπ⟩ := hQflatlfp; exact ⟨π, hπ.2⟩) ⟨W0, aQ, haQ⟩
  have hp0surj : Surjective p0 :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hQalg
      (pullback.snd φ g)).mp hQsurj ⟨W0, aQ, haQ⟩
  set b0 : yoneda.obj W0 ⟶ Bsp := aQ ≫ pullback.fst φ g with hb0def
  let hr := πB.isEtaleAtlas.relativelyRepresentable
  let W : Scheme.{u} := hr.pullback b0
  let e : W ⟶ W0 := hr.snd b0
  let d : W ⟶ πB.U := hr.fst' b0
  have he_et : Etale e := πB.isEtaleAtlas.etale_snd b0
  have he_surj : Surjective e := πB.isEtaleAtlas.surjective_snd b0
  have hw : yoneda.map d ≫ πB.a = yoneda.map e ≫ b0 := by
    calc yoneda.map d ≫ πB.a = hr.fst b0 ≫ πB.a := by rw [hr.map_fst']
      _ = yoneda.map e ≫ b0 := hr.w b0
  have hcomm : (yoneda.map d ≫ πB.a) ≫ φ = yoneda.map (e ≫ p0) ≫ g := by
    calc (yoneda.map d ≫ πB.a) ≫ φ = (yoneda.map e ≫ b0) ≫ φ := by rw [hw]
      _ = yoneda.map e ≫ (aQ ≫ (pullback.fst φ g ≫ φ)) := by
          simp only [hb0def, Category.assoc]
      _ = yoneda.map e ≫ (aQ ≫ (pullback.snd φ g ≫ g)) := by rw [pullback.condition]
      _ = (yoneda.map e ≫ yoneda.map p0) ≫ g := by
          rw [hp0eq]; simp only [Category.assoc]
      _ = yoneda.map (e ≫ p0) ≫ g := by rw [Functor.map_comp]
  haveI : Etale e := he_et
  haveI : Surjective e := he_surj
  haveI : Flat p0 := hp0flat
  haveI : LocallyOfFinitePresentation p0 := hp0lfp
  haveI : Surjective p0 := hp0surj
  refine ⟨W, e ≫ p0, d, hcomm, inferInstance, inferInstance, inferInstance, ?_⟩
  have hwq : pullback.lift (yoneda.map d ≫ πB.a) (yoneda.map (e ≫ p0)) hcomm =
      yoneda.map e ≫ aQ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hw, hb0def, Category.assoc]
    · rw [pullback.lift_snd, Functor.map_comp, hp0eq, Category.assoc]
  rw [hwq]
  exact EtaleAtlas.yoneda_map_comp haQ e

end HodgeAtoms.Stack
