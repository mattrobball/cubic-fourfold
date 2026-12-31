module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.stability_iff_finite_automorphisms
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.GenericProperness
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ProperFiniteFibre
import StacksFrontier.AlgebraicGeometry.Descent.AffineFppfFamilyEffective
import StacksFrontier.AlgebraicGeometry.Descent.FiniteDescentFromAffine
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.QuasiCompactLocal
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial
import HodgeAtoms.Nodes.over_tensor_is_pullback
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Descent.Representable
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

private def trivQuotientObj {S : Scheme.{u}} (G P T : Over S) [GrpObj G] [ModObj G P]
    [AlgebraicGeometry.Flat G.hom] [LocallyOfFinitePresentation G.hom] (p : T ⟶ P) :
    QuotientStackObj G P T := by
  letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  have hactFst : γ[G, G ⊗ T] ≫ fst G T = fst G (G ⊗ T) * (snd G (G ⊗ T) ≫ fst G T) := by
    rw [show γ[G, G ⊗ T] = (α_ G G T).inv ≫ μ[G] ▷ T from TauCeti.freeMod_smul G T]
    rw [Category.assoc, whiskerRight_fst, ← Category.assoc, Hom.mul_def]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hactOver : γ[G, G ⊗ T] ≫ snd G T = snd G (G ⊗ T) ≫ snd G T := by
    rw [show γ[G, G ⊗ T] = (α_ G G T).inv ≫ μ[G] ▷ T from TauCeti.freeMod_smul G T]
    rw [Category.assoc, whiskerRight_snd, associator_inv_snd]
  have hpb : IsPullback (fst G T).left (snd G T).left G.hom T.hom := isPullback_overTensor G T
  have hflat : AlgebraicGeometry.Flat (snd G T).left :=
    MorphismProperty.of_isPullback hpb (inferInstance : AlgebraicGeometry.Flat G.hom)
  have hlfp : LocallyOfFinitePresentation (snd G T).left :=
    MorphismProperty.of_isPullback hpb (inferInstance : LocallyOfFinitePresentation G.hom)
  have hsurj : Surjective (snd G T).left := by
    let sec : T ⟶ G ⊗ T := CartesianMonoidalCategory.lift (toUnit T ≫ η[G]) (𝟙 T)
    have hsec : sec.left ≫ (snd G T).left = 𝟙 T.left := by
      rw [← Over.comp_left]; simp [sec]
    exact ⟨fun t => ⟨sec.left.base t, by
      have := congrArg (fun f : T.left ⟶ T.left => f.base t) hsec
      simpa using this⟩⟩
  have htorsorIso : IsIso (fppfTorsorMap (G := G) (snd G T) hactOver) := by
    let pbT : Scheme.{u} := pullback (snd G T).left (snd G T).left
    let p1 : pbT ⟶ (G ⊗ T).left := pullback.fst _ _
    let p2 : pbT ⟶ (G ⊗ T).left := pullback.snd _ _
    let pbO : Over S := Over.mk (p1 ≫ (G ⊗ T).hom)
    let f1 : pbO ⟶ G ⊗ T := Over.homMk p1 rfl
    let f2 : pbO ⟶ G ⊗ T := Over.homMk p2 (by
      have hw : (G ⊗ T).hom = (snd G T).left ≫ T.hom := (Over.w (snd G T)).symm
      rw [hw, ← Category.assoc, ← pullback.condition, Category.assoc, ← hw]; rfl)
    let g1 : pbO ⟶ G := f1 ≫ fst G T
    let g2 : pbO ⟶ G := f2 ≫ fst G T
    let invOver : pbO ⟶ G ⊗ (G ⊗ T) :=
      CartesianMonoidalCategory.lift (g1 * g2⁻¹) f2
    refine ⟨⟨invOver.left, ?_, ?_⟩⟩
    · have h1 : fppfTorsorMap (G := G) (snd G T) hactOver ≫ f1.left =
          (γ[G, G ⊗ T]).left := pullback.lift_fst _ _ _
      have h2 : fppfTorsorMap (G := G) (snd G T) hactOver ≫ f2.left =
          (snd G (G ⊗ T)).left := pullback.lift_snd _ _ _
      let m : G ⊗ (G ⊗ T) ⟶ pbO := Over.homMk
        (fppfTorsorMap (G := G) (snd G T) hactOver) (by
          change fppfTorsorMap (G := G) (snd G T) hactOver ≫ f1.left ≫ (G ⊗ T).hom = _
          rw [← Category.assoc, h1, Over.w]; rfl)
      have hm1 : m ≫ f1 = γ[G, G ⊗ T] := Over.OverMorphism.ext h1
      have hm2 : m ≫ f2 = snd G (G ⊗ T) := Over.OverMorphism.ext h2
      have hcomp : m ≫ invOver = 𝟙 (G ⊗ (G ⊗ T)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.id_comp]
          rw [MonObj.comp_mul, GrpObj.comp_inv]
          have hg1 : m ≫ g1 = fst G (G ⊗ T) * (snd G (G ⊗ T) ≫ fst G T) := by
            dsimp [g1]; rw [← Category.assoc, hm1, hactFst]
          have hg2 : m ≫ g2 = snd G (G ⊗ T) ≫ fst G T := by
            dsimp [g2]; rw [← Category.assoc, hm2]
          rw [hg1, hg2, mul_inv_cancel_right]
        · rw [Category.assoc, lift_snd, Category.id_comp, hm2]
      exact congrArg CommaMorphism.left hcomp
    · apply pullback.hom_ext
      · rw [Category.assoc, fppfTorsorMap, pullback.lift_fst, Category.id_comp]
        have : invOver ≫ γ[G, G ⊗ T] = f1 := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, hactFst, MonObj.comp_mul, lift_fst, lift_snd_assoc]
            exact inv_mul_cancel_right g1 g2
          · rw [Category.assoc, hactOver, lift_snd_assoc]
            exact Over.OverMorphism.ext pullback.condition.symm
        exact congrArg CommaMorphism.left this
      · rw [Category.assoc, fppfTorsorMap, pullback.lift_snd, Category.id_comp,
          ← Over.comp_left, lift_snd]
        rfl
  exact
    { E := G ⊗ T
      π := snd G T
      act := TauCeti.freeModObj G T
      isTorsor := ⟨hactOver, hflat, hsurj, hlfp, htorsorIso⟩
      eps := (G ◁ p) ≫ γ[G, P]
      isEquivariant := by
        have h := (TauCeti.freeModDesc G ⟨P⟩ p).isModHom
        rwa [TauCeti.freeModDesc_hom] at h }

def quotientTrivIso {S : Scheme.{u}} {G P T : Over S} [GrpObj G] [ModObj G P]
    (x : QuotientStackObj G P T) (s : T ⟶ x.E) (hs : s ≫ x.π = 𝟙 T) :
    G ⊗ T ≅ x.E :=
  fppfTorsorSectionTrivializationIso x.π s hs

private def quotientHomEquivOfSections {S : Scheme.{u}} {G P T : Over S} [GrpObj G] [ModObj G P]
    {x₁ x₂ : QuotientStackObj G P T}
    (s₁ : T ⟶ x₁.E) (hs₁ : s₁ ≫ x₁.π = 𝟙 T)
    (s₂ : T ⟶ x₂.E) (hs₂ : s₂ ≫ x₂.π = 𝟙 T) :
    (x₁ ⟶ x₂) ≃ { g : T ⟶ G // g • (s₂ ≫ x₂.eps) = s₁ ≫ x₁.eps } := by
  let e₁ := quotientTrivIso x₁ s₁ hs₁
  let e₂ := quotientTrivIso x₂ s₂ hs₂
  haveI : IsIso e₁.hom := e₁.isIso_hom
  haveI : IsIso e₁.inv := e₁.isIso_inv
  haveI : IsIso e₂.hom := e₂.isIso_hom
  haveI : IsIso e₂.inv := e₂.isIso_inv
  have he₁_hom : e₁.hom = (G ◁ s₁) ≫ γ[G, x₁.E] :=
    fppfTorsorSectionTrivializationIso_hom x₁.π s₁ hs₁
  have he₂_hom : e₂.hom = (G ◁ s₂) ≫ γ[G, x₂.E] :=
    fppfTorsorSectionTrivializationIso_hom x₂.π s₂ hs₂
  have he₁_hom_over : e₁.hom ≫ x₁.π = snd G T := by
    simpa [e₁, quotientTrivIso] using fppfTorsorSectionTrivializationIso_hom_over x₁.π s₁ hs₁
  have he₂_hom_over : e₂.hom ≫ x₂.π = snd G T := by
    simpa [e₂, quotientTrivIso] using fppfTorsorSectionTrivializationIso_hom_over x₂.π s₂ hs₂
  have he₁_s : s₁ ≫ e₁.inv = CartesianMonoidalCategory.lift (1 : T ⟶ G) (𝟙 T) := by
    rw [← cancel_mono e₁.hom, Category.assoc, e₁.inv_hom_id, Category.comp_id, he₁_hom,
      lift_whiskerLeft_assoc, Category.id_comp, ← Hom.smul_def, one_smul]
  have he₁_inv_snd : e₁.inv ≫ snd G T = x₁.π := by
    rw [← he₁_hom_over, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have he₂_inv_snd : e₂.inv ≫ snd G T = x₂.π := by
    rw [← he₂_hom_over, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have htriv_act : ∀ (x : QuotientStackObj G P T) (s : T ⟶ x.E),
      (G ◁ s) ≫ γ[G, x.E] = (fst G T) • (snd G T ≫ s) := fun x s => by
    rw [Hom.smul_def]
    congr 1
  refine
    { toFun := fun φ =>
        ⟨s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T, by
          have hsec : s₁ ≫ φ.u ≫ e₂.inv =
              CartesianMonoidalCategory.lift (s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T) (𝟙 T) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [Category.assoc]
            · rw [Category.assoc, Category.assoc, he₂_inv_snd, lift_snd, φ.overT, hs₁]
          have hact : (s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T) • s₂ = s₁ ≫ φ.u := by
            rw [Hom.smul_def, ← Category.id_comp s₂, ← lift_whiskerLeft_assoc, ← he₂_hom,
              ← hsec, Category.assoc, Category.assoc, e₂.inv_hom_id, Category.comp_id]
          rw [← IsModHom.map_smul x₂.eps, hact, Category.assoc, φ.commutes]⟩
      invFun := fun ⟨g, hg⟩ =>
        let ρ : G ⊗ T ⟶ G ⊗ T :=
          CartesianMonoidalCategory.lift (fst G T * (snd G T ≫ g)) (snd G T)
        let ρInv : G ⊗ T ⟶ G ⊗ T :=
          CartesianMonoidalCategory.lift (fst G T * (snd G T ≫ g⁻¹)) (snd G T)
        haveI hρ : IsIso ρ := ⟨⟨ρInv, by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ρ, ρInv, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
          · simp [ρ, ρInv], by
          apply CartesianMonoidalCategory.hom_ext
          · simp [ρ, ρInv, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
          · simp [ρ, ρInv]⟩⟩
        { u := e₁.inv ≫ ρ ≫ e₂.hom
          overT := by
            rw [Category.assoc, Category.assoc, he₂_hom, Category.assoc, x₂.isTorsor.actOver,
              whiskerLeft_snd_assoc, hs₂, Category.comp_id]
            rw [lift_snd, he₁_inv_snd]
          isIso := inferInstance
          equivariant := by
            let : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
            have hactFst : γ[G, G ⊗ T] ≫ fst G T = fst G (G ⊗ T) * (snd G (G ⊗ T) ≫ fst G T) := by
              rw [show γ[G, G ⊗ T] = (α_ G G T).inv ≫ μ[G] ▷ T from TauCeti.freeMod_smul G T]
              rw [Category.assoc, whiskerRight_fst, ← Category.assoc, Hom.mul_def]
              congr 1
              apply CartesianMonoidalCategory.hom_ext <;> simp
            have hactSnd : γ[G, G ⊗ T] ≫ snd G T = snd G (G ⊗ T) ≫ snd G T := by
              rw [show γ[G, G ⊗ T] = (α_ G G T).inv ≫ μ[G] ▷ T from TauCeti.freeMod_smul G T]
              rw [Category.assoc, whiskerRight_snd, associator_inv_snd]
            refine ⟨?_⟩
            change γ[G, x₁.E] ≫ e₁.inv ≫ ρ ≫ e₂.hom = (G ◁ (e₁.inv ≫ ρ ≫ e₂.hom)) ≫ γ[G, x₂.E]
            rw [← cancel_epi (G ◁ e₁.hom), ← Category.assoc, ← whiskerLeft_comp_assoc,
              e₁.hom_inv_id_assoc]
            have he_eq : ∀ (x : QuotientStackObj G P T) (s : T ⟶ x.E),
                γ[G, G ⊗ T] ≫ (G ◁ s) ≫ γ[G, x.E] =
                  (G ◁ ((G ◁ s) ≫ γ[G, x.E])) ≫ γ[G, x.E] := fun x s => by
              have h := (TauCeti.freeModDesc G ⟨x.E⟩ s).isModHom.smul_hom
              rw [TauCeti.freeModDesc_hom] at h
              exact h
            have hact_ρ : γ[G, G ⊗ T] ≫ ρ = (G ◁ ρ) ≫ γ[G, G ⊗ T] := by
              apply CartesianMonoidalCategory.hom_ext
              · change γ[G, G ⊗ T] ≫ (ρ ≫ fst G T) = (G ◁ ρ) ≫ (γ[G, G ⊗ T] ≫ fst G T)
                rw [lift_fst, MonObj.comp_mul, hactFst, ← Category.assoc, hactSnd, MonObj.comp_mul,
                  whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst, MonObj.comp_mul, mul_assoc]
                simp [Category.assoc]
              · change γ[G, G ⊗ T] ≫ (ρ ≫ snd G T) = (G ◁ ρ) ≫ (γ[G, G ⊗ T] ≫ snd G T)
                rw [lift_snd, hactSnd, whiskerLeft_snd_assoc, lift_snd]
            rw [he₁_hom, ← he_eq x₁ s₁, Category.assoc, ← he₁_hom,
              e₁.hom_inv_id_assoc, ← Category.assoc, hact_ρ, Category.assoc,
              he₂_hom, he_eq x₂ s₂, ← whiskerLeft_comp_assoc]
          commutes := by
            rw [← cancel_epi e₁.hom, ← Category.assoc, e₁.hom_inv_id_assoc, Category.assoc,
              he₂_hom, htriv_act x₂ s₂, IsModHom.map_smul, ModObj.comp_smul, he₁_hom,
              htriv_act x₁ s₁, IsModHom.map_smul]
            have h1 : ρ ≫ fst G T = fst G T * (snd G T ≫ g) := lift_fst _ _
            have h2 : ρ ≫ snd G T = snd G T := lift_snd _ _
            rw [h1, ← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc,
              mul_smul, ← ModObj.comp_smul, hg] }
      left_inv := fun φ => by
        apply QuotientStackHom.ext
        rw [← cancel_epi e₁.hom, ← Category.assoc, e₁.hom_inv_id, Category.id_comp]
        let g := s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T
        have hsec : s₁ ≫ φ.u ≫ e₂.inv = CartesianMonoidalCategory.lift g (𝟙 T) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [g, Category.assoc]
          · rw [Category.assoc, Category.assoc, he₂_inv_snd, lift_snd, φ.overT, hs₁]
        have hact : g • s₂ = s₁ ≫ φ.u := by
          rw [Hom.smul_def, ← Category.id_comp s₂, ← lift_whiskerLeft_assoc, ← he₂_hom,
            ← hsec, Category.assoc, Category.assoc, e₂.inv_hom_id, Category.comp_id]
        rw [he₂_hom, htriv_act x₂ s₂, ModObj.comp_smul, lift_fst, lift_snd_assoc, mul_smul,
          ← ModObj.comp_smul, hact, he₁_hom, htriv_act x₁ s₁, IsModHom.map_smul, Category.assoc]
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        dsimp only
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, he₁_s, Category.assoc,
          Category.assoc, Category.assoc, e₂.hom_inv_id_assoc, lift_fst, MonObj.comp_mul,
          lift_fst, lift_snd_assoc, Category.id_comp, one_mul] }

private theorem quotientHomEquivOfSections_spec {S : Scheme.{u}} {G P T : Over S}
    [GrpObj G] [ModObj G P] {x₁ x₂ : QuotientStackObj G P T}
    (s₁ : T ⟶ x₁.E) (hs₁ : s₁ ≫ x₁.π = 𝟙 T)
    (s₂ : T ⟶ x₂.E) (hs₂ : s₂ ≫ x₂.π = 𝟙 T)
    (φ : x₁ ⟶ x₂) (g : T ⟶ G) :
    (quotientHomEquivOfSections s₁ hs₁ s₂ hs₂ φ).1 = g ↔ g • s₂ = s₁ ≫ φ.u := by
  let e₂ := quotientTrivIso x₂ s₂ hs₂
  have he₂_hom : e₂.hom = (G ◁ s₂) ≫ γ[G, x₂.E] :=
    fppfTorsorSectionTrivializationIso_hom x₂.π s₂ hs₂
  have he₂_hom_over : e₂.hom ≫ x₂.π = snd G T := by
    simpa [e₂, quotientTrivIso] using fppfTorsorSectionTrivializationIso_hom_over x₂.π s₂ hs₂
  have he₂_inv_snd : e₂.inv ≫ snd G T = x₂.π := by
    rw [← he₂_hom_over, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hval : (quotientHomEquivOfSections s₁ hs₁ s₂ hs₂ φ).1 = s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T := rfl
  have hsec : s₁ ≫ φ.u ≫ e₂.inv =
      CartesianMonoidalCategory.lift (s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T) (𝟙 T) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · rw [Category.assoc, Category.assoc, he₂_inv_snd, lift_snd, φ.overT, hs₁]
  have hact : (s₁ ≫ φ.u ≫ e₂.inv ≫ fst G T) • s₂ = s₁ ≫ φ.u := by
    rw [Hom.smul_def, ← Category.id_comp s₂, ← lift_whiskerLeft_assoc, ← he₂_hom,
      ← hsec, Category.assoc, Category.assoc, e₂.inv_hom_id, Category.comp_id]
  constructor
  · rintro rfl; exact hact
  · intro hg
    rw [hval]
    have hlift : CartesianMonoidalCategory.lift g (𝟙 T) ≫ e₂.hom = s₁ ≫ φ.u := by
      rw [he₂_hom, lift_whiskerLeft_assoc, Category.id_comp, ← Hom.smul_def, hg]
    have hinv : CartesianMonoidalCategory.lift g (𝟙 T) = s₁ ≫ φ.u ≫ e₂.inv := by
      rw [← Category.assoc, ← hlift, Category.assoc, e₂.hom_inv_id, Category.comp_id]
    have := congrArg (· ≫ fst G T) hinv
    simpa [Category.assoc] using this.symm

private theorem quotientHomEquivOfSections_pullback {S : Scheme.{u}} {G P T T' : Over S}
    [GrpObj G] [ModObj G P] {x₁ x₂ : QuotientStackObj G P T}
    (s₁ : T ⟶ x₁.E) (hs₁ : s₁ ≫ x₁.π = 𝟙 T)
    (s₂ : T ⟶ x₂.E) (hs₂ : s₂ ≫ x₂.π = 𝟙 T)
    (k : T' ⟶ T) (φ : x₁ ⟶ x₂) :
    let s₁' : T' ⟶ (QuotientStack.pullbackObj k x₁).E :=
      pullback.lift (k ≫ s₁) (𝟙 T') (by rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp])
    let s₂' : T' ⟶ (QuotientStack.pullbackObj k x₂).E :=
      pullback.lift (k ≫ s₂) (𝟙 T') (by rw [Category.assoc, hs₂, Category.comp_id, Category.id_comp])
    (quotientHomEquivOfSections s₁' (pullback.lift_snd _ _ _) s₂' (pullback.lift_snd _ _ _)
      (QuotientStack.pullbackHom k φ)).1 =
      k ≫ (quotientHomEquivOfSections s₁ hs₁ s₂ hs₂ φ).1 := by
  intro s₁' s₂'
  refine (quotientHomEquivOfSections_spec s₁' (pullback.lift_snd _ _ _) s₂' (pullback.lift_snd _ _ _)
    (QuotientStack.pullbackHom k φ) _).mpr ?_
  have hact : (quotientHomEquivOfSections s₁ hs₁ s₂ hs₂ φ).1 • s₂ = s₁ ≫ φ.u :=
    (quotientHomEquivOfSections_spec s₁ hs₁ s₂ hs₂ φ _).mp rfl
  rw [Hom.smul_def]
  let t₁ : T' ⟶ pullback x₁.π k := s₁'
  let t₂ : T' ⟶ pullback x₂.π k := s₂'
  let uφ : pullback x₁.π k ⟶ pullback x₂.π k := (QuotientStack.pullbackHom k φ).u
  change CartesianMonoidalCategory.lift (k ≫ (quotientHomEquivOfSections s₁ hs₁ s₂ hs₂ φ).1) t₂ ≫
    pullbackSMul x₂.π k x₂.isTorsor.actOver = t₁ ≫ uφ
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    have hfst : pullbackSMul x₂.π k x₂.isTorsor.actOver ≫ pullback.fst x₂.π k =
        (G ◁ pullback.fst x₂.π k) ≫ γ[G, x₂.E] := pullback.lift_fst _ _ _
    rw [hfst, lift_whiskerLeft_assoc, ← Hom.smul_def]
    have hs₁' : t₁ ≫ pullback.fst x₁.π k = k ≫ s₁ := pullback.lift_fst _ _ _
    have hs₂' : t₂ ≫ pullback.fst x₂.π k = k ≫ s₂ := pullback.lift_fst _ _ _
    have hmfst : uφ ≫ pullback.fst x₂.π k = pullback.fst x₁.π k ≫ φ.u := pullback.lift_fst _ _ _
    rw [hs₂', ← ModObj.comp_smul, hact, hmfst, ← Category.assoc t₁, hs₁', Category.assoc]
  · rw [Category.assoc, Category.assoc]
    have hsnd : pullbackSMul x₂.π k x₂.isTorsor.actOver ≫ pullback.snd x₂.π k =
        snd G _ ≫ pullback.snd x₂.π k := pullback.lift_snd _ _ _
    rw [hsnd, lift_snd_assoc, pullback.lift_snd]
    have hover : uφ ≫ pullback.snd x₂.π k = pullback.snd x₁.π k := (QuotientStack.pullbackHom k φ).overT
    rw [hover]
    exact (pullback.lift_snd _ _ _).symm

private theorem finite_of_finite_algClosed_sections {K : Type u} [Field K] [IsAlgClosed K]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType p] [QuasiCompact p]
    (hfin : Finite { s : Spec (CommRingCat.of K) ⟶ Z // s ≫ p = 𝟙 _ }) : Finite Z := by
  have hAff : ∀ (R : CommRingCat.{u}) (φ : CommRingCat.of K ⟶ R),
      φ.hom.FiniteType →
      Finite { ψ : R ⟶ CommRingCat.of K // φ ≫ ψ = 𝟙 _ } →
      Finite (PrimeSpectrum R) := by
    intro R φ hφ hsec
    have hJac : IsJacobsonRing R := RingHom.FiniteType.isJacobsonRing hφ
    let : Algebra K R := φ.hom.toAlgebra
    have hMax : Finite (MaximalSpectrum R) := by
      have hex : ∀ 𝔪 : MaximalSpectrum R,
          ∃ ψ : { ψ : R ⟶ CommRingCat.of K // φ ≫ ψ = 𝟙 _ },
            RingHom.ker ψ.1.hom = 𝔪.asIdeal := by
        intro 𝔪
        have : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal
        let L := R ⧸ 𝔪.asIdeal
        let : Field L := Ideal.Quotient.field 𝔪.asIdeal
        let q : R →+* L := Ideal.Quotient.mk 𝔪.asIdeal
        have hqft : (q.comp φ.hom).FiniteType :=
          (RingHom.FiniteType.of_surjective q Ideal.Quotient.mk_surjective).comp hφ
        have hqfin : (q.comp φ.hom).Finite :=
          RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hqft
        let : Algebra K L := (q.comp φ.hom).toAlgebra
        have hmod : Module.Finite K L := RingHom.finite_algebraMap.mp hqfin
        have : Algebra.IsAlgebraic K L := @Algebra.IsAlgebraic.of_finite K L _ _ _ _ hmod
        let e : L →ₐ[K] K := IsAlgClosed.lift
        let ψ : R ⟶ CommRingCat.of K := CommRingCat.ofHom (e.toRingHom.comp q)
        have hcomp : φ ≫ ψ = 𝟙 (CommRingCat.of K) := by
          ext x
          exact e.commutes x
        refine ⟨⟨ψ, hcomp⟩, ?_⟩
        ext r
        simp only [RingHom.mem_ker, ψ, CommRingCat.hom_ofHom, RingHom.comp_apply]
        constructor
        · intro hr
          have : q r = 0 := (RingHom.injective e.toRingHom) (by simpa using hr)
          exact Ideal.Quotient.eq_zero_iff_mem.mp this
        · intro hr
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      choose f hf using hex
      refine Finite.of_injective f fun 𝔪₁ 𝔪₂ h => ?_
      apply MaximalSpectrum.ext
      rw [← hf 𝔪₁, ← hf 𝔪₂, h]
    let toMax : PrimeSpectrum R → Set (MaximalSpectrum R) :=
      fun 𝔭 => { 𝔪 | 𝔭.asIdeal ≤ 𝔪.asIdeal }
    refine Finite.of_injective toMax fun 𝔭₁ 𝔭₂ h => ?_
    apply PrimeSpectrum.ext
    have hJ : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal.jacobson = 𝔭.asIdeal := fun 𝔭 =>
      isJacobsonRing_iff_prime_eq.mp hJac 𝔭.asIdeal 𝔭.isPrime
    rw [← hJ 𝔭₁, ← hJ 𝔭₂]
    simp only [Ideal.jacobson]
    congr 1
    ext J
    constructor
    · rintro ⟨h1, hmax⟩
      have hmem : (⟨J, hmax⟩ : MaximalSpectrum R) ∈ toMax 𝔭₁ := h1
      rw [h] at hmem
      exact ⟨hmem, hmax⟩
    · rintro ⟨h2, hmax⟩
      have hmem : (⟨J, hmax⟩ : MaximalSpectrum R) ∈ toMax 𝔭₂ := h2
      rw [← h] at hmem
      exact ⟨hmem, hmax⟩
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
  let cov := Z.affineCover
  have hopen : ∀ i : cov.I₀, IsOpen (Set.range (cov.f i).base) :=
    fun i => (cov.f i).isOpenEmbedding.isOpen_range
  have hcover : (Set.univ : Set Z) ⊆ ⋃ i : cov.I₀, Set.range (cov.f i).base := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨cov.idx z, cov.covers z⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  have hfin_i : ∀ i : cov.I₀, Finite (cov.X i) := by
    intro i
    let U := cov.X i
    have : IsAffine U := inferInstance
    let eU : U ≅ Spec Γ(U, ⊤) := U.isoSpec
    let R := Γ(U, ⊤)
    have hft : LocallyOfFiniteType (eU.inv ≫ cov.f i ≫ p) := inferInstance
    let φ : CommRingCat.of K ⟶ R := (Spec.fullyFaithful.preimage (eU.inv ≫ cov.f i ≫ p)).unop
    have hspec : Spec.map φ = eU.inv ≫ cov.f i ≫ p := by
      simp [φ]
    have hφ : φ.hom.FiniteType := by
      rw [← LocallyOfFiniteType.SpecMap_iff, hspec]
      exact hft
    have hsec : Finite { ψ : R ⟶ CommRingCat.of K // φ ≫ ψ = 𝟙 _ } := by
      let toSec : { ψ : R ⟶ CommRingCat.of K // φ ≫ ψ = 𝟙 _ } →
          { t : Spec (CommRingCat.of K) ⟶ Z // t ≫ p = 𝟙 _ } :=
        fun ⟨ψ, hψ⟩ => ⟨Spec.map ψ ≫ eU.inv ≫ cov.f i, by
          rw [Category.assoc, Category.assoc, ← hspec, ← Spec.map_comp, hψ, Spec.map_id]⟩
      refine Finite.of_injective toSec fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ heq => ?_
      have h1 : Spec.map ψ₁ ≫ eU.inv ≫ cov.f i = Spec.map ψ₂ ≫ eU.inv ≫ cov.f i :=
        congrArg Subtype.val heq
      have h2 : Spec.map ψ₁ = Spec.map ψ₂ :=
        (cancel_mono (eU.inv ≫ cov.f i)).mp h1
      have h3 : ψ₁.op = ψ₂.op := Spec.fullyFaithful.map_injective h2
      exact Subtype.ext (Quiver.Hom.op_inj h3)
    have hfinSpec : Finite (Spec R) := hAff R φ hφ hsec
    exact Finite.of_equiv (Spec R) eU.symm.schemeIsoToHomeo.toEquiv
  have hunion : (⋃ i ∈ s, Set.range (cov.f i).base).Finite :=
    s.finite_toSet.biUnion fun i _ => Set.finite_range _
  have huniv : (Set.univ : Set Z).Finite := hunion.subset hs
  exact Set.finite_univ_iff.mp huniv

private theorem isFinite_actionDiag_of_valuative_and_finite_hom {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (G P : Over S) [GrpObj G] [ModObj G P]
    [AlgebraicGeometry.Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom]
    (hval : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
      (sR : Spec (CommRingCat.of R) ⟶ S)
      (q₁ q₂ : QuotientStackObj G P (Over.mk sR)),
      let j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
        Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl
      Function.Bijective (QuotientStack.pullbackHom j (x := q₁) (y := q₂)))
    (hfinHom : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (sK : Spec (CommRingCat.of K) ⟶ S)
      (q₁ q₂ : QuotientStackObj G P (Over.mk sK)),
      Finite (q₁ ⟶ q₂)) :
    IsFinite (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left := by
  let αO : G ⊗ P ⟶ P ⊗ P := CartesianMonoidalCategory.lift γ[G, P] (snd G P)
  let V : Scheme.{u} := (G ⊗ P).left
  let W : Scheme.{u} := (P ⊗ P).left
  let α : V ⟶ W := αO.left
  -- Noetherian, locally of finite type, and quasi-compact setup
  have hpbW : IsPullback (fst P P).left (snd P P).left P.hom P.hom := isPullback_overTensor P P
  have hW_snd_lft : LocallyOfFiniteType (snd P P).left :=
    MorphismProperty.of_isPullback hpbW (inferInstance : LocallyOfFiniteType P.hom)
  have hW_snd_qc : QuasiCompact (snd P P).left :=
    MorphismProperty.of_isPullback hpbW (inferInstance : QuasiCompact P.hom)
  have hWlft : LocallyOfFiniteType (P ⊗ P).hom := by
    have hw : (P ⊗ P).hom = (snd P P).left ≫ P.hom := (Over.w (snd P P)).symm
    rw [hw]; infer_instance
  have hWqc : QuasiCompact (P ⊗ P).hom := by
    have hw : (P ⊗ P).hom = (snd P P).left ≫ P.hom := (Over.w (snd P P)).symm
    rw [hw]; infer_instance
  have hWlocNoeth : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (P ⊗ P).hom
  have hWcomp : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (P ⊗ P).hom
  have hWNoeth : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  have hWqs : QuasiSeparatedSpace W := inferInstance
  have hpbV : IsPullback (fst G P).left (snd G P).left G.hom P.hom := isPullback_overTensor G P
  have hV_snd_lft : LocallyOfFiniteType (snd G P).left :=
    MorphismProperty.of_isPullback hpbV (inferInstance : LocallyOfFiniteType G.hom)
  have hV_snd_qc : QuasiCompact (snd G P).left :=
    MorphismProperty.of_isPullback hpbV (inferInstance : QuasiCompact G.hom)
  have hVlft : LocallyOfFiniteType (G ⊗ P).hom := by
    have hw : (G ⊗ P).hom = (snd G P).left ≫ P.hom := (Over.w (snd G P)).symm
    rw [hw]; infer_instance
  have hVqc : QuasiCompact (G ⊗ P).hom := by
    have hw : (G ⊗ P).hom = (snd G P).left ≫ P.hom := (Over.w (snd G P)).symm
    rw [hw]; infer_instance
  have hVcomp : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (G ⊗ P).hom
  have hα_lft : LocallyOfFiniteType α := by
    have hcomp : LocallyOfFiniteType (α ≫ (P ⊗ P).hom) := by
      rw [Over.w αO]; exact hVlft
    exact Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp hcomp
  have hα_qc : QuasiCompact α := inferInstance
  -- Canonical identity section on trivQuotientObj
  let s₀ (T : Over S) : T ⟶ G ⊗ T := CartesianMonoidalCategory.lift (1 : T ⟶ G) (𝟙 T)
  have hs₀_pi (T : Over S) : s₀ T ≫ snd G T = 𝟙 T := lift_snd _ _
  have hs₀_eps (T : Over S) (p : T ⟶ P) : s₀ T ≫ (trivQuotientObj G P T p).eps = p := by
    change CartesianMonoidalCategory.lift (1 : T ⟶ G) (𝟙 T) ≫ (G ◁ p) ≫ γ[G, P] = p
    rw [lift_whiskerLeft_assoc, Category.id_comp, ← Hom.smul_def, one_smul]
  -- Step 2: Properness via Stacks 0208 (GenericDiscreteValuativeCriterion)
  have hα_proper : IsProper α := by
    apply Stacks.AlgebraicGeometry.isProper_of_genericDiscreteValuativeCriterion α
    intro v hv A hA hAK i₂ sq
    let SR : Over S := Over.mk (i₂ ≫ (P ⊗ P).hom)
    let jMap : Spec (CommRingCat.of (V.residueField v)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom A.subtype)
    let SK : Over S := Over.mk (jMap ≫ SR.hom)
    let jRK : SK ⟶ SR := Over.homMk jMap rfl
    let i₂O : SR ⟶ P ⊗ P := Over.homMk i₂ rfl
    let p₁ : SR ⟶ P := i₂O ≫ fst P P
    let p₂ : SR ⟶ P := i₂O ≫ snd P P
    let i₁O : SK ⟶ G ⊗ P := Over.homMk (V.fromSpecResidueField v) (by
      change V.fromSpecResidueField v ≫ (G ⊗ P).hom = jMap ≫ i₂ ≫ (P ⊗ P).hom
      rw [← Over.w αO, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (P ⊗ P).hom) sq.w)
    have hsqO : i₁O ≫ αO = jRK ≫ i₂O := Over.OverMorphism.ext sq.w
    let gK : SK ⟶ G := i₁O ≫ fst G P
    have hgK_snd : i₁O ≫ snd G P = jRK ≫ p₂ := by
      have := congrArg (· ≫ snd P P) hsqO
      simpa [αO, p₂, Category.assoc] using this
    have hgK_act : gK • (jRK ≫ p₂) = jRK ≫ p₁ := by
      have h1 : CartesianMonoidalCategory.lift gK (jRK ≫ p₂) = i₁O := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [gK]
        · simp [hgK_snd]
      rw [Hom.smul_def, h1]
      have := congrArg (· ≫ fst P P) hsqO
      simpa [αO, p₁, Category.assoc] using this
    let q₁R := trivQuotientObj G P SR p₁
    let q₂R := trivQuotientObj G P SR p₂
    have hs₁_comm : (jRK ≫ s₀ SR) ≫ q₁R.π = 𝟙 SK ≫ jRK := by
      change (jRK ≫ s₀ SR) ≫ snd G SR = 𝟙 SK ≫ jRK
      rw [Category.assoc, hs₀_pi, Category.comp_id, Category.id_comp]
    have hs₂_comm : (jRK ≫ s₀ SR) ≫ q₂R.π = 𝟙 SK ≫ jRK := by
      change (jRK ≫ s₀ SR) ≫ snd G SR = 𝟙 SK ≫ jRK
      rw [Category.assoc, hs₀_pi, Category.comp_id, Category.id_comp]
    let s₁' : SK ⟶ (QuotientStack.pullbackObj jRK q₁R).E :=
      pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₁_comm
    let s₂' : SK ⟶ (QuotientStack.pullbackObj jRK q₂R).E :=
      pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₂_comm
    have hs₁'_eps : s₁' ≫ (QuotientStack.pullbackObj jRK q₁R).eps = jRK ≫ p₁ := by
      have h1 : pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₁_comm ≫ pullback.fst q₁R.π jRK = jRK ≫ s₀ SR :=
        pullback.lift_fst _ _ _
      change (pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₁_comm ≫ pullback.fst q₁R.π jRK) ≫ q₁R.eps = jRK ≫ p₁
      rw [h1]
      exact (Category.assoc jRK (s₀ SR) q₁R.eps).trans (congrArg (jRK ≫ ·) (hs₀_eps SR p₁))
    have hs₂'_eps : s₂' ≫ (QuotientStack.pullbackObj jRK q₂R).eps = jRK ≫ p₂ := by
      have h1 : pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₂_comm ≫ pullback.fst q₂R.π jRK = jRK ≫ s₀ SR :=
        pullback.lift_fst _ _ _
      change (pullback.lift (jRK ≫ s₀ SR) (𝟙 SK) hs₂_comm ≫ pullback.fst q₂R.π jRK) ≫ q₂R.eps = jRK ≫ p₂
      rw [h1]
      exact (Category.assoc jRK (s₀ SR) q₂R.eps).trans (congrArg (jRK ≫ ·) (hs₀_eps SR p₂))
    have hbij : Function.Bijective (QuotientStack.pullbackHom jRK (x := q₁R) (y := q₂R)) :=
      hval A (V.residueField v) SR.hom q₁R q₂R
    let eqR := quotientHomEquivOfSections (x₁ := q₁R) (x₂ := q₂R) (s₀ SR) (hs₀_pi SR)
      (s₀ SR) (hs₀_pi SR)
    let eqK := quotientHomEquivOfSections (x₁ := QuotientStack.pullbackObj jRK q₁R)
      (x₂ := QuotientStack.pullbackObj jRK q₂R)
      s₁' (pullback.lift_snd _ _ _) s₂' (pullback.lift_snd _ _ _)
    let φK : QuotientStack.pullbackObj jRK q₁R ⟶ QuotientStack.pullbackObj jRK q₂R :=
      eqK.symm ⟨gK, by rw [hs₂'_eps, hs₁'_eps]; exact hgK_act⟩
    have hexU : ∃! gR : { g : SR ⟶ G // g • p₂ = p₁ }, jRK ≫ gR.1 = gK := by
      obtain ⟨φR, hφR⟩ := hbij.2 φK
      refine ⟨⟨(eqR φR).1, by
        have h1 := (eqR φR).2
        change (eqR φR).1 • (s₀ SR ≫ (trivQuotientObj G P SR p₂).eps) =
          s₀ SR ≫ (trivQuotientObj G P SR p₁).eps at h1
        rw [hs₀_eps SR p₁, hs₀_eps SR p₂] at h1
        exact h1⟩, ?_, ?_⟩
      · dsimp only
        have hnat := quotientHomEquivOfSections_pullback (x₁ := q₁R) (x₂ := q₂R)
          (s₀ SR) (hs₀_pi SR) (s₀ SR) (hs₀_pi SR) jRK φR
        have h1 : (eqK (QuotientStack.pullbackHom jRK φR)).1 = jRK ≫ (eqR φR).1 := hnat
        rw [← h1, hφR]
        exact congrArg Subtype.val (eqK.apply_symm_apply _)
      · rintro ⟨gR', hgR'⟩ hgR'_eq
        let φR' : q₁R ⟶ q₂R := eqR.symm ⟨gR', by
          change gR' • (s₀ SR ≫ (trivQuotientObj G P SR p₂).eps) =
            s₀ SR ≫ (trivQuotientObj G P SR p₁).eps
          rw [hs₀_eps SR p₁, hs₀_eps SR p₂]
          exact hgR'⟩
        have hnat' := quotientHomEquivOfSections_pullback (x₁ := q₁R) (x₂ := q₂R)
          (s₀ SR) (hs₀_pi SR) (s₀ SR) (hs₀_pi SR) jRK φR'
        have h1 : (eqK (QuotientStack.pullbackHom jRK φR')).1 = jRK ≫ (eqR φR').1 := hnat'
        have h2 : eqK (QuotientStack.pullbackHom jRK φR') = eqK φK := by
          apply Subtype.ext
          rw [h1]
          have h3 : (eqR φR').1 = gR' := congrArg Subtype.val (eqR.apply_symm_apply _)
          have h4 : (eqK φK).1 = gK := congrArg Subtype.val (eqK.apply_symm_apply _)
          rw [h3, h4, hgR'_eq]
        have hφ_eq : φR' = φR := hbij.1 ((eqK.injective h2).trans hφR.symm)
        apply Subtype.ext
        dsimp only
        have h3 : (eqR φR').1 = gR' := congrArg Subtype.val (eqR.apply_symm_apply _)
        rw [← h3, hφ_eq]
    obtain ⟨⟨gR, hgR⟩, hgR_rest, hgR_uniq⟩ := hexU
    let liftO : SR ⟶ G ⊗ P := CartesianMonoidalCategory.lift gR p₂
    have hlift_right : liftO ≫ αO = i₂O := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Hom.smul_def, hgR]
      · simp [αO, liftO, p₂]
    have hlift_left : jRK ≫ liftO = i₁O := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hgR_rest]
      · rw [Category.assoc, lift_snd, hgK_snd]
    refine ⟨⟨⟨liftO.left, congrArg CommaMorphism.left hlift_left,
      congrArg CommaMorphism.left hlift_right⟩⟩, ⟨fun L₁ L₂ => ?_⟩⟩
    have hL_eq : ∀ L : sq.LiftStruct, L.l = liftO.left := fun L => by
      let LO : SR ⟶ G ⊗ P := Over.homMk L.l (by
        change L.l ≫ (G ⊗ P).hom = i₂ ≫ (P ⊗ P).hom
        rw [← Over.w αO, ← Category.assoc, L.fac_right])
      have hLO_right : LO ≫ αO = i₂O := Over.OverMorphism.ext L.fac_right
      have hLO_left : jRK ≫ LO = i₁O := Over.OverMorphism.ext L.fac_left
      have hLO_snd : LO ≫ snd G P = p₂ := by
        have := congrArg (· ≫ snd P P) hLO_right
        simpa [αO, p₂, Category.assoc] using this
      have hLO_act : (LO ≫ fst G P) • p₂ = p₁ := by
        have h1 : CartesianMonoidalCategory.lift (LO ≫ fst G P) p₂ = LO := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [hLO_snd]
        rw [Hom.smul_def, h1]
        have := congrArg (· ≫ fst P P) hLO_right
        simpa [αO, p₁, Category.assoc] using this
      have hLO_rest : jRK ≫ (LO ≫ fst G P) = gK := by
        rw [← Category.assoc, hLO_left]
      have hg_eq : LO ≫ fst G P = gR :=
        congrArg Subtype.val (hgR_uniq ⟨LO ≫ fst G P, hLO_act⟩ hLO_rest)
      have hLO_eq : LO = liftO := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, hg_eq]
        · rw [lift_snd, hLO_snd]
      exact congrArg CommaMorphism.left hLO_eq
    cases L₁ with | mk l₁ fl₁ fr₁ =>
    cases L₂ with | mk l₂ fl₂ fr₂ =>
    congr 1
    exact (hL_eq ⟨l₁, fl₁, fr₁⟩).trans (hL_eq ⟨l₂, fl₂, fr₂⟩).symm
  -- Step 3: Finite fibers via finite_of_finite_algClosed_sections -> IsFinite α
  rw [Stacks.AlgebraicGeometry.isFinite_iff_isProper_and_forall_finite_preimage_singleton]
  refine ⟨hα_proper, fun w => ?_⟩
  let κ := W.residueField w
  let Kbar := AlgebraicClosure κ
  let fK : Spec (CommRingCat.of Kbar) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Kbar)) ≫ W.fromSpecResidueField w
  let Z : Scheme.{u} := pullback α fK
  let pZ : Z ⟶ Spec (CommRingCat.of Kbar) := pullback.snd α fK
  have : IsProper pZ := inferInstance
  have hsecFin : Finite { s : Spec (CommRingCat.of Kbar) ⟶ Z // s ≫ pZ = 𝟙 _ } := by
    let SK : Over S := Over.mk (fK ≫ (P ⊗ P).hom)
    let fO : SK ⟶ P ⊗ P := Over.homMk fK rfl
    let p₁ : SK ⟶ P := fO ≫ fst P P
    let p₂ : SK ⟶ P := fO ≫ snd P P
    let q₁K := trivQuotientObj G P SK p₁
    let q₂K := trivQuotientObj G P SK p₂
    have hqFin : Finite (q₁K ⟶ q₂K) := hfinHom Kbar SK.hom q₁K q₂K
    let eqK := quotientHomEquivOfSections (x₁ := q₁K) (x₂ := q₂K) (s₀ SK) (hs₀_pi SK)
      (s₀ SK) (hs₀_pi SK)
    have hgFin : Finite { g : SK ⟶ G // g • p₂ = p₁ } := by
      have h1 : Finite { g : SK ⟶ G // g • (s₀ SK ≫ q₂K.eps) = s₀ SK ≫ q₁K.eps } :=
        Finite.of_equiv (q₁K ⟶ q₂K) eqK
      have he1 : s₀ SK ≫ q₁K.eps = p₁ := hs₀_eps SK p₁
      have he2 : s₀ SK ≫ q₂K.eps = p₂ := hs₀_eps SK p₂
      rw [he1, he2] at h1
      exact h1
    let toG : { s : Spec (CommRingCat.of Kbar) ⟶ Z // s ≫ pZ = 𝟙 _ } →
        { g : SK ⟶ G // g • p₂ = p₁ } := fun ⟨s, hs⟩ =>
      let mO : SK ⟶ G ⊗ P := Over.homMk (s ≫ pullback.fst α fK) (by
        change (s ≫ pullback.fst α fK) ≫ (G ⊗ P).hom = fK ≫ (P ⊗ P).hom
        rw [← Over.w αO, Category.assoc, ← Category.assoc (pullback.fst α fK),
          pullback.condition, ← Category.assoc, ← Category.assoc,
          show s ≫ pullback.snd α fK = 𝟙 _ from hs, Category.id_comp])
      have hmO : mO ≫ αO = fO := Over.OverMorphism.ext (by
        change (s ≫ pullback.fst α fK) ≫ α = fK
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          show s ≫ pullback.snd α fK = 𝟙 _ from hs, Category.id_comp])
      have hmSnd : mO ≫ snd G P = p₂ := by
        have := congrArg (· ≫ snd P P) hmO
        simpa [αO, p₂, Category.assoc] using this
      ⟨mO ≫ fst G P, by
        have h1 : CartesianMonoidalCategory.lift (mO ≫ fst G P) p₂ = mO := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [hmSnd]
        rw [Hom.smul_def, h1]
        have := congrArg (· ≫ fst P P) hmO
        simpa [αO, p₁, Category.assoc] using this⟩
    refine Finite.of_injective toG fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq => ?_
    apply Subtype.ext
    apply pullback.hom_ext
    · have hg : (toG ⟨s₁, hs₁⟩).1 = (toG ⟨s₂, hs₂⟩).1 := congrArg Subtype.val heq
      let m₁ : SK ⟶ G ⊗ P := Over.homMk (s₁ ≫ pullback.fst α fK) (by
        change (s₁ ≫ pullback.fst α fK) ≫ (G ⊗ P).hom = fK ≫ (P ⊗ P).hom
        rw [← Over.w αO, Category.assoc, ← Category.assoc (pullback.fst α fK),
          pullback.condition, ← Category.assoc, ← Category.assoc,
          show s₁ ≫ pullback.snd α fK = 𝟙 _ from hs₁, Category.id_comp])
      let m₂ : SK ⟶ G ⊗ P := Over.homMk (s₂ ≫ pullback.fst α fK) (by
        change (s₂ ≫ pullback.fst α fK) ≫ (G ⊗ P).hom = fK ≫ (P ⊗ P).hom
        rw [← Over.w αO, Category.assoc, ← Category.assoc (pullback.fst α fK),
          pullback.condition, ← Category.assoc, ← Category.assoc,
          show s₂ ≫ pullback.snd α fK = 𝟙 _ from hs₂, Category.id_comp])
      have hm₁ : m₁ ≫ αO = fO := Over.OverMorphism.ext (by
        change (s₁ ≫ pullback.fst α fK) ≫ α = fK
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          show s₁ ≫ pullback.snd α fK = 𝟙 _ from hs₁, Category.id_comp])
      have hm₂ : m₂ ≫ αO = fO := Over.OverMorphism.ext (by
        change (s₂ ≫ pullback.fst α fK) ≫ α = fK
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          show s₂ ≫ pullback.snd α fK = 𝟙 _ from hs₂, Category.id_comp])
      have hm_eq : m₁ = m₂ := by
        apply CartesianMonoidalCategory.hom_ext
        · exact hg
        · have h1 := congrArg (· ≫ snd P P) hm₁
          have h2 := congrArg (· ≫ snd P P) hm₂
          simpa [αO, Category.assoc] using h1.trans h2.symm
      exact congrArg CommaMorphism.left hm_eq
    · exact hs₁.trans hs₂.symm
  have hZfin : Finite Z := finite_of_finite_algClosed_sections pZ hsecFin
  have hrange : Set.range fK = {w} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (W.fromSpecResidueField w) ((Spec.map (CommRingCat.ofHom (algebraMap κ Kbar))) z) = w
      exact W.fromSpecResidueField_apply w _
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hne : Nonempty (Spec (CommRingCat.of Kbar)) := inferInstance
      obtain ⟨z⟩ := hne
      exact ⟨z, W.fromSpecResidueField_apply w _⟩
  have hpre : α ⁻¹' {w} = Set.range (pullback.fst α fK) := by
    rw [← hrange, Scheme.Pullback.range_fst]
  rw [hpre]
  exact Set.finite_range _

theorem overOver_isSheaf {S : Scheme.{u}} (U : Over S)
    (P_hom : (Over U)ᵒᵖ ⥤ Type u)
    (hP_sheaf : Presheaf.IsSheaf ((Scheme.fppfTopology.over S).over U) P_hom) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) ((Over.iteratedSliceBackward U).op ⋙ P_hom) := by
  let eqOver := (Over.iteratedSliceEquiv U).symm
  let toOverU := eqOver.functor
  let fromOverU := eqOver.inverse
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR
  have hR' : Sieve.functorPushforward toOverU R ∈
      ((Scheme.fppfTopology.over S).over U) (toOverU.obj T) := by
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff]
    rw [GrothendieckTopology.mem_over_iff] at hR
    have heq : Sieve.overEquiv (toOverU.obj T).left
        (Sieve.overEquiv (toOverU.obj T) (Sieve.functorPushforward toOverU R)) =
        Sieve.overEquiv T R := by
      apply Sieve.arrows_ext
      change ((R.arrows.functorPushforward toOverU).functorPushforward (Over.forget U)).functorPushforward
          (Over.forget S) = R.arrows.functorPushforward (Over.forget U.left)
      rw [← Presieve.functorPushforward_comp, ← Presieve.functorPushforward_comp]
      rfl
    rwa [heq]
  have hsheafT := (isSheaf_iff_isSheaf_of_type _ _).mp hP_sheaf
    (Sieve.functorPushforward toOverU R) hR'
  intro x hx
  let x' : Presieve.FamilyOfElements P_hom (Sieve.functorPushforward toOverU R).arrows :=
    fun {Y} g hg =>
      P_hom.map (eqOver.counitIso.inv.app Y).op
        (x (eqOver.inverse.map g ≫ eqOver.unitIso.inv.app T) (by
          obtain ⟨Z, k, h, hk, hfac⟩ := hg
          have hcomp : eqOver.inverse.map g ≫ eqOver.unitIso.inv.app T =
              (eqOver.inverse.map h ≫ eqOver.unitIso.inv.app Z) ≫ k := by
            have := congrArg eqOver.inverse.map hfac
            simp only [Functor.map_comp] at this
            rw [this, Category.assoc, Category.assoc]
            exact congrArg (eqOver.inverse.map h ≫ ·) (eqOver.unitIso.inv.naturality k)
          rw [hcomp]
          exact R.downward_closed hk _))
  have hx' : x'.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    dsimp only [x']
    change (P_hom.map (eqOver.counitIso.inv.app Y₁).op ≫ P_hom.map g₁.op) _ =
      (P_hom.map (eqOver.counitIso.inv.app Y₂).op ≫ P_hom.map g₂.op) _
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    have hg₁ : g₁ ≫ eqOver.counitIso.inv.app Y₁ =
        eqOver.counitIso.inv.app Z ≫ toOverU.map (fromOverU.map g₁) :=
      eqOver.counitIso.inv.naturality g₁
    have hg₂ : g₂ ≫ eqOver.counitIso.inv.app Y₂ =
        eqOver.counitIso.inv.app Z ≫ toOverU.map (fromOverU.map g₂) :=
      eqOver.counitIso.inv.naturality g₂
    rw [hg₁, hg₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    dsimp only [types_comp_apply]
    have hw : fromOverU.map g₁ ≫ (fromOverU.map f₁ ≫ eqOver.unitIso.inv.app T) =
        fromOverU.map g₂ ≫ (fromOverU.map f₂ ≫ eqOver.unitIso.inv.app T) := by
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, w]
    exact congrArg (P_hom.map (eqOver.counitIso.inv.app Z).op)
      (hx (fromOverU.map g₁) (fromOverU.map g₂) _ _ hw)
  obtain ⟨t, ht_amalg, ht_uniq⟩ := hsheafT x' hx'
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    have h1 := ht_amalg (toOverU.map f) ⟨Y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩
    dsimp only [x'] at h1
    have hcomm : eqOver.unitIso.hom.app Y ≫ eqOver.inverse.map (toOverU.map f) ≫
        eqOver.unitIso.inv.app T = f := by
      apply Over.OverMorphism.ext
      change 𝟙 Y.left ≫ f.left ≫ 𝟙 T.left = f.left
      rw [Category.id_comp, Category.comp_id]
    have hc : eqOver.counitIso.inv.app (toOverU.obj Y) = toOverU.map (eqOver.unitIso.hom.app Y) := by
      apply Over.OverMorphism.ext; apply Over.OverMorphism.ext; rfl
    rw [hc] at h1
    have hf₁ : R (eqOver.inverse.map (toOverU.map f) ≫ eqOver.unitIso.inv.app T) := by
      have hEq : eqOver.inverse.map (toOverU.map f) ≫ eqOver.unitIso.inv.app T =
          eqOver.unitIso.inv.app Y ≫ f := by
        apply Over.OverMorphism.ext
        change f.left ≫ 𝟙 T.left = 𝟙 Y.left ≫ f.left
        rw [Category.comp_id, Category.id_comp]
      rw [hEq]
      exact R.downward_closed hf _
    have h2 := hx (eqOver.unitIso.hom.app Y) (𝟙 Y) hf₁ hf (by rw [hcomm]; exact (Category.id_comp f).symm)
    change P_hom.map (toOverU.map f).op t = x f hf
    rw [h1]
    change ((Over.iteratedSliceBackward U).op ⋙ P_hom).map (eqOver.unitIso.hom.app Y).op _ = x f hf
    have hid : ((Over.iteratedSliceBackward U).op ⋙ P_hom).map (𝟙 Y).op = 𝟙 _ :=
      ((Over.iteratedSliceBackward U).op ⋙ P_hom).map_id (op Y)
    rw [h2, hid]
    rfl
  · intro s hs
    apply ht_uniq
    intro Y g hg
    dsimp only [x']
    have hcomp : eqOver.counitIso.inv.app Y ≫ toOverU.map (fromOverU.map g ≫ eqOver.unitIso.inv.app T) = g := by
      rw [Functor.map_comp, ← Category.assoc]
      have hn : eqOver.counitIso.inv.app Y ≫ toOverU.map (fromOverU.map g) =
          g ≫ eqOver.counitIso.inv.app (toOverU.obj T) :=
        (eqOver.counitIso.inv.naturality g).symm
      rw [hn, Category.assoc]
      have hid : eqOver.counitIso.inv.app (toOverU.obj T) ≫ toOverU.map (eqOver.unitIso.inv.app T) =
          𝟙 (toOverU.obj T) := by
        apply Over.OverMorphism.ext; apply Over.OverMorphism.ext
        change 𝟙 T.left ≫ 𝟙 T.left = 𝟙 T.left; exact Category.id_comp _
      rw [hid, Category.comp_id]
    have h1 := hs (fromOverU.map g ≫ eqOver.unitIso.inv.app T) (by
      obtain ⟨Z, k, h, hk, hfac⟩ := hg
      have hcomp2 : fromOverU.map g ≫ eqOver.unitIso.inv.app T =
          (fromOverU.map h ≫ eqOver.unitIso.inv.app Z) ≫ k := by
        have := congrArg fromOverU.map hfac
        simp only [Functor.map_comp] at this
        rw [this, Category.assoc, Category.assoc]
        exact congrArg (fromOverU.map h ≫ ·) (eqOver.unitIso.inv.naturality k)
      rw [hcomp2]; exact R.downward_closed hk _)
    change P_hom.map g.op s =
      P_hom.map (eqOver.counitIso.inv.app Y).op (x (fromOverU.map g ≫ eqOver.unitIso.inv.app T) _)
    rw [← h1]
    change P_hom.map g.op s =
      (P_hom.map (toOverU.map (fromOverU.map g ≫ eqOver.unitIso.inv.app T)).op ≫
        P_hom.map (eqOver.counitIso.inv.app Y).op) s
    rw [← Functor.map_comp, ← op_comp, hcomp]

private def actionDiagPullbackHomEquiv
    {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    (V_U : Over S) (p₁ p₂ : V_U ⟶ P) (T : Over V_U.left) :
    (T ⟶ Over.mk (pullback.snd (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left
      (CartesianMonoidalCategory.lift p₁ p₂).left)) ≃
    { g : Over.mk (T.hom ≫ V_U.hom) ⟶ G //
      g • ((Over.homMk T.hom rfl : Over.mk (T.hom ≫ V_U.hom) ⟶ V_U) ≫ p₂) =
        (Over.homMk T.hom rfl : Over.mk (T.hom ≫ V_U.hom) ⟶ V_U) ≫ p₁ } :=
  let αO : G ⊗ P ⟶ P ⊗ P := CartesianMonoidalCategory.lift γ[G, P] (snd G P)
  let α : (G ⊗ P).left ⟶ (P ⊗ P).left := αO.left
  let b : V_U ⟶ P ⊗ P := CartesianMonoidalCategory.lift p₁ p₂
  let sT : Over S := Over.mk (T.hom ≫ V_U.hom)
  let rT : sT ⟶ V_U := Over.homMk T.hom rfl
  { toFun := fun a =>
      have ha_snd : a.left ≫ pullback.snd α b.left = T.hom := Over.w a
      let mO : sT ⟶ G ⊗ P := Over.homMk (a.left ≫ pullback.fst α b.left) (by
        change (a.left ≫ pullback.fst α b.left) ≫ (G ⊗ P).hom = T.hom ≫ V_U.hom
        rw [← Over.w αO]
        change (a.left ≫ pullback.fst α b.left) ≫ α ≫ (P ⊗ P).hom = _
        rw [Category.assoc, ← Category.assoc (pullback.fst α b.left), pullback.condition,
          ← Category.assoc, ← Category.assoc, ha_snd, Category.assoc, Over.w b])
      have hmO : mO ≫ αO = rT ≫ b := Over.OverMorphism.ext (by
        change (a.left ≫ pullback.fst α b.left) ≫ α = T.hom ≫ b.left
        rw [Category.assoc, pullback.condition, ← Category.assoc, ha_snd])
      have hmSnd : mO ≫ snd G P = rT ≫ p₂ := by
        have := congrArg (· ≫ snd P P) hmO
        simpa [αO, b, Category.assoc] using this
      ⟨mO ≫ fst G P, by
        have h1 : CartesianMonoidalCategory.lift (mO ≫ fst G P) (rT ≫ p₂) = mO := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [hmSnd]
        rw [Hom.smul_def, h1]
        have := congrArg (· ≫ fst P P) hmO
        simpa [αO, b, Category.assoc] using this⟩
    invFun := fun ⟨g, hg⟩ =>
      let mO : sT ⟶ G ⊗ P := CartesianMonoidalCategory.lift g (rT ≫ p₂)
      have hmO : mO ≫ αO = rT ≫ b := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, ← Hom.smul_def, hg, Category.assoc, lift_fst]
        · simp [αO, b, mO]
      Over.homMk (pullback.lift mO.left T.hom (congrArg CommaMorphism.left hmO))
        (pullback.lift_snd _ _ _)
    left_inv := fun a => by
      have ha_snd : a.left ≫ pullback.snd α b.left = T.hom := Over.w a
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        let mO : sT ⟶ G ⊗ P := Over.homMk (a.left ≫ pullback.fst α b.left) (by
          change (a.left ≫ pullback.fst α b.left) ≫ (G ⊗ P).hom = T.hom ≫ V_U.hom
          rw [← Over.w αO]
          change (a.left ≫ pullback.fst α b.left) ≫ α ≫ (P ⊗ P).hom = _
          rw [Category.assoc, ← Category.assoc (pullback.fst α b.left), pullback.condition,
            ← Category.assoc, ← Category.assoc, ha_snd, Category.assoc, Over.w b])
        have hmO : mO ≫ αO = rT ≫ b := Over.OverMorphism.ext (by
          change (a.left ≫ pullback.fst α b.left) ≫ α = T.hom ≫ b.left
          rw [Category.assoc, pullback.condition, ← Category.assoc, ha_snd])
        have hmSnd : mO ≫ snd G P = rT ≫ p₂ := by
          have := congrArg (· ≫ snd P P) hmO
          simpa [αO, b, Category.assoc] using this
        have h1 : CartesianMonoidalCategory.lift (mO ≫ fst G P) (rT ≫ p₂) = mO := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [hmSnd]
        exact congrArg CommaMorphism.left h1
      · exact (pullback.lift_snd _ _ _).trans ha_snd.symm
    right_inv := fun ⟨g, hg⟩ => by
      apply Subtype.ext
      apply Over.OverMorphism.ext
      exact (congrArg (· ≫ (fst G P).left) (pullback.lift_fst _ _ _)).trans
        (congrArg CommaMorphism.left (lift_fst g (rT ≫ p₂))) }

private theorem quotientSlice_pullHom_action
    {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    (U : Over S) (q₁ q₂ : QuotientStackObj G P U)
    {T₁ T₂ : Over S} (h₁ : T₁ ⟶ U) (fS : T₂ ⟶ T₁) (h₂ : T₂ ⟶ U) (hc : fS ≫ h₁ = h₂)
    (sec₁ : T₁ ⟶ (QuotientStack.pullbackObj h₁ q₁).E)
    (hsec₁_pi : sec₁ ≫ (QuotientStack.pullbackObj h₁ q₁).π = 𝟙 T₁)
    (sec₂ : T₁ ⟶ (QuotientStack.pullbackObj h₁ q₂).E)
    (hsec₂_pi : sec₂ ≫ (QuotientStack.pullbackObj h₁ q₂).π = 𝟙 T₁)
    (t₁ : T₂ ⟶ (QuotientStack.pullbackObj h₂ q₁).E)
    (ht₁_fst : t₁ ≫ pullback.fst q₁.π h₂ = fS ≫ sec₁ ≫ pullback.fst q₁.π h₁)
    (ht₁_snd : t₁ ≫ pullback.snd q₁.π h₂ = 𝟙 T₂)
    (t₂ : T₂ ⟶ (QuotientStack.pullbackObj h₂ q₂).E)
    (ht₂_fst : t₂ ≫ pullback.fst q₂.π h₂ = fS ≫ sec₂ ≫ pullback.fst q₂.π h₁)
    (ht₂_snd : t₂ ≫ pullback.snd q₂.π h₂ = 𝟙 T₂)
    (φ : QuotientStack.pullbackObj h₁ q₁ ⟶ QuotientStack.pullbackObj h₁ q₂)
    (g₁ : T₁ ⟶ G)
    (hg₁ : (quotientHomEquivOfSections sec₁ hsec₁_pi sec₂ hsec₂_pi φ).1 = g₁) :
    (fS ≫ g₁) • t₂ =
      t₁ ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := quotientSlice G P) φ fS h₂ h₂ hc hc).u := by
  subst hc
  have hpb_nat := quotientHomEquivOfSections_pullback sec₁ hsec₁_pi sec₂ hsec₂_pi fS φ
  let s₁' : T₂ ⟶ (QuotientStack.pullbackObj fS (QuotientStack.pullbackObj h₁ q₁)).E :=
    pullback.lift (fS ≫ sec₁) (𝟙 T₂) (by rw [Category.assoc, hsec₁_pi, Category.comp_id, Category.id_comp])
  let s₂' : T₂ ⟶ (QuotientStack.pullbackObj fS (QuotientStack.pullbackObj h₁ q₂)).E :=
    pullback.lift (fS ≫ sec₂) (𝟙 T₂) (by rw [Category.assoc, hsec₂_pi, Category.comp_id, Category.id_comp])
  have hact' : (fS ≫ g₁) • s₂' = s₁' ≫ (QuotientStack.pullbackHom fS φ).u := by
    rw [← hg₁]
    exact (quotientHomEquivOfSections_spec
      s₁' (pullback.lift_snd _ _ _) s₂' (pullback.lift_snd _ _ _)
      (QuotientStack.pullbackHom fS φ) _).mp hpb_nat
  have hcomp_s₁ : t₁ ≫ (QuotientStack.pullbackCompIsoApp fS h₁ q₁).hom.u = s₁' := by
    let t₁' : T₂ ⟶ pullback q₁.π (fS ≫ h₁) := t₁
    let u₁ : T₂ ⟶ pullback (pullback.snd q₁.π h₁) fS := s₁'
    have ht₁'_fst : t₁' ≫ pullback.fst q₁.π (fS ≫ h₁) = fS ≫ sec₁ ≫ pullback.fst q₁.π h₁ := ht₁_fst
    have ht₁'_snd : t₁' ≫ pullback.snd q₁.π (fS ≫ h₁) = 𝟙 T₂ := ht₁_snd
    have hu₁_fst : u₁ ≫ pullback.fst (pullback.snd q₁.π h₁) fS = fS ≫ sec₁ :=
      pullback.lift_fst _ _ _
    have hs₁_pi : sec₁ ≫ pullback.snd q₁.π h₁ = 𝟙 T₁ := hsec₁_pi
    change t₁' ≫ (pullbackLeftPullbackSndIso q₁.π h₁ fS).inv = u₁
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc t₁', pullbackLeftPullbackSndIso_inv_fst,
          ht₁'_fst, hu₁_fst]
        exact (Category.assoc fS sec₁ (pullback.fst q₁.π h₁)).symm
      · rw [Category.assoc, Category.assoc t₁', pullbackLeftPullbackSndIso_inv_fst_snd,
          ← Category.assoc t₁', ht₁'_snd, Category.id_comp, hu₁_fst]
        exact (Category.comp_id fS).symm.trans
          ((congrArg (fS ≫ ·) hs₁_pi.symm).trans
            (Category.assoc fS sec₁ (pullback.snd q₁.π h₁)).symm)
    · rw [Category.assoc t₁', pullbackLeftPullbackSndIso_inv_snd_snd, ht₁'_snd]
      exact (pullback.lift_snd _ _ _).symm
  have hcomp_s₂ : s₂' ≫ (QuotientStack.pullbackCompIsoApp fS h₁ q₂).inv.u = t₂ := by
    let t₂' : T₂ ⟶ pullback q₂.π (fS ≫ h₁) := t₂
    let u₂ : T₂ ⟶ pullback (pullback.snd q₂.π h₁) fS := s₂'
    have ht₂'_fst : t₂' ≫ pullback.fst q₂.π (fS ≫ h₁) = fS ≫ sec₂ ≫ pullback.fst q₂.π h₁ := ht₂_fst
    have ht₂'_snd : t₂' ≫ pullback.snd q₂.π (fS ≫ h₁) = 𝟙 T₂ := ht₂_snd
    have hu₂_fst : u₂ ≫ pullback.fst (pullback.snd q₂.π h₁) fS = fS ≫ sec₂ :=
      pullback.lift_fst _ _ _
    change u₂ ≫ (pullbackLeftPullbackSndIso q₂.π h₁ fS).hom = t₂'
    apply pullback.hom_ext
    · rw [Category.assoc u₂, pullbackLeftPullbackSndIso_hom_fst, ht₂'_fst,
        ← Category.assoc u₂, hu₂_fst]
      exact Category.assoc fS sec₂ (pullback.fst q₂.π h₁)
    · rw [Category.assoc u₂, pullbackLeftPullbackSndIso_hom_snd, ht₂'_snd]
      exact pullback.lift_snd _ _ _
  have hmap_eq : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
        φ fS (fS ≫ h₁) (fS ≫ h₁) rfl rfl =
      (QuotientStack.pullbackCompIsoApp fS h₁ q₁).hom ≫
      QuotientStack.pullbackHom fS φ ≫
      (QuotientStack.pullbackCompIsoApp fS h₁ q₂).inv := by
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    have hmc : (quotientSlice G P).mapComp' h₁.op.toLoc fS.op.toLoc (fS ≫ h₁).op.toLoc rfl =
        (quotientSlice G P).mapComp h₁.op.toLoc fS.op.toLoc :=
      Pseudofunctor.mapComp'_eq_mapComp (quotientSlice G P) h₁.op.toLoc fS.op.toLoc
    rw [hmc]
    rfl
  have hmap_u := congrArg QuotientStackHom.u hmap_eq
  rw [hmap_u]
  change (fS ≫ g₁) • t₂ =
    t₁ ≫ (QuotientStack.pullbackCompIsoApp fS h₁ q₁).hom.u ≫
      (QuotientStack.pullbackHom fS φ).u ≫
      (QuotientStack.pullbackCompIsoApp fS h₁ q₂).inv.u
  rw [← Category.assoc t₁, hcomp_s₁, ← Category.assoc s₁', ← hact',
    IsModHom.map_smul, hcomp_s₂]

theorem quotientSlice_presheafHom_localRep
    {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    (U : Over S) (q₁ q₂ : QuotientStackObj G P U)
    (V_U : Over S) (σ₁ : V_U ⟶ q₁.E) (σ₂ : V_U ⟶ q₂.E) (p : V_U ⟶ U)
    (hσ₁ : σ₁ ≫ q₁.π = p) (hσ₂ : σ₂ ≫ q₂.π = p) :
    Nonempty (((Over.map p.left).op ⋙ (Over.iteratedSliceBackward U).op ⋙
        (quotientSlice G P).presheafHom q₁ q₂).RepresentableBy
      (Over.mk (pullback.snd (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left
        (CartesianMonoidalCategory.lift (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps)).left))) := by
  let αO : G ⊗ P ⟶ P ⊗ P := CartesianMonoidalCategory.lift γ[G, P] (snd G P)
  let α : (G ⊗ P).left ⟶ (P ⊗ P).left := αO.left
  let b : V_U ⟶ P ⊗ P := CartesianMonoidalCategory.lift (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps)
  let E_V_over : Over V_U.left := Over.mk (pullback.snd α b.left)
  let toOverU := Over.iteratedSliceBackward U
  let P_hom : (Over U)ᵒᵖ ⥤ Type u := (quotientSlice G P).presheafHom q₁ q₂
  let F_obj : (Over U.left)ᵒᵖ ⥤ Type u := toOverU.op ⋙ P_hom
  let sT (T : Over V_U.left) : Over S := ((Over.map p.left ⋙ toOverU).obj T).left
  let isoST (T : Over V_U.left) : sT T ≅ Over.mk (T.hom ≫ V_U.hom) :=
    Over.isoMk (Iso.refl T.left) (by
      change 𝟙 T.left ≫ T.hom ≫ V_U.hom = (T.hom ≫ p.left) ≫ U.hom
      rw [Category.id_comp, Category.assoc, Over.w p])
  let rT (T : Over V_U.left) : sT T ⟶ V_U :=
    (isoST T).hom ≫ (Over.homMk T.hom rfl : Over.mk (T.hom ≫ V_U.hom) ⟶ V_U)
  have hrTp (T : Over V_U.left) : rT T ≫ p = ((Over.map p.left ⋙ toOverU).obj T).hom := by
    apply Over.OverMorphism.ext
    change (𝟙 T.left ≫ T.hom) ≫ p.left = T.hom ≫ p.left
    rw [Category.id_comp]
  let sec₁ (T : Over V_U.left) :
      sT T ⟶ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₁).E :=
    pullback.lift (rT T ≫ σ₁) (𝟙 (sT T)) (by rw [Category.assoc, hσ₁, hrTp, Category.id_comp])
  let sec₂ (T : Over V_U.left) :
      sT T ⟶ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₂).E :=
    pullback.lift (rT T ≫ σ₂) (𝟙 (sT T)) (by rw [Category.assoc, hσ₂, hrTp, Category.id_comp])
  have hsec₁_eps (T : Over V_U.left) :
      sec₁ T ≫ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₁).eps =
      rT T ≫ σ₁ ≫ q₁.eps := by
    dsimp only [sec₁, QuotientStack.pullbackObj]
    rw [pullback.lift_fst_assoc, Category.assoc]
  have hsec₂_eps (T : Over V_U.left) :
      sec₂ T ≫ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₂).eps =
      rT T ≫ σ₂ ≫ q₂.eps := by
    dsimp only [sec₂, QuotientStack.pullbackObj]
    rw [pullback.lift_fst_assoc, Category.assoc]
  let homToG (T : Over V_U.left) :
      (T ⟶ E_V_over) ≃ { g : sT T ⟶ G // g • (rT T ≫ σ₂ ≫ q₂.eps) = rT T ≫ σ₁ ≫ q₁.eps } :=
    (actionDiagPullbackHomEquiv G P V_U (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps) T).trans
      { toFun := fun ⟨g, hg⟩ => ⟨(isoST T).hom ≫ g, by
          change ((isoST T).hom ≫ g) • ((isoST T).hom ≫ _ ≫ σ₂ ≫ q₂.eps) =
            (isoST T).hom ≫ _ ≫ σ₁ ≫ q₁.eps
          rw [← ModObj.comp_smul, hg]⟩
        invFun := fun ⟨g, hg⟩ => ⟨(isoST T).inv ≫ g, by
          have h1 : (isoST T).inv ≫ rT T = Over.homMk T.hom rfl := Iso.inv_hom_id_assoc _ _
          have h := congrArg ((isoST T).inv ≫ ·) hg
          rw [ModObj.comp_smul, ← Category.assoc (isoST T).inv, h1] at h
          exact h⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (Iso.inv_hom_id_assoc _ _)
        right_inv := fun ⟨g, _⟩ => Subtype.ext (Iso.hom_inv_id_assoc _ _) }
  let subEq (T : Over V_U.left) :
      { g : sT T ⟶ G // g • (rT T ≫ σ₂ ≫ q₂.eps) = rT T ≫ σ₁ ≫ q₁.eps } ≃
      { g : sT T ⟶ G //
        g • (sec₂ T ≫ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₂).eps) =
          sec₁ T ≫ (QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T).hom q₁).eps } :=
    Equiv.subtypeEquivRight fun g => by rw [hsec₁_eps T, hsec₂_eps T]
  let eqSec (T : Over V_U.left) :=
    quotientHomEquivOfSections (sec₁ T) (pullback.lift_snd _ _ _)
      (sec₂ T) (pullback.lift_snd _ _ _)
  let homEquivT (T : Over V_U.left) :
      (T ⟶ E_V_over) ≃ ((Over.map p.left).op ⋙ F_obj).obj (op T) :=
    (homToG T).trans ((subEq T).trans (eqSec T).symm)
  refine ⟨{ homEquiv := fun {T} => homEquivT T, homEquiv_comp := fun {T₂ T₁} f a => ?_ }⟩
  let fS : sT T₂ ⟶ sT T₁ := ((Over.map p.left ⋙ toOverU).map f).left
  have hfS_r : fS ≫ rT T₁ = rT T₂ := by
    apply Over.OverMorphism.ext
    change f.left ≫ 𝟙 T₁.left ≫ T₁.hom = 𝟙 T₂.left ≫ T₂.hom
    rw [Category.id_comp, Category.id_comp, Over.w f]
  let g₁ : sT T₁ ⟶ G := (homToG T₁ a).1
  have hcomp_g : (homToG T₂ (f ≫ a)).1 = fS ≫ g₁ := by
    apply Over.OverMorphism.ext
    change 𝟙 T₂.left ≫ ((f.left ≫ a.left) ≫ pullback.fst α b.left) ≫ (fst G P).left =
      f.left ≫ 𝟙 T₁.left ≫ (a.left ≫ pullback.fst α b.left) ≫ (fst G P).left
    simp only [Category.id_comp, Category.assoc]
  apply (eqSec T₂).injective
  apply Subtype.ext
  have hL : (eqSec T₂ (homEquivT T₂ (f ≫ a))).1 = fS ≫ g₁ := by
    change (eqSec T₂ ((eqSec T₂).symm (subEq T₂ (homToG T₂ (f ≫ a))))).1 = fS ≫ g₁
    rw [(eqSec T₂).apply_symm_apply]
    exact hcomp_g
  rw [hL]
  symm
  let φ : QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T₁).hom q₁ ⟶
      QuotientStack.pullbackObj ((Over.map p.left ⋙ toOverU).obj T₁).hom q₂ := homEquivT T₁ a
  have hφ_g : (eqSec T₁ φ).1 = g₁ := by
    change (eqSec T₁ ((eqSec T₁).symm (subEq T₁ (homToG T₁ a)))).1 = g₁
    rw [(eqSec T₁).apply_symm_apply]
    rfl
  refine (quotientHomEquivOfSections_spec (sec₁ T₂) (pullback.lift_snd _ _ _)
    (sec₂ T₂) (pullback.lift_snd _ _ _)
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) φ fS
      ((Over.map p.left ⋙ toOverU).obj T₂).hom ((Over.map p.left ⋙ toOverU).obj T₂).hom
      (Over.w ((Over.map p.left ⋙ toOverU).map f))
      (Over.w ((Over.map p.left ⋙ toOverU).map f)))
    (fS ≫ g₁)).mpr ?_
  exact quotientSlice_pullHom_action G P U q₁ q₂
    ((Over.map p.left ⋙ toOverU).obj T₁).hom fS
    ((Over.map p.left ⋙ toOverU).obj T₂).hom
    (Over.w ((Over.map p.left ⋙ toOverU).map f))
    (sec₁ T₁) (pullback.lift_snd _ _ _)
    (sec₂ T₁) (pullback.lift_snd _ _ _)
    (sec₁ T₂)
    ((pullback.lift_fst _ _ _).trans ((congrArg (· ≫ σ₁) hfS_r.symm).trans
      ((Category.assoc fS (rT T₁) σ₁).trans (congrArg (fS ≫ ·) (pullback.lift_fst _ _ _).symm))))
    (pullback.lift_snd _ _ _)
    (sec₂ T₂)
    ((pullback.lift_fst _ _ _).trans ((congrArg (· ≫ σ₂) hfS_r.symm).trans
      ((Category.assoc fS (rT T₁) σ₂).trans (congrArg (fS ≫ ·) (pullback.lift_fst _ _ _).symm))))
    (pullback.lift_snd _ _ _)
    φ g₁ hφ_g

private theorem quotientSlice_presheafHom_rep_of_isFinite_actionDiag
    {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom]
    (hfin : IsFinite (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left)
    (U : Over S) (q₁ q₂ : QuotientStackObj G P U) :
    ∃ E : Over U, IsFinite E.hom.left ∧
      Nonempty (yoneda.obj E ≅ (quotientSlice G P).presheafHom q₁ q₂) := by
  let αO : G ⊗ P ⟶ P ⊗ P := CartesianMonoidalCategory.lift γ[G, P] (snd G P)
  let α : (G ⊗ P).left ⟶ (P ⊗ P).left := αO.left
  -- Step 4a: Each fppf G-torsor under an affine group scheme is quasi-compact
  have hTorsorQC : ∀ (q : QuotientStackObj G P U), QuasiCompact q.π.left := by
    intro q
    have hpbG : IsPullback (fst G q.E).left (snd G q.E).left G.hom q.E.hom :=
      isPullback_overTensor G q.E
    have hqcG : QuasiCompact G.hom := inferInstance
    have hqcSnd : QuasiCompact (snd G q.E).left :=
      MorphismProperty.of_isPullback hpbG hqcG
    have hiso : IsIso (fppfTorsorMap q.π q.isTorsor.actOver) := q.isTorsor.isTorsorIso
    have hfac : fppfTorsorMap q.π q.isTorsor.actOver ≫ pullback.snd q.π.left q.π.left =
        (snd G q.E).left := pullback.lift_snd _ _ _
    have hqcPb : QuasiCompact (pullback.snd q.π.left q.π.left) := by
      have h1 : pullback.snd q.π.left q.π.left =
          inv (fppfTorsorMap q.π q.isTorsor.actOver) ≫ (snd G q.E).left := by
        rw [← hfac, IsIso.inv_hom_id_assoc]
      rw [h1]; infer_instance
    exact (MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd (P := @QuasiCompact)
      (K := Scheme.fppfPrecoverage) q.π.left.singleton_mem_fppfPrecoverage).mpr (fun _ _ h => by
        cases h; exact hqcPb)
  have hq₁_qc : QuasiCompact q₁.π.left := hTorsorQC q₁
  have hq₂_qc : QuasiCompact q₂.π.left := hTorsorQC q₂
  -- Step 4b: Trivializing fppf cover V_U = q₁.E ×_U q₂.E ⟶ U
  let V_U : Over S := pullback q₁.π q₂.π
  let σ₁ : V_U ⟶ q₁.E := pullback.fst q₁.π q₂.π
  let σ₂ : V_U ⟶ q₂.E := pullback.snd q₁.π q₂.π
  let p : V_U ⟶ U := σ₁ ≫ q₁.π
  have hpbVU : IsPullback σ₁.left σ₂.left q₁.π.left q₂.π.left :=
    (IsPullback.of_hasPullback q₁.π q₂.π).map (Over.forget S)
  have hp_flat : AlgebraicGeometry.Flat p.left := by
    have : AlgebraicGeometry.Flat σ₁.left := MorphismProperty.of_isPullback hpbVU.flip q₂.isTorsor.isFlat
    have : AlgebraicGeometry.Flat q₁.π.left := q₁.isTorsor.isFlat
    change AlgebraicGeometry.Flat (σ₁.left ≫ q₁.π.left); infer_instance
  have hp_surj : Surjective p.left := by
    have : Surjective σ₁.left := MorphismProperty.of_isPullback hpbVU.flip q₂.isTorsor.isSurjective
    have : Surjective q₁.π.left := q₁.isTorsor.isSurjective
    change Surjective (σ₁.left ≫ q₁.π.left); infer_instance
  have hp_lfp : LocallyOfFinitePresentation p.left := by
    have : LocallyOfFinitePresentation σ₁.left :=
      MorphismProperty.of_isPullback hpbVU.flip q₂.isTorsor.locallyOfFinitePresentation
    have : LocallyOfFinitePresentation q₁.π.left := q₁.isTorsor.locallyOfFinitePresentation
    change LocallyOfFinitePresentation (σ₁.left ≫ q₁.π.left); infer_instance
  have hp_qc : QuasiCompact p.left := by
    have : QuasiCompact σ₁.left := MorphismProperty.of_isPullback hpbVU.flip hq₂_qc
    change QuasiCompact (σ₁.left ≫ q₁.π.left); infer_instance
  -- Step 4c-d: Transport sheaf and local representation to Over U.left and descend
  let eqOver := (Over.iteratedSliceEquiv U).symm
  let toOverU := eqOver.functor
  let fromOverU := eqOver.inverse
  let P_hom : (Over U)ᵒᵖ ⥤ Type u := (quotientSlice G P).presheafHom q₁ q₂
  let F_obj : (Over U.left)ᵒᵖ ⥤ Type u := toOverU.op ⋙ P_hom
  have hF_sheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) F_obj :=
    overOver_isSheaf U P_hom ((quotientSlice_isStack G P).toIsPrestack.isSheaf q₁ q₂)
  let b : V_U ⟶ P ⊗ P := CartesianMonoidalCategory.lift (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps)
  let π_V : pullback α b.left ⟶ V_U.left := pullback.snd α b.left
  have hπ_fin : IsFinite π_V := inferInstance
  have hπ_aff : IsAffineHom π_V := inferInstance
  let E_V_over : Over V_U.left := Over.mk π_V
  have : IsAffineHom E_V_over.hom := hπ_aff
  obtain ⟨eV⟩ := quotientSlice_presheafHom_localRep G P U q₁ q₂ V_U σ₁ σ₂ p rfl pullback.condition.symm
  let F_sh : Sheaf (Scheme.fppfTopology.over U.left) (Type u) := ⟨F_obj, hF_sheaf⟩
  obtain ⟨X₀, hX₀_aff, ⟨e₀⟩⟩ :=
    p.left.exists_isAffineHom_nonempty_representableBy F_sh eV
  -- Step 4e: Descend IsFinite from E_V_over to X₀
  have hX₀_fin : IsFinite X₀.hom := by
    have ePb : ((Over.map p.left).op ⋙ F_obj).RepresentableBy ((Over.pullback p.left).obj X₀) :=
      (Over.mapPullbackAdj p.left).representableByComp e₀
    let isoPb : (Over.pullback p.left).obj X₀ ≅ E_V_over := ePb.uniqueUpToIso eV
    have hpbFin : IsFinite (pullback.snd X₀.hom p.left) := by
      have h2 : isoPb.hom.left ≫ π_V = pullback.snd X₀.hom p.left := Over.w isoPb.hom
      rw [← h2]; infer_instance
    exact Stacks.AlgebraicGeometry.isFinite_descendsAlong_fppf.of_isPullback (IsPullback.of_hasPullback X₀.hom p.left).flip
      ⟨⟨hp_surj, hp_flat⟩, hp_lfp⟩ hpbFin
  refine ⟨toOverU.obj X₀, hX₀_fin, ⟨?_⟩⟩
  -- Transport e₀.toIso : yoneda.obj X₀ ≅ toOverU.op ⋙ P_hom along eqOver
  refine NatIso.ofComponents
    (fun T =>
      (Equiv.toIso (eqOver.fullyFaithfulInverse.homEquiv.trans
        (Iso.homCongr (Iso.refl _) (eqOver.unitIso.app X₀).symm))) ≪≫
      e₀.toIso.app (op (fromOverU.obj T.unop)) ≪≫
      P_hom.mapIso (eqOver.counitIso.app T.unop).symm.op)
    (fun {T₁ T₂} f => by
      ext a
      change P_hom.map (eqOver.counitIso.inv.app T₂.unop).op
          (e₀.toIso.hom.app (op (fromOverU.obj T₂.unop))
            (fromOverU.map (f.unop ≫ a) ≫ eqOver.unitIso.inv.app X₀)) =
        P_hom.map f
          (P_hom.map (eqOver.counitIso.inv.app T₁.unop).op
            (e₀.toIso.hom.app (op (fromOverU.obj T₁.unop))
              (fromOverU.map a ≫ eqOver.unitIso.inv.app X₀)))
      have hnat₁ := congrArg
        (fun m : ((yoneda.obj X₀).obj (op (fromOverU.obj T₁.unop)) ⟶
            F_sh.obj.obj (op (fromOverU.obj T₂.unop))) =>
          m (fromOverU.map a ≫ eqOver.unitIso.inv.app X₀))
        (e₀.toIso.hom.naturality (fromOverU.map f.unop).op)
      change e₀.toIso.hom.app (op (fromOverU.obj T₂.unop))
          (fromOverU.map f.unop ≫ fromOverU.map a ≫ eqOver.unitIso.inv.app X₀) =
        P_hom.map (toOverU.map (fromOverU.map f.unop)).op
          (e₀.toIso.hom.app (op (fromOverU.obj T₁.unop))
            (fromOverU.map a ≫ eqOver.unitIso.inv.app X₀)) at hnat₁
      rw [Functor.map_comp, Category.assoc, hnat₁]
      change (P_hom.map (toOverU.map (fromOverU.map f.unop)).op ≫
          P_hom.map (eqOver.counitIso.inv.app T₂.unop).op) _ =
        (P_hom.map (eqOver.counitIso.inv.app T₁.unop).op ≫ P_hom.map f) _
      rw [← Functor.map_comp, ← Functor.map_comp, ← f.op_unop, ← op_comp, ← op_comp]
      exact congrArg
        (fun m : T₂.unop ⟶ toOverU.obj (fromOverU.obj T₁.unop) =>
          P_hom.map m.op (e₀.toIso.hom.app (op (fromOverU.obj T₁.unop))
            (fromOverU.map a ≫ eqOver.unitIso.inv.app X₀)))
        (eqOver.counitIso.inv.naturality f.unop).symm)

/-- Two stable maps over the same complex scheme have a finite relative Isom scheme. -/
@[blueprint "stable_map_slice_finite_isom"]
theorem stableMapSliceFiniteIsom (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ (hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
      (hs : K.IsStack (Scheme.fppfTopology.over Base)),
      ∀ (U : CSch) (x y : K.obj ⟨op U⟩),
      ∃ E : Over U, IsFinite E.hom.left ∧ Nonempty (yoneda.obj E ≅ K.presheafHom x y) := by
  intro F degree stable both K hG hs U x y
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  let N := P.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (P.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact P.immersion_toBase)
  have : IsClosedImmersion P.immersion := P.isClosedImmersion
  have : IsClosedImmersion j.left := inferInstanceAs
    (IsClosedImmersion (P.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · have hunique :=
      (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} Y n β hG hs N j hempty).2.2.1
    refine ⟨Over.mk (𝟙 U), ?_, ⟨?_⟩⟩
    · change IsFinite (𝟙 U.left)
      infer_instance
    · refine NatIso.ofComponents (fun T => Equiv.toIso ?_) (fun {T₁ T₂} f => by
        ext a
        have : Unique ((K.presheafHom x y).obj T₂) :=
          (hunique T₂.unop.left _ _).some
        exact Subsingleton.elim _ _)
      have : Unique ((K.presheafHom x y).obj T) :=
        (hunique T.unop.left _ _).some
      have : Unique ((yoneda.obj (Over.mk (𝟙 U))).obj T) :=
        { default := Over.homMk T.unop.hom (Category.comp_id _)
          uniq := fun f => by
            apply Over.OverMorphism.ext
            simpa using Over.w f }
      exact Equiv.ofUnique _ _
  have hnn : 0 ≤ d := le_of_not_gt (fun h => hempty (Or.inl h))
  have hdeg : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hnn
  have hstable : 3 ≤ 3 * d.toNat + n := by
    by_cases hz : d = 0
    · have : ¬ n ≤ 2 := fun hn => hempty (Or.inr ⟨hz, hn⟩)
      omega
    · omega
  obtain ⟨hH, pol, fine, e, act, _, _, _, _, hlft, hqc, _, a, _, Θ, hΘ, _⟩ :=
    HilbertGraph.homologicalDegreeComponent_frameCase.{0} Y n β N j d.toNat hdeg hstable
  let := a
  have := hlft
  have := hqc
  let G := (TauCeti.GeneralLinear.groupScheme ℂ (3 * d.toNat + n - 1)).X
  let PB := Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n
    (HilbertGraph.hilbertGraphFrameScheme Y N j n d.toNat hstable)
    (fine.pullbackObj _ e.inv) β).ι ≫
    (HilbertGraph.hilbertGraphFrameScheme Y N j n d.toNat hstable).hom)
  let q₁ := (Θ.app ⟨op U⟩).toFunctor.obj x
  let q₂ := (Θ.app ⟨op U⟩).toFunctor.obj y
  have hred : Nonempty (K.presheafHom x y ≅ (quotientSlice G PB).presheafHom q₁ q₂) :=
    ⟨Θ.presheafHomIsoOfFullyFaithful
      (fun S => let := hΘ S; Functor.FullyFaithful.ofFullyFaithful _) x y⟩
  have hGaff : IsAffineHom G.hom := by
    dsimp only [G]
    rw [TauCeti.GeneralLinear.groupScheme_X_hom]
    infer_instance
  have hGsmooth : Smooth G.hom := by
    dsimp only [G]
    rw [TauCeti.GeneralLinear.groupScheme_X_hom]
    have := Stacks.AlgebraicGeometry.smooth_Spec_map_algebraMap_of_isLocalization_away_mvPolynomial ℂ
      (Matrix.det (Matrix.mvPolynomialX (Fin (3 * d.toNat + n - 1))
        (Fin (3 * d.toNat + n - 1)) ℂ))
      (TauCeti.GeneralLinear.CoordinateRing ℂ (3 * d.toNat + n - 1))
    infer_instance
  have hGflat : AlgebraicGeometry.Flat G.hom := inferInstance
  have hGlfp : LocallyOfFinitePresentation G.hom := inferInstance
  have hGlft : LocallyOfFiniteType G.hom := inferInstance
  have hGqc : QuasiCompact G.hom := inferInstance
  have hYproj : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hYint : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  have hYsm : Smooth Y.structureMap := Y.smooth
  have hval : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (Kf : Type) [Field Kf] [Algebra R Kf] [IsFractionRing R Kf]
      (sR : Spec (CommRingCat.of R) ⟶ Base)
      (q₁R q₂R : QuotientStackObj G PB (Over.mk sR)),
      let jRK : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Kf)) ≫ sR) ⟶ Over.mk sR :=
        Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R Kf))) rfl
      Function.Bijective (QuotientStack.pullbackHom jRK (x := q₁R) (y := q₂R)) := by
    intro R _ _ _ Kf _ _ _ sR q₁R q₂R jRK
    let SR : CSch := Over.mk sR
    let SK : CSch := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Kf)) ≫ sR)
    let := hΘ SR
    let := hΘ SK
    let eR := Functor.asEquivalence (Θ.app ⟨op SR⟩).toFunctor
    let eK := Functor.asEquivalence (Θ.app ⟨op SK⟩).toFunctor
    let x₁R : K.obj ⟨op SR⟩ := eR.inverse.obj q₁R
    let x₂R : K.obj ⟨op SR⟩ := eR.inverse.obj q₂R
    let c₁ : (Θ.app ⟨op SR⟩).toFunctor.obj x₁R ≅ q₁R := eR.counitIso.app q₁R
    let c₂ : (Θ.app ⟨op SR⟩).toFunctor.obj x₂R ≅ q₂R := eR.counitIso.app q₂R
    let natIso : (K.map jRK.op.toLoc).toFunctor ⋙ (Θ.app ⟨op SK⟩).toFunctor ≅
        (Θ.app ⟨op SR⟩).toFunctor ⋙ QuotientStack.pullbackFunctor jRK :=
      { hom := (Θ.naturality jRK.op.toLoc).hom.toNatTrans
        inv := (Θ.naturality jRK.op.toLoc).inv.toNatTrans
        hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans (Θ.naturality jRK.op.toLoc)
        inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans (Θ.naturality jRK.op.toLoc) }
    let n₁ : (Θ.app ⟨op SK⟩).toFunctor.obj ((K.map jRK.op.toLoc).toFunctor.obj x₁R) ≅
        QuotientStack.pullbackObj jRK q₁R :=
      natIso.app x₁R ≪≫ (QuotientStack.pullbackFunctor jRK).mapIso c₁
    let n₂ : (Θ.app ⟨op SK⟩).toFunctor.obj ((K.map jRK.op.toLoc).toFunctor.obj x₂R) ≅
        QuotientStack.pullbackObj jRK q₂R :=
      natIso.app x₂R ≪≫ (QuotientStack.pullbackFunctor jRK).mapIso c₂
    let eqR : (x₁R ⟶ x₂R) ≃ (q₁R ⟶ q₂R) :=
      eR.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr c₁ c₂)
    let eqK : ((K.map jRK.op.toLoc).toFunctor.obj x₁R ⟶ (K.map jRK.op.toLoc).toFunctor.obj x₂R) ≃
        (QuotientStack.pullbackObj jRK q₁R ⟶ QuotientStack.pullbackObj jRK q₂R) :=
      eK.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr n₁ n₂)
    have hcomm : ∀ φ : x₁R ⟶ x₂R,
        QuotientStack.pullbackHom jRK (eqR φ) = eqK ((K.map jRK.op.toLoc).toFunctor.map φ) := by
      intro φ
      change (QuotientStack.pullbackFunctor jRK).map
          (c₁.inv ≫ (Θ.app ⟨op SR⟩).toFunctor.map φ ≫ c₂.hom) =
        n₁.inv ≫ (Θ.app ⟨op SK⟩).toFunctor.map ((K.map jRK.op.toLoc).toFunctor.map φ) ≫ n₂.hom
      have hnat : (Θ.app ⟨op SK⟩).toFunctor.map ((K.map jRK.op.toLoc).toFunctor.map φ) ≫
          (natIso.app x₂R).hom =
          (natIso.app x₁R).hom ≫
            (QuotientStack.pullbackFunctor jRK).map ((Θ.app ⟨op SR⟩).toFunctor.map φ) :=
        natIso.hom.naturality φ
      dsimp only [n₁, n₂]
      erw [Functor.map_comp, Functor.map_comp, Iso.trans_inv, Iso.trans_hom,
        Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
      congr 1
      erw [← Category.assoc ((Θ.app ⟨op SK⟩).toFunctor.map _), hnat,
        Category.assoc (natIso.app x₁R).hom, Iso.inv_hom_id_assoc]
      rfl
    have hKbij : Function.Bijective
        (fun φ : x₁R ⟶ x₂R => (K.map jRK.op.toLoc).toFunctor.map φ) := by
      have hst₁ : PrestableMap.IsStableMap x₁R.obj.of.obj :=
        stableMapObjectProperty_prop_iff.mp
          (markedStableMapDegreeObjectProperty_prop_iff.mp x₁R.property).2
      have hst₂ : PrestableMap.IsStableMap x₂R.obj.of.obj :=
        stableMapObjectProperty_prop_iff.mp
          (markedStableMapDegreeObjectProperty_prop_iff.mp x₂R.property).2
      have hvu := (stableMap_valuative_uniqueness Y.structureMap n R Kf sR).1
        ⟨x₁R.obj, hst₁⟩ ⟨x₂R.obj, hst₂⟩
      let := hG (op SR)
      let := hG (op SK)
      constructor
      · intro φ₁ φ₂ hφ
        have : IsIso φ₁ := IsGroupoid.all_isIso φ₁
        have : IsIso φ₂ := IsGroupoid.all_isIso φ₂
        let hIso₁ : x₁R ≅ x₂R := asIso φ₁
        let hIso₂ : x₁R ≅ x₂R := asIso φ₂
        let isoK : (markedMapPull Y.structureMap n jRK).obj x₁R.obj ≅
            (markedMapPull Y.structureMap n jRK).obj x₂R.obj :=
          (ObjectProperty.ι (both.prop ⟨op SK⟩)).mapIso
            ((K.map jRK.op.toLoc).toFunctor.mapIso hIso₁)
        obtain ⟨ψ, hψ, huniq⟩ := hvu isoK
        let ψ₁ : (⟨x₁R.obj, hst₁⟩ : ObjectProperty.FullSubcategory
            (fun ξ : MarkedMapObject Y.structureMap sR n =>
              PrestableMap.IsStableMap ξ.of.obj)) ≅ ⟨x₂R.obj, hst₂⟩ :=
          { hom := ⟨φ₁.hom⟩, inv := ⟨hIso₁.inv.hom⟩
            hom_inv_id := InducedCategory.hom_ext
              (congrArg (fun f : x₁R ⟶ x₁R => f.hom) hIso₁.hom_inv_id)
            inv_hom_id := InducedCategory.hom_ext
              (congrArg (fun f : x₂R ⟶ x₂R => f.hom) hIso₁.inv_hom_id) }
        let ψ₂ : (⟨x₁R.obj, hst₁⟩ : ObjectProperty.FullSubcategory
            (fun ξ : MarkedMapObject Y.structureMap sR n =>
              PrestableMap.IsStableMap ξ.of.obj)) ≅ ⟨x₂R.obj, hst₂⟩ :=
          { hom := ⟨φ₂.hom⟩, inv := ⟨hIso₂.inv.hom⟩
            hom_inv_id := InducedCategory.hom_ext
              (congrArg (fun f : x₁R ⟶ x₁R => f.hom) hIso₂.hom_inv_id)
            inv_hom_id := InducedCategory.hom_ext
              (congrArg (fun f : x₂R ⟶ x₂R => f.hom) hIso₂.inv_hom_id) }
        have h1 : ψ₁ = ψ := huniq ψ₁ (Iso.ext rfl)
        have hφ_hom : ((K.map jRK.op.toLoc).toFunctor.map φ₂).hom =
            ((K.map jRK.op.toLoc).toFunctor.map φ₁).hom :=
          congrArg (fun f : (K.map jRK.op.toLoc).toFunctor.obj x₁R ⟶
            (K.map jRK.op.toLoc).toFunctor.obj x₂R => f.hom) hφ.symm
        have h2 : ψ₂ = ψ := huniq ψ₂ (Iso.ext hφ_hom)
        have heq : ψ₁.hom.hom = ψ₂.hom.hom := congrArg (fun e => e.hom.hom) (h1.trans h2.symm)
        exact InducedCategory.hom_ext heq
      · intro ψK
        have : IsIso ψK := IsGroupoid.all_isIso ψK
        let hIsoK : (K.map jRK.op.toLoc).toFunctor.obj x₁R ≅
            (K.map jRK.op.toLoc).toFunctor.obj x₂R := asIso ψK
        let isoK : (markedMapPull Y.structureMap n jRK).obj x₁R.obj ≅
            (markedMapPull Y.structureMap n jRK).obj x₂R.obj :=
          (ObjectProperty.ι (both.prop ⟨op SK⟩)).mapIso hIsoK
        obtain ⟨ψ, hψ, _⟩ := hvu isoK
        refine ⟨⟨ψ.hom.hom⟩, ?_⟩
        exact InducedCategory.hom_ext (congrArg Iso.hom hψ)
    have hfun : QuotientStack.pullbackHom jRK (x := q₁R) (y := q₂R) =
        eqK ∘ (fun φ : x₁R ⟶ x₂R => (K.map jRK.op.toLoc).toFunctor.map φ) ∘ eqR.symm := by
      funext ψ
      simpa using hcomm (eqR.symm ψ)
    rw [hfun]
    exact eqK.bijective.comp (hKbij.comp eqR.symm.bijective)
  have hfinHom : ∀ (Kf : Type) [Field Kf] [IsAlgClosed Kf]
      (sK : Spec (CommRingCat.of Kf) ⟶ Base)
      (q₁K q₂K : QuotientStackObj G PB (Over.mk sK)),
      Finite (q₁K ⟶ q₂K) := by
    intro Kf _ _ sK q₁K q₂K
    let SK : CSch := Over.mk sK
    let := hΘ SK
    let eK := Functor.asEquivalence (Θ.app ⟨op SK⟩).toFunctor
    let x₁K := eK.inverse.obj q₁K
    let x₂K := eK.inverse.obj q₂K
    let eqHom : (x₁K ⟶ x₂K) ≃ (q₁K ⟶ q₂K) :=
      eK.fullyFaithfulFunctor.homEquiv.trans
        (Iso.homCongr (eK.counitIso.app q₁K) (eK.counitIso.app q₂K))
    have hFinK : Finite (x₁K ⟶ x₂K) := by
      by_cases hne : Nonempty (x₁K ⟶ x₂K)
      · obtain ⟨φ₀⟩ := hne
        let := hG (op SK)
        have : IsIso φ₀ := IsGroupoid.all_isIso φ₀
        let i₀ : x₁K ≅ x₂K := asIso φ₀
        let toAut : (x₁K ⟶ x₂K) ≃ Aut x₁K :=
          { toFun := fun φ =>
              have : IsIso (φ ≫ i₀.inv) := IsGroupoid.all_isIso _
              Aut.isoEquiv.symm (asIso (φ ≫ i₀.inv))
            invFun := fun a => (Aut.isoEquiv a).hom ≫ i₀.hom
            left_inv := fun φ => by simp [Aut.isoEquiv, Category.assoc]
            right_inv := fun a => by
              apply Aut.isoEquiv.injective
              ext; simp [Aut.isoEquiv, Category.assoc] }
        have hAutObj : Finite (Aut x₁K.obj) := by
          have hst : PrestableMap.IsStableMap x₁K.obj.of.obj :=
            stableMapObjectProperty_prop_iff.mp
              (markedStableMapDegreeObjectProperty_prop_iff.mp x₁K.property).2
          have h (g' : Spec (.of Kf) ⟶ Base) (he : 𝟙 _ ≫ sK = g') :
              Finite (Aut ((markedMapPull Y.structureMap n
                (Over.homMk (𝟙 _) he : Over.mk g' ⟶ Over.mk sK)).obj x₁K.obj)) := by
            subst g'
            exact ((stable_iff_finite_aut Y.structureMap n).2 _ sK x₁K.obj).mp hst Kf (𝟙 _)
          have : Finite (Aut ((markedMapPull Y.structureMap n (𝟙 (Over.mk sK))).obj x₁K.obj)) :=
            h sK (Category.id_comp sK)
          let eid := (markedMapPullId Y.structureMap n (Over.mk sK)).app x₁K.obj
          exact Finite.of_equiv (Aut ((markedMapPull Y.structureMap n (𝟙 (Over.mk sK))).obj x₁K.obj))
            (Aut.isoEquiv.trans ((Iso.isoCongr eid eid).trans Aut.isoEquiv.symm))
        have hf := ObjectProperty.fullyFaithfulι (both.prop ⟨op SK⟩)
        have hAutK : Finite (Aut x₁K) :=
          @Finite.of_equiv _ (Aut x₁K.obj) hAutObj
            (Aut.isoEquiv.trans ((hf.isoEquiv (X := x₁K) (Y := x₁K)).symm.trans Aut.isoEquiv.symm))
        exact Finite.of_equiv (Aut x₁K) toAut.symm
      · have : IsEmpty (x₁K ⟶ x₂K) := not_nonempty_iff.mp hne
        infer_instance
    exact Finite.of_equiv (x₁K ⟶ x₂K) eqHom
  have hBaseNoeth : AlgebraicGeometry.IsNoetherian Base := inferInstance
  have hfinAct : IsFinite (CartesianMonoidalCategory.lift γ[G, PB] (snd G PB)).left :=
    isFinite_actionDiag_of_valuative_and_finite_hom G PB hval hfinHom
  obtain ⟨E, hEfin, ⟨eQ⟩⟩ :=
    quotientSlice_presheafHom_rep_of_isFinite_actionDiag G PB hfinAct U q₁ q₂
  exact ⟨E, hEfin, ⟨eQ ≪≫ hred.some.symm⟩⟩

end HodgeAtoms.Stack
