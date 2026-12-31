module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import Mathlib.Topology.Homeomorph.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.stack_points_exists_of_scheme_eq_mk
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Equality of stack points represented by field-valued points gives agreement over a
common field directly: the generated equivalence collapses because agreement over a
common field is already transitive. -/
private theorem rel_of_mk_eq {Z : StackInGroupoids.{u}}
    {a b : StackFieldPoint Z.toSchPseudofunctor}
    (h : StackPoints.mk a = StackPoints.mk b) : StackPoints.Rel a b := by
  have hEqv : Equivalence (StackPoints.Rel (X := Z)) :=
    ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
      fun {a b} h => by
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
      fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
  exact hEqv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
      (Quot.eqvGen_exact h))

/-- Strengthened transitivity of agreement over a common field, retaining the middle
field point: if `a` and `b` agree over a common field and `b` and `c` agree over a
common field, then all three agree over one common field. -/
private theorem rel_trans_mid {F : SchPseudofunctor.{u}}
    {a b c : StackFieldPoint F}
    (h₁ : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((F.map i.op.toLoc).toFunctor.obj a.x ≅
          (F.map j.op.toLoc).toFunctor.obj b.x))
    (h₂ : ∃ (M : Scheme.{u}) (_ : IsSpecOfField M) (i : M ⟶ b.S) (j : M ⟶ c.S),
        Nonempty ((F.map i.op.toLoc).toFunctor.obj b.x ≅
          (F.map j.op.toLoc).toFunctor.obj c.x)) :
    ∃ (K : Scheme.{u}) (_ : IsSpecOfField K) (i : K ⟶ a.S) (j : K ⟶ b.S)
        (k : K ⟶ c.S),
      Nonempty ((F.map i.op.toLoc).toFunctor.obj a.x ≅
        (F.map j.op.toLoc).toFunctor.obj b.x) ∧
      Nonempty ((F.map j.op.toLoc).toFunctor.obj b.x ≅
        (F.map k.op.toLoc).toFunctor.obj c.x) := by
  classical
  obtain ⟨L, hL, i₁, j₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨M, hM, i₂, j₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨k₀, hk₀, ⟨eb⟩⟩ := b.isSpecOfField
  obtain ⟨k₁, hk₁, ⟨eL⟩⟩ := hL
  obtain ⟨k₂, hk₂, ⟨eM⟩⟩ := hM
  let : Field k₀ := hk₀.toField
  let : Field k₁ := hk₁.toField
  let : Field k₂ := hk₂.toField
  obtain ⟨φ₁_op, hφ₁_op⟩ := Scheme.Spec.map_surjective (eL.inv ≫ j₁ ≫ eb.hom)
  obtain ⟨φ₂_op, hφ₂_op⟩ := Scheme.Spec.map_surjective (eM.inv ≫ i₂ ≫ eb.hom)
  let φ₁ : k₀ →+* k₁ := φ₁_op.unop.hom
  let φ₂ : k₀ →+* k₂ := φ₂_op.unop.hom
  have hφ₁ : Spec.map (CommRingCat.ofHom φ₁) = eL.inv ≫ j₁ ≫ eb.hom := hφ₁_op
  have hφ₂ : Spec.map (CommRingCat.ofHom φ₂) = eM.inv ≫ i₂ ≫ eb.hom := hφ₂_op
  let : Algebra k₀ k₁ := φ₁.toAlgebra
  let : Algebra k₀ k₂ := φ₂.toAlgebra
  have : Nontrivial (k₁ ⊗[k₀] k₂) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k₀ k₁ k₂
      (algebraMap k₀ k₁).injective (algebraMap k₀ k₂).injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k₀] k₂)
  let K₀ : Type u := (k₁ ⊗[k₀] k₂) ⧸ m
  let : Field K₀ := Ideal.Quotient.field m
  let K : Scheme.{u} := Spec (CommRingCat.of K₀)
  have hK : IsSpecOfField K := ⟨CommRingCat.of K₀, Field.toIsField K₀, ⟨Iso.refl K⟩⟩
  let ψ₁ : k₁ →+* K₀ := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let ψ₂ : k₂ →+* K₀ := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom
  have hψ_comp : ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
    ext r
    simp only [RingHom.comp_apply, ψ₁, ψ₂, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    congr 1
    change (algebraMap k₀ k₁ r) ⊗ₜ[k₀] (1 : k₂) = (1 : k₁) ⊗ₜ[k₀] (algebraMap k₀ k₂ r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let p₁ : K ⟶ L := Spec.map (CommRingCat.ofHom ψ₁) ≫ eL.inv
  let p₂ : K ⟶ M := Spec.map (CommRingCat.ofHom ψ₂) ≫ eM.inv
  have hp_sq : p₁ ≫ j₁ = p₂ ≫ i₂ := by
    rw [← cancel_mono eb.hom]
    have h1 : (p₁ ≫ j₁) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₁.comp φ₁)) := by
      simp only [p₁, Category.assoc, ← hφ₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h2 : (p₂ ≫ i₂) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₂.comp φ₂)) := by
      simp only [p₂, Category.assoc, ← hφ₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [h1, h2, hψ_comp]
  have hcomp₁ : (p₁ ≫ i₁).op.toLoc = i₁.op.toLoc ≫ p₁.op.toLoc := rfl
  have hcomp₂ : (p₁ ≫ j₁).op.toLoc = j₁.op.toLoc ≫ p₁.op.toLoc := rfl
  have hcomp₃ : (p₂ ≫ i₂).op.toLoc = i₂.op.toLoc ≫ p₂.op.toLoc := rfl
  have hcomp₄ : (p₂ ≫ j₂).op.toLoc = j₂.op.toLoc ≫ p₂.op.toLoc := rfl
  let iso1 : (F.map (p₁ ≫ i₁).op.toLoc).toFunctor.obj a.x ≅
      (F.map p₁.op.toLoc).toFunctor.obj ((F.map i₁.op.toLoc).toFunctor.obj a.x) :=
    Cat.Hom.toNatIso (F.mapComp i₁.op.toLoc p₁.op.toLoc) |>.app a.x
  let iso2 : (F.map p₁.op.toLoc).toFunctor.obj ((F.map i₁.op.toLoc).toFunctor.obj a.x) ≅
      (F.map p₁.op.toLoc).toFunctor.obj ((F.map j₁.op.toLoc).toFunctor.obj b.x) :=
    (F.map p₁.op.toLoc).toFunctor.mapIso e₁
  let iso3 : (F.map p₁.op.toLoc).toFunctor.obj ((F.map j₁.op.toLoc).toFunctor.obj b.x) ≅
      (F.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj b.x :=
    (Cat.Hom.toNatIso (F.mapComp j₁.op.toLoc p₁.op.toLoc)).symm.app b.x
  let iso4 : (F.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj b.x ≅
      (F.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj b.x :=
    eqToIso (by rw [hp_sq])
  let iso5 : (F.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj b.x ≅
      (F.map p₂.op.toLoc).toFunctor.obj ((F.map i₂.op.toLoc).toFunctor.obj b.x) :=
    Cat.Hom.toNatIso (F.mapComp i₂.op.toLoc p₂.op.toLoc) |>.app b.x
  let iso6 : (F.map p₂.op.toLoc).toFunctor.obj ((F.map i₂.op.toLoc).toFunctor.obj b.x) ≅
      (F.map p₂.op.toLoc).toFunctor.obj ((F.map j₂.op.toLoc).toFunctor.obj c.x) :=
    (F.map p₂.op.toLoc).toFunctor.mapIso e₂
  let iso7 : (F.map p₂.op.toLoc).toFunctor.obj ((F.map j₂.op.toLoc).toFunctor.obj c.x) ≅
      (F.map (p₂ ≫ j₂).op.toLoc).toFunctor.obj c.x :=
    (Cat.Hom.toNatIso (F.mapComp j₂.op.toLoc p₂.op.toLoc)).symm.app c.x
  exact ⟨K, hK, p₁ ≫ i₁, p₁ ≫ j₁, p₂ ≫ j₂, ⟨iso1 ≪≫ iso2 ≪≫ iso3⟩,
    ⟨iso4 ≪≫ iso5 ≪≫ iso6 ≪≫ iso7⟩⟩

/-- Transport an isomorphism between pullbacks of images in `Y` to an isomorphism
between the images of the pullbacks: naturality of the two stack morphisms. -/
private def pullback_image_iso {X Y V : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (j : StackInGroupoids.Hom V Y)
    {L S T : Scheme.{u}} (i : L ⟶ S) (γ : L ⟶ T)
    {x : X.toSchPseudofunctor.obj (.mk (op S))}
    {y : V.toSchPseudofunctor.obj (.mk (op T))}
    (e : (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((φ.app ⟨op S⟩).toFunctor.obj x) ≅
        (Y.toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj
          ((j.app ⟨op T⟩).toFunctor.obj y)) :
    (φ.app ⟨op L⟩).toFunctor.obj ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x) ≅
      (j.app ⟨op L⟩).toFunctor.obj ((V.toSchPseudofunctor.map γ.op.toLoc).toFunctor.obj y) :=
  (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app x ≪≫ e ≪≫
    (Cat.Hom.toNatIso (j.naturality γ.op.toLoc)).symm.app y

/-- The field-level fibre argument: two `X`-representatives whose images in `Y` agree
with the images of two `V`-representatives that in turn agree in `Y` define the same
point of `X`, when the second projection from the 2-fibre product is fibrewise an
equivalence. -/
private theorem mk_eq_of_fibre {X Y V : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (j : StackInGroupoids.Hom V Y)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (a a' : StackFieldPoint X.toSchPseudofunctor)
    (c c' : StackFieldPoint V.toSchPseudofunctor)
    (h₁ : StackPoints.mk ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ =
      StackPoints.mk ⟨c.S, c.isSpecOfField, (j.app ⟨op c.S⟩).toFunctor.obj c.x⟩)
    (h₂ : StackPoints.mk ⟨c.S, c.isSpecOfField, (j.app ⟨op c.S⟩).toFunctor.obj c.x⟩ =
      StackPoints.mk ⟨c'.S, c'.isSpecOfField, (j.app ⟨op c'.S⟩).toFunctor.obj c'.x⟩)
    (h₃ : StackPoints.mk ⟨c'.S, c'.isSpecOfField, (j.app ⟨op c'.S⟩).toFunctor.obj c'.x⟩ =
      StackPoints.mk ⟨a'.S, a'.isSpecOfField, (φ.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩) :
    StackPoints.mk a = StackPoints.mk a' := by
  obtain ⟨L1, hL1, i1, γ1, γ1', ⟨e1⟩, ⟨e2⟩⟩ :=
    rel_trans_mid (F := Y.toSchPseudofunctor)
      (StackPoints.rel_iff.mp (rel_of_mk_eq h₁))
      (StackPoints.rel_iff.mp (rel_of_mk_eq h₂))
  obtain ⟨L, hL, i, γ', i', ⟨g1⟩, ⟨g2⟩⟩ :=
    rel_trans_mid (F := Y.toSchPseudofunctor)
      ⟨L1, hL1, i1, γ1', ⟨e1 ≪≫ e2⟩⟩
      (StackPoints.rel_iff.mp (rel_of_mk_eq h₃))
  have f1 : (φ.app ⟨op L⟩).toFunctor.obj
        ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x) ≅
      (j.app ⟨op L⟩).toFunctor.obj
        ((V.toSchPseudofunctor.map γ'.op.toLoc).toFunctor.obj c'.x) :=
    pullback_image_iso φ j i γ' g1
  have f2 : (j.app ⟨op L⟩).toFunctor.obj
        ((V.toSchPseudofunctor.map γ'.op.toLoc).toFunctor.obj c'.x) ≅
      (φ.app ⟨op L⟩).toFunctor.obj
        ((X.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj a'.x) :=
    pullback_image_iso j φ γ' i' g2
  let p1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ j).obj ⟨op L⟩ :=
    { fst := (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x
      snd := (V.toSchPseudofunctor.map γ'.op.toLoc).toFunctor.obj c'.x
      iso := f1 }
  let p2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ j).obj ⟨op L⟩ :=
    { fst := (X.toSchPseudofunctor.map i'.op.toLoc).toFunctor.obj a'.x
      snd := (V.toSchPseudofunctor.map γ'.op.toLoc).toFunctor.obj c'.x
      iso := f2.symm }
  haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨op L⟩).toFunctor.IsEquivalence :=
    hEq (op L)
  let F := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨op L⟩).toFunctor
  have e : p1 ≅ p2 :=
    F.asEquivalence.unitIso.app p1 ≪≫
      F.asEquivalence.inverse.mapIso (Iso.refl _) ≪≫
      (F.asEquivalence.unitIso.app p2).symm
  apply StackPoints.sound
  apply StackPoints.rel_iff.mpr
  exact ⟨L, hL, i, i', ⟨asIso e.hom.fst⟩⟩

/-- A point map compatible with scheme points sends the class of a field-valued point
to the class of its image under the stack morphism. -/
private theorem map_mk_eq {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (a : StackFieldPoint X.toSchPseudofunctor) :
    fPts (StackPoints.mk a) =
      StackPoints.mk ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ := by
  obtain ⟨t, s, ht⟩ := exists_ofScheme_eq_mk a
  have h1 : fPts (StackPoints.mk a) = StackPoints.ofScheme (t.vcomp φ) s := by
    rw [← ht, ← dmFiniteTypeProperStacks_pointOfScheme, hfPtsEq a.S t s,
      dmFiniteTypeProperStacks_pointOfScheme]
  rw [h1, ← stackPointsMap_ofScheme_comp t φ s, ht]
  simp only [StackPoints.mk_eq_quot_mk]
  exact stackPointsMap_mk φ a.S a.isSpecOfField a.x

/-- Over a common field, two `X`-points over the open chart with the same image
in `Y` differ by an object of the fibre product with the same second component,
so the fibrewise equivalence identifies them. -/
@[blueprint "birational_chart_injective"]
theorem birationalChart_injective
    {X Y V : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s) :
    ∀ x x' : dmFiniteTypeProperStacks.points X,
      fPts x ∈ Set.range jPts → fPts x' ∈ Set.range jPts → fPts x = fPts x' → x = x' := by
  intro x x' hx hx' hf
  obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
  obtain ⟨a', rfl⟩ := StackPoints.exists_rep x'
  obtain ⟨v, hv⟩ := hx
  obtain ⟨v', hv'⟩ := hx'
  obtain ⟨c, rfl⟩ := StackPoints.exists_rep v
  obtain ⟨c', rfl⟩ := StackPoints.exists_rep v'
  rw [map_mk_eq φ fPts hfPtsEq a, map_mk_eq j jPts hjPtsEq c] at hv
  rw [map_mk_eq φ fPts hfPtsEq a', map_mk_eq j jPts hjPtsEq c'] at hv'
  rw [map_mk_eq φ fPts hfPtsEq a, map_mk_eq φ fPts hfPtsEq a'] at hf
  exact mk_eq_of_fibre φ j hEq a a' c c' hv.symm (hv.trans (hf.trans hv'.symm)) hv'

end HodgeAtoms.Stack
