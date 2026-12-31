module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_domain_comparison
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe w vc uc

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

local notation "O" => (forget X).op ⋙ R
local notation "S" => scalarProdPseudofunctor O P

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "πD" => map prE ⋙ πE
local notation "πD₂" => map prD ⋙ πD

set_option backward.isDefEq.respectTransparency false in
private theorem scalarDomainComparison_fullFaithful
    (hT : (totalStackComparison P).IsEquivalence) :
    (scalarDomainComparison : (D).CoGrothendieck ⥤ (S).CoGrothendieck).Full ∧
      (scalarDomainComparison : (D).CoGrothendieck ⥤ (S).CoGrothendieck).Faithful := by
  obtain ⟨hTf, hTfull, hTess⟩ := hT
  have gen : ∀ {a b : (D).CoGrothendieck} (m : a ⟶ b), (map prE).map m =
      { base := m.base, fiber := m.fiber.snd } := by
    intro a b m
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [TauCeti.Stack.twoFiberProduct.snd,
      CategoryTheory.Limits.CategoricalPullback.π₂_map]
  let q : ∀ {x y : (S).CoGrothendieck}, (x ⟶ y) →
      ((⟨x.base, x.fiber.2⟩ : P.CoGrothendieck) ⟶ ⟨y.base, y.fiber.2⟩) :=
    fun g => ⟨g.base, g.fiber.2⟩
  have q_inj : ∀ {x y : (S).CoGrothendieck} (g g' : x ⟶ y), q g = q g' → g = g' := by
    intro x y g g' hq
    obtain ⟨gb, gf⟩ := g
    obtain ⟨gb', gf'⟩ := g'
    rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hq with ⟨hb, hf⟩
    change gb = gb' at hb
    subst hb
    have hf' : gf.2 = gf'.2 := by simpa [q] using hf
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
    apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    · exact hf'
  have q_map : ∀ {a b : (D).CoGrothendieck} (f : a ⟶ b),
      q (scalarDomainComparison.map f) = (totalStackComparison P).map ((map prE).map f) := by
    intro a b f
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
    rfl
  have eq_of_U_eq : ∀ {a b : (D).CoGrothendieck} (f g : a ⟶ b),
      (map prE).map f = (map prE).map g → f = g := by
    intro a b f g hU
    obtain ⟨fbase, ffiber⟩ := f
    obtain ⟨gbase, gfiber⟩ := g
    have hU' := hU
    rw [gen, gen] at hU'
    rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hU' with ⟨hb, hfib⟩
    dsimp at hb
    subst gbase
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id] at hfib ⊢
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · apply CategoryTheory.Prod.hom_ext
      · exact Subsingleton.elim _ _
      · have hw :
            ((scalarProdSnd R X).app ⟨op a.base⟩).toFunctor.map ffiber.fst ≫
                (((D).map fbase.op.toLoc).toFunctor.obj b.fiber).iso.hom =
              ((scalarProdSnd R X).app ⟨op a.base⟩).toFunctor.map gfiber.fst ≫
                (((D).map fbase.op.toLoc).toFunctor.obj b.fiber).iso.hom := by
          rw [CategoryTheory.Limits.CategoricalPullback.Hom.w ffiber,
            CategoryTheory.Limits.CategoricalPullback.Hom.w gfiber, hfib]
        exact (CategoryTheory.cancel_mono _).mp hw
    · exact hfib
  constructor
  · refine ⟨fun {X Y} g => ?_⟩
    obtain ⟨Ta, fiberA⟩ := X
    change CategoryTheory.Limits.CategoricalPullback
        ((scalarProdSnd R X).app ⟨op Ta⟩).toFunctor
        ((totalStackProj P).app ⟨op Ta⟩).toFunctor at fiberA
    obtain ⟨xA, yA, eA⟩ := fiberA
    obtain ⟨σa, ξa⟩ := xA
    obtain ⟨ba, qa⟩ := yA
    obtain ⟨Tb, fiberB⟩ := Y
    change CategoryTheory.Limits.CategoricalPullback
        ((scalarProdSnd R X).app ⟨op Tb⟩).toFunctor
        ((totalStackProj P).app ⟨op Tb⟩).toFunctor at fiberB
    obtain ⟨xB, yB, eB⟩ := fiberB
    obtain ⟨σb, ξb⟩ := xB
    obtain ⟨bb, qb⟩ := yB
    obtain ⟨gbase, gfiber⟩ := g
    obtain ⟨fbase, ffiber⟩ := gbase
    obtain ⟨gσ, gp⟩ := gfiber
    let k₀ : (⟨Ta, ba⟩ : X.CoGrothendieck) ⟶ ⟨Ta, (X.map fbase.op.toLoc).toFunctor.obj bb⟩ :=
      (ι X Ta).map ffiber
    let c₀ : (⟨Ta, (X.map fbase.op.toLoc).toFunctor.obj bb⟩ : X.CoGrothendieck) ⟶ ⟨Tb, bb⟩ :=
      cartesianLift (F := X) bb fbase
    have hkb : k₀ ≫ c₀ =
        ({ base := fbase, fiber := ffiber } : (⟨Ta, ba⟩ : X.CoGrothendieck) ⟶ ⟨Tb, bb⟩) :=
      ι_map_comp_cartesianLift (G := X) fbase ffiber
    let fξ : ξa ⟶ (X.map fbase.op.toLoc).toFunctor.obj ξb :=
      eA.hom ≫ ffiber ≫ (X.map fbase.op.toLoc).toFunctor.map eB.inv
    let w : qa ⟶ (P.map k₀.op.toLoc).toFunctor.obj
        ((P.map c₀.op.toLoc).toFunctor.obj qb) :=
      gp ≫ pbEq hkb.symm qb ≫ (pbComp k₀ c₀ qb).hom
    let f₂ : (⟨ba, qa⟩ : (totalStack P).obj ⟨op Ta⟩) ⟶
        ((totalStack P).map fbase.op.toLoc).toFunctor.obj ⟨bb, qb⟩ :=
      ⟨ffiber, w⟩
    let f : (⟨Ta, ⟨(σa, ξa), ⟨ba, qa⟩, eA⟩⟩ : (D).CoGrothendieck) ⟶
        ⟨Tb, ⟨(σb, ξb), ⟨bb, qb⟩, eB⟩⟩ :=
      { base := fbase, fiber := ⟨(gσ, fξ), f₂, by
          rw [TauCeti.Stack.twoFiberProduct.map_obj_iso',
            TauCeti.Stack.twoFiberProduct.mapIso_hom]
          simp [scalarProdSnd, totalStackProj, Cat.Hom.isoMk, NatIso.ofComponents, Iso.refl]
          erw [Category.assoc, Category.assoc, Category.id_comp, Category.comp_id]
          have key : (X.map fbase.op.toLoc).toFunctor.map eB.inv ≫
              (X.map fbase.op.toLoc.as.toLoc).toFunctor.map eB.hom = 𝟙 _ := by
            erw [← Functor.map_comp, Iso.inv_hom_id]
            exact CategoryTheory.Functor.map_id _ _
          rw [key]
          erw [Category.comp_id]⟩ }
    refine ⟨f, ?_⟩
    apply q_inj
    rw [q_map, gen]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · exact hkb
    · change w ≫ (pbComp k₀ c₀ qb).inv = gp ≫ eqToHom _
      simp [w, Category.assoc]
  · refine ⟨fun {X Y} f g h => ?_⟩
    apply eq_of_U_eq
    apply hTf.map_injective
    rw [← q_map, ← q_map]
    exact congrArg q h

private theorem scalarDomainComparison_essSurj
    (hT : (totalStackComparison P).IsEquivalence) :
    (scalarDomainComparison : (D).CoGrothendieck ⥤ (S).CoGrothendieck).EssSurj := by
  obtain ⟨_, _, _⟩ := hT
  refine ⟨fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨U, v⟩ := y
    obtain ⟨T, b⟩ := U
    obtain ⟨σ, p⟩ := v
    exact ⟨T, ⟨⟨σ, b⟩, ⟨b, p⟩, Iso.refl b⟩⟩
  · obtain ⟨U, v⟩ := y
    obtain ⟨T, b⟩ := U
    obtain ⟨σ, p⟩ := v
    exact ⟨Iso.refl _⟩

@[blueprint "scalar_slice_domain_equivalence"]
theorem scalarDomainComparison_isEquivalence :
    (scalarDomainComparison : (D).CoGrothendieck ⥤ (S).CoGrothendieck).IsEquivalence := by
  have hT := totalStackComparison_isEquivalence P
  have hFF := scalarDomainComparison_fullFaithful (R := R) (X := X) (P := P) hT
  have hES := scalarDomainComparison_essSurj (R := R) (X := X) (P := P) hT
  exact ⟨hFF.2, hFF.1, hES⟩

end HodgeAtoms.Stack
