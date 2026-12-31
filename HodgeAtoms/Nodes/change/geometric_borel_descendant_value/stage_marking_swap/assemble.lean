module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.compare
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.conjugate
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.rewrite
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.base
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    (α : A.action ⟶ A.action) (K : F.val ⟶ F.val)

theorem mixedSwap_section_rho {M : SchPseudofunctor.{0}} (r : M ⟶ M)
    (W : M.CoGrothendieck ⥤ StackActionQuotientTotal T A)
    (i : map r ⋙ W ≅ W ⋙ stackActionQuotientTotalMap T α)
    (hi : ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b) :
  let H := quotientSlice (T).X (Over.mk (𝟙 S))
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  ∀ (t : H.CoGrothendieck)
    (d₀ : ∀ x : M.CoGrothendieck, x.base ⟶ t.base.left)
    (_hd : ∀ x, d₀ ((map r).obj x) = d₀ x)
    (ρ : R ⟶ (Functor.const _).obj t),
    (∀ x, (totalProj H).IsHomLift (d₀ x) (ρ.app x)) →
    ∃ ρ' : R ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj H).IsHomLift (d₀ x) (ρ'.app x)) ∧
      ∀ x, ρ'.app x = (i.inv.app x).base ≫ ρ.app ((map r).obj x) := by
  intro H R t d₀ hd ρ hρ
  let j : map r ⋙ R ≅ R :=
    Functor.isoWhiskerRight i (Pseudofunctor.CoGrothendieck.forget _)
  let ρ' : R ⟶ (Functor.const _).obj t := j.inv ≫ Functor.whiskerLeft (map r) ρ
  choose B hB using hi
  have hρ' : ∀ x, (totalProj H).IsHomLift (d₀ x) (ρ'.app x) := by
    intro x
    have h := hρ ((map r).obj x)
    rw [hd] at h
    refine mixedSwap_section_lift (totalProj H) (j.app x) (congrArg Over.left (B x)) ?_ _ _ h
    exact (congrArg CommaMorphism.left (hB x)).trans (eqToHom_map (Over.forget S) (B x))
  exact ⟨ρ', hρ', fun _ => rfl⟩

theorem mixedSwap_whisker_section {C M D H : Type*}
    [Category* C] [Category* M] [Category* D] [Category* H]
    (l : C ⥤ C) (z : C ⥤ M) (R : M ⥤ D) (B E : D ⥤ H) (π : E ⟶ B)
    (s : (z ⋙ R) ⋙ B ⟶ (z ⋙ R) ⋙ E)
    (hs : s ≫ Functor.whiskerLeft (z ⋙ R) π = 𝟙 _) :
    ∃ u : ((l ⋙ z) ⋙ R) ⋙ B ⟶ ((l ⋙ z) ⋙ R) ⋙ E,
      u ≫ Functor.whiskerLeft ((l ⋙ z) ⋙ R) π = 𝟙 _ ∧ ∀ x, u.app x = s.app (l.obj x) := by
  refine ⟨Functor.whiskerLeft l s, ?_, fun _ => rfl⟩
  apply NatTrans.ext
  funext x
  exact NatTrans.congr_app hs (l.obj x)

theorem mixedSwap_section_cover
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val)
    {C M : Type*} [Category* C] [Category* M]
    (l : C ⥤ C) (z : C ⥤ M) (r : M ⥤ M) (hJ : l ⋙ z = z ⋙ r) (W : M ⥤ StackActionQuotientTotal T A)
    (i : r ⋙ W ≅ W ⋙ stackActionQuotientTotalMap T α)
    (hi : ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b)
    (GX : C ⥤ F.val.CoGrothendieck) (D : C → Scheme.{0})
    (hX : ∀ x, (GX.obj x).base.left = D x)
    (χ : ∀ x, (W.obj (z.obj (l.obj x))).base.base.left ⟶ D x)
    (χ' : ∀ x, (W.obj (z.obj x)).base.base.left ⟶ D x)
    (hw : ∀ x, ∃ b, χ x = eqToHom b) (hy : ∀ x, ∃ b, χ' x = eqToHom b) :
    let H := quotientSlice (T).X (Over.mk (𝟙 S))
    let B := Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace T ⋙ Mod.forget (D := Over S) (T).X
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let R' := z ⋙ R
    ∀ (t : H.CoGrothendieck) (u u' : ∀ x, D x ⟶ (E.obj t).left) (_hu : ∀ x, u x = u' x)
      (ρ ρ' : ∀ x, R.obj x ⟶ t) (_hr : ∀ x, ρ' x = (i.inv.app x).base ≫ ρ (r.obj x))
      (s : (z ⋙ R) ⋙ B ⟶ (z ⋙ R) ⋙ E),
    s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection T) = 𝟙 _ →
    (∀ x, (s.app (l.obj x) ≫ E.map (ρ (z.obj (l.obj x)))).left = χ x ≫ u x ∧
      ∃ e : (⟨(W.obj (z.obj (l.obj x))).base.base, coherentEquivariantMap_at T A _ _ (s.app (l.obj x))
        (W.obj (z.obj (l.obj x))).fiber⟩ : F.val.CoGrothendieck) ≅ GX.obj x,
        e.hom.base.left = χ x ≫ eqToHom (hX x).symm) →
    ∃ s' : R' ⋙ B ⟶ R' ⋙ E,
      s' ≫ Functor.whiskerLeft R' (torsorTotalProjection T) = 𝟙 _ ∧
      ∀ x, (s'.app x ≫ E.map (ρ' (z.obj x))).left = χ' x ≫ u' x ∧
      ∃ e : (⟨(W.obj (z.obj x)).base.base, coherentEquivariantMap_at T A _ _ (s'.app x)
        (W.obj (z.obj x)).fiber⟩ : F.val.CoGrothendieck) ≅ (map K).obj (GX.obj x),
        e.hom.base.left = χ' x ≫ eqToHom (hX x).symm := by
  intro H B E R R' t u u' hu ρ ρ' hr s hs hv
  obtain ⟨s₀, hs₀, he⟩ := mixedSwap_whisker_section l z R B E (torsorTotalProjection T) s hs
  refine mixedSwap_section_rewrite F A α K hK (l ⋙ z) z r hJ W i hi GX D hX χ χ' hw hy
    t u u' hu ρ ρ' hr s₀ hs₀ ?_
  intro x
  rw [he]
  exact hv x

/-- Transport of a marked section and its value through postcomposition by a coherent action map. -/
theorem mixedSwap_section_assemble
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val)
    {U M : SchPseudofunctor.{0}} (l : U ⟶ U) (z₀ : U ⟶ M) (r : M ⟶ M)
    (hl : l.vcomp z₀ = z₀.vcomp r)
    (W : M.CoGrothendieck ⥤ StackActionQuotientTotal T A)
    (i : map r ⋙ W ≅ W ⋙ stackActionQuotientTotalMap T α)
    (hi : ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b) :
  let H := quotientSlice (T).X (Over.mk (𝟙 S))
  let z := map z₀
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let E := torsorTotalSpace T ⋙ Mod.forget (D := Over S) (T).X
  ∀ (t : H.CoGrothendieck)
    (d₀ : ∀ x : M.CoGrothendieck, x.base ⟶ t.base.left)
    (_hd : ∀ x, d₀ ((map r).obj x) = d₀ x)
    (u₀ : ∀ x : U.CoGrothendieck, x.base ⟶ (E.obj t).left)
    (hu : ∀ x, u₀ ((map l).obj x) = u₀ x)
    (χ : ∀ x, (W.obj (z.obj x)).base.base.left ⟶ x.base)
    (hc : ∀ x, ∃ b, χ x = eqToHom b)
    (GX : U.CoGrothendieck ⥤ F.val.CoGrothendieck)
    (hX : ∀ x, (GX.obj x).base.left = x.base)
    (ρs : R ⟶ (Functor.const _).obj t)
    (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
    (∀ x, (totalProj H).IsHomLift (d₀ x) (ρs.app x)) →
    sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection T) = 𝟙 _ →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
        let y := coherentEquivariantMap_at T A ((torsorTotalSpace T).obj w.base) V
          (sectionMap.app x) w.fiber
        u.left = χ x ≫ u₀ x ∧
        (∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck F.val) ≅ GX.obj x,
          e.hom.base.left = χ x ≫ eqToHom (hX x).symm)) →
    let GX := map l ⋙ GX ⋙ map K
    let hX : ∀ x, (GX.obj x).base.left = x.base := fun x => hX ((map l).obj x)
    ∃ (ρs : R ⟶ (Functor.const _).obj t)
    (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
    (∀ x, (totalProj H).IsHomLift (d₀ x) (ρs.app x)) ∧
    sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection T) = 𝟙 _ ∧
      ∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
        let y := coherentEquivariantMap_at T A ((torsorTotalSpace T).obj w.base) V
          (sectionMap.app x) w.fiber
        u.left = χ x ≫ u₀ x ∧
        (∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck F.val) ≅ GX.obj x,
          e.hom.base.left = χ x ≫ eqToHom (hX x).symm) := by
  intro H z R E t d₀ hd u₀ hu χ hc GX hX ρ s hρ hs hv
  obtain ⟨ρ', hρ', hr⟩ := mixedSwap_section_rho F A α r W i hi t d₀ hd ρ hρ
  have hJ : map l ⋙ z = z ⋙ map r := by
    unfold z
    rw [← Pseudofunctor.CoGrothendieck.map_comp_eq, ← Pseudofunctor.CoGrothendieck.map_comp_eq]
    exact congrArg map hl
  obtain ⟨s', hs', hv'⟩ := mixedSwap_section_cover F A α K hK (map l) z (map r) hJ W i hi
    (map l ⋙ GX) (fun x => x.base) (fun x => hX ((map l).obj x))
    (fun x => χ ((map l).obj x)) χ (fun x => hc ((map l).obj x)) hc t
    (fun x => u₀ ((map l).obj x)) u₀ hu ρ.app ρ'.app hr s hs (fun x => hv ((map l).obj x))
  exact ⟨ρ', s', hρ', hs', hv'⟩

end HodgeAtoms
