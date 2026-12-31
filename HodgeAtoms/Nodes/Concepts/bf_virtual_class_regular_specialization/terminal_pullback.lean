module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "mapT" => Pseudofunctor.CoGrothendieck.map
local notation "incl" => Pseudofunctor.CoGrothendieck.ι

set_option backward.isDefEq.respectTransparency false in
/-- On total categories a Cartesian square lifts vertical comparisons and
vertical arrows, with the comparison equation preserved. -/
private theorem vertical_pair_lift {A B C D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A B} {p : StackInGroupoids.Hom A C}
    {q : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian k p q t) :
    ∃ N : mapT k ⋙ mapT q ≅ mapT p ⋙ mapT t,
      (∀ x, (N.hom.app x).base = 𝟙 _) ∧
      (∀ (d : B.toSchPseudofunctor.CoGrothendieck)
        (z : C.toSchPseudofunctor.obj ⟨op d.base⟩)
        (e : (mapT q).obj d ⟶ (mapT t).obj ⟨d.base, z⟩), e.base = 𝟙 d.base →
        ∃ (x : A.toSchPseudofunctor.obj ⟨op d.base⟩)
          (a : d ⟶ (mapT k).obj ⟨d.base, x⟩)
          (b : (⟨d.base, z⟩ : C.toSchPseudofunctor.CoGrothendieck) ⟶ (mapT p).obj ⟨d.base, x⟩),
          a.base = 𝟙 d.base ∧ b.base = 𝟙 d.base ∧
          (mapT q).map a ≫ N.hom.app ⟨d.base, x⟩ = e ≫ (mapT t).map b) ∧
      ∀ (V : Scheme.{u}) (x y : A.toSchPseudofunctor.obj ⟨op V⟩)
        (a : (mapT k).obj ⟨V,x⟩ ⟶ (mapT k).obj ⟨V,y⟩)
        (b : (mapT p).obj ⟨V,x⟩ ⟶ (mapT p).obj ⟨V,y⟩),
        a.base = 𝟙 V → b.base = 𝟙 V →
        (mapT q).map a ≫ N.hom.app ⟨V,y⟩ = N.hom.app ⟨V,x⟩ ≫ (mapT t).map b →
        ∃ f : (⟨V,x⟩ : A.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V,y⟩,
          f.base = 𝟙 V ∧ (mapT k).map f = a ∧ (mapT p).map f = b := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  obtain ⟨N, hn⟩ := exists_iso_map_comp k q p t cell
  refine ⟨N, fun x => congrArg (fun f => f.base) (hn x), ?_, ?_⟩
  · intro d z e he
    obtain ⟨e', rfl⟩ := exists_ι_map_of_base_eq_id e he
    have := D.isGroupoid d.base
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q t k p cell).app
      ⟨op d.base⟩).toFunctor
    have : L.IsEquivalence := hcell (op d.base)
    let y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} q t (op d.base) :=
      ⟨d.fiber, z, asIso e'⟩
    let i := (L.objObjPreimageIso y).inv
    refine ⟨L.objPreimage y, (incl B.toSchPseudofunctor d.base).map i.fst,
      (incl C.toSchPseudofunctor d.base).map i.snd, rfl, rfl, ?_⟩
    have h₁ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q d.base i.fst
    have h₂ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t d.base i.snd
    refine (congrArg₂ (· ≫ ·) h₁ (hn ⟨d.base, L.objPreimage y⟩)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
    exact ((incl D.toSchPseudofunctor d.base).map_comp _ _).symm.trans
      ((congrArg (incl D.toSchPseudofunctor d.base).map i.w).trans
        ((incl D.toSchPseudofunctor d.base).map_comp _ _))
  · intro V x y a b ha hb hw
    obtain ⟨a', rfl⟩ := exists_ι_map_of_base_eq_id a ha
    obtain ⟨b', rfl⟩ := exists_ι_map_of_base_eq_id b hb
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q t k p cell).app
      ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hcell (op V)
    have h₁ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι q V a'
    have h₂ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t V b'
    have he : (q.app ⟨op V⟩).toFunctor.map a' ≫ (cell.hom.as.app ⟨op V⟩).toNatTrans.app y =
        (cell.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (t.app ⟨op V⟩).toFunctor.map b' := by
      apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
        (F := D.toSchPseudofunctor) V).map_injective
      refine ((incl D.toSchPseudofunctor V).map_comp _ _).trans
        (Eq.trans ?_ ((incl D.toSchPseudofunctor V).map_comp _ _).symm)
      exact (congrArg₂ (· ≫ ·) h₁ (hn ⟨V,y⟩)).symm.trans
        (hw.trans (congrArg₂ (· ≫ ·) (hn ⟨V,x⟩) h₂))
    let m : L.obj x ⟶ L.obj y :=
      ({ fst := a', snd := b', w := he } : Limits.CategoricalPullback.Hom _ _)
    obtain ⟨g, hg⟩ := L.map_surjective m
    have hfst : (k.app ⟨op V⟩).toFunctor.map g = a' :=
      congrArg Limits.CategoricalPullback.Hom.fst hg
    exact ⟨(incl A.toSchPseudofunctor V).map g, rfl,
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι k V g).trans
        (congrArg (incl B.toSchPseudofunctor V).map hfst),
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p V g).trans
        (congrArg (incl C.toSchPseudofunctor V).map (congrArg Limits.CategoricalPullback.Hom.snd hg))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a 2-pullback takes a terminal chart arrow for the
left projection to a terminal chart arrow for the right projection. -/
theorem regularSpecialization_terminalPullback {A B C D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A B} {p : StackInGroupoids.Hom A C}
    {q : StackInGroupoids.Hom B D} {t : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian k p q t) :
    ∃ N : mapT k ⋙ mapT q ≅ mapT p ⋙ mapT t,
      (∀ x, (N.hom.app x).base = 𝟙 _) ∧
      ∀ (n : A.toSchPseudofunctor.CoGrothendieck) (j : C.toSchPseudofunctor.CoGrothendieck)
        (c : (mapT p).obj n ⟶ j), Nonempty (IsTerminal (CostructuredArrow.mk c)) →
        Nonempty (IsTerminal (CostructuredArrow.mk (N.hom.app n ≫ (mapT t).map c) :
          CostructuredArrow (mapT q) ((mapT t).obj j))) := by
  obtain ⟨N, hn, ho, hf⟩ := vertical_pair_lift h
  refine ⟨N, hn, fun n j c hc => (terminal_arrow_iff (ν := q) (a := (mapT k).obj n) _).2 ?_⟩
  intro d γ
  let z := Pseudofunctor.CoGrothendieck.domainCartesianLift j.fiber γ.base
  let r : z ⟶ j := Pseudofunctor.CoGrothendieck.cartesianLift j.fiber γ.base
  obtain ⟨e, he, er⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    γ ((mapT t).map r) (𝟙 d.base) (Category.id_comp _)
  obtain ⟨x, a, b, ha, hb, hw⟩ := ho d z.fiber e he
  let X : A.toSchPseudofunctor.CoGrothendieck := ⟨d.base,x⟩
  have hi : IsIso b := by
    obtain ⟨b', h'⟩ := exists_ι_map_of_base_eq_id b hb
    have := C.isGroupoid d.base
    rw [← h']
    infer_instance
  have ai : IsIso a := by
    obtain ⟨a', h'⟩ := exists_ι_map_of_base_eq_id a ha
    have := B.isGroupoid d.base
    rw [← h']
    infer_instance
  let m : (mapT p).obj X ⟶ j := inv b ≫ r
  have bm : b ≫ m = r := IsIso.hom_inv_id_assoc _ _
  have eq : (mapT q).map a ≫ N.hom.app X ≫ (mapT t).map m = γ := by
    rw [← Category.assoc, hw, Category.assoc, ← Functor.map_comp, bm, er]
  obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff c).1 hc X m
  refine ⟨a ≫ (mapT k).map δ, ?_, fun ε hε => ?_⟩
  · change (mapT q).map (a ≫ (mapT k).map δ) ≫ N.hom.app n ≫ (mapT t).map c = γ
    have nat : (mapT q).map ((mapT k).map δ) ≫ N.hom.app n =
        N.hom.app X ≫ (mapT t).map ((mapT p).map δ) := N.hom.naturality δ
    have E := congrArg (fun g => g ≫ (mapT t).map c) nat
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hδ] at E
    rw [Functor.map_comp, Category.assoc, E, eq]
  let l := inv a ≫ ε
  have al : a ≫ l = ε := IsIso.hom_inv_id_assoc _ _
  have wl : (mapT q).map l ≫ N.hom.app n ≫ (mapT t).map c =
      N.hom.app X ≫ (mapT t).map m := by
    apply (cancel_epi ((mapT q).map a)).mp
    rw [← Category.assoc, ← Functor.map_comp, al, eq]
    exact hε
  have hl : l.base ≫ c.base = m.base := by
    have w : l.base ≫ (N.hom.app n).base ≫ c.base = (N.hom.app X).base ≫ m.base :=
      congrArg (fun u => u.base) wl
    rw [hn, hn] at w
    change l.base ≫ 𝟙 n.base ≫ c.base = 𝟙 d.base ≫ m.base at w
    rw [Category.id_comp] at w
    exact (congrArg (l.base ≫ ·) (Category.id_comp c.base).symm).trans w
  let Y := Pseudofunctor.CoGrothendieck.domainCartesianLift n.fiber l.base
  let ρ : Y ⟶ n := Pseudofunctor.CoGrothendieck.cartesianLift n.fiber l.base
  obtain ⟨a', ha', wa⟩ := StackBigFlatSite.factor_over B.toSchPseudofunctor B.isGroupoid
    l ((mapT k).map ρ) (𝟙 d.base) (Category.id_comp _)
  obtain ⟨b', hb', wb⟩ := StackBigFlatSite.factor_over C.toSchPseudofunctor C.isGroupoid
    m ((mapT p).map ρ ≫ c) (𝟙 d.base) ((Category.id_comp _).trans hl)
  have w : (mapT q).map a' ≫ N.hom.app Y = N.hom.app X ≫ (mapT t).map b' := by
    apply eq_of_comp_eq_of_base_eq D.toSchPseudofunctor D.isGroupoid _ _
      ((mapT t).map ((mapT p).map ρ ≫ c))
    · change a'.base ≫ (N.hom.app Y).base = (N.hom.app X).base ≫ b'.base
      rw [ha', hb', hn, hn]
      rfl
    · rw [Category.assoc, Category.assoc, ← Functor.map_comp, wb, Functor.map_comp,
        ← Category.assoc (N.hom.app Y),
        ← show (mapT q).map ((mapT k).map ρ) ≫ N.hom.app n =
          N.hom.app Y ≫ (mapT t).map ((mapT p).map ρ) from N.hom.naturality ρ,
        Category.assoc, ← Category.assoc, ← Functor.map_comp, wa, wl]
  obtain ⟨f, -, fa, fb⟩ := hf d.base x Y.fiber a' b' ha' hb' w
  have fd : f ≫ ρ = δ := hu _ (by
    change (mapT p).map (f ≫ ρ) ≫ c = m
    exact ((congrArg (· ≫ c) ((mapT p).map_comp f ρ)).trans (Category.assoc _ _ _)).trans
      ((congrArg (· ≫ (mapT p).map ρ ≫ c) fb).trans wb))
  have E : (mapT k).map δ = l := (congrArg (mapT k).map fd.symm).trans
    (((mapT k).map_comp f ρ).trans ((congrArg (· ≫ (mapT k).map ρ) fa).trans wa))
  exact al.symm.trans (congrArg (a ≫ ·) E.symm)
end HodgeAtoms.Stack
