module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Cartesian squares over schemes in terms of arrows of test points

A 2-Cartesian square with bottom corners schemes gives an arrow of test points which is terminal
among the arrows to the object classified by the bottom map.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The test point of a scheme stack given by a morphism. -/
private abbrev pt {P V : Scheme.{u}} (p : V ⟶ P) :
    (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
  ⟨V, show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p⟩⟩⟩

/-- The arrow between test points of a scheme stack given by a morphism of schemes. -/
private def ptHom {P V W : Scheme.{u}} (p : V ⟶ P) (w : W ⟶ P) (f : V ⟶ W) (h : f ≫ w = p) :
    pt p ⟶ pt w :=
  ⟨f, eqToHom (congrArg (fun k => (⟨⟨k⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ P)))) h.symm)⟩

/-- Fibrewise form of a 2-Cartesian square whose bottom corners are schemes. -/
private theorem exists_fibre_data {P T : Scheme.{u}} {D Z : StackInGroupoids.{u}}
    {a : StackInGroupoids.Hom (schemeStack P) D} {q : P ⟶ T} {ν : StackInGroupoids.Hom D Z}
    {t : StackInGroupoids.Hom (schemeStack T) Z} (h : IsTwoCartesian a (schemeStackMap q) ν t) :
    ∃ N : Pseudofunctor.CoGrothendieck.map a ⋙ Pseudofunctor.CoGrothendieck.map ν ≅
        Pseudofunctor.CoGrothendieck.map (schemeStackMap q) ⋙ Pseudofunctor.CoGrothendieck.map t,
      (∀ x, (N.hom.app x).base = 𝟙 _) ∧
      (∀ (d : D.toSchPseudofunctor.CoGrothendieck) (z : d.base ⟶ T)
        (e : (Pseudofunctor.CoGrothendieck.map ν).obj d ⟶
          (Pseudofunctor.CoGrothendieck.map t).obj (pt z)), e.base = 𝟙 _ →
        ∃ (p : d.base ⟶ P) (hp : p ≫ q = z)
          (k : d ⟶ (Pseudofunctor.CoGrothendieck.map a).obj (pt p)), k.base = 𝟙 _ ∧
          (Pseudofunctor.CoGrothendieck.map ν).map k ≫ N.hom.app (pt p) =
            e ≫ (Pseudofunctor.CoGrothendieck.map t).map
              (ptHom z (p ≫ q) (𝟙 _) ((Category.id_comp _).trans hp))) ∧
      ∀ {V : Scheme.{u}} (p p' : V ⟶ P) (hq : p' ≫ q = p ≫ q)
        (k : (Pseudofunctor.CoGrothendieck.map a).obj (pt p) ⟶
          (Pseudofunctor.CoGrothendieck.map a).obj (pt p')), k.base = 𝟙 _ →
        (Pseudofunctor.CoGrothendieck.map ν).map k ≫ N.hom.app (pt p') =
          N.hom.app (pt p) ≫ (Pseudofunctor.CoGrothendieck.map t).map
            (ptHom (p ≫ q) (p' ≫ q) (𝟙 _) ((Category.id_comp _).trans hq)) →
        ∃ hp : p' = p, k = (Pseudofunctor.CoGrothendieck.map a).map
          (ptHom p p' (𝟙 _) ((Category.id_comp _).trans hp)) := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  let ν' := Pseudofunctor.CoGrothendieck.map ν
  obtain ⟨N, hn⟩ := exists_iso_map_comp a ν (schemeStackMap q) t cell
  refine ⟨N, fun x => congrArg (fun f => f.base) (hn x), ?_, ?_⟩
  · intro d z e he
    obtain ⟨e', rfl⟩ := exists_ι_map_of_base_eq_id e he
    have := Z.isGroupoid d.base
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν t a (schemeStackMap q) cell).app
      ⟨op d.base⟩).toFunctor
    have : L.IsEquivalence := hcell (op d.base)
    let y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} ν t (op d.base) :=
      ⟨d.fiber, show ULift.{u + 1} (Discrete (d.base ⟶ T)) from ⟨⟨z⟩⟩, asIso e'⟩
    let i := (L.objObjPreimageIso y).inv
    let p : d.base ⟶ P := (L.objPreimage y).down.as
    have hp : p ≫ q = z := (Discrete.eq_of_hom i.snd).symm
    refine ⟨p, hp, (Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor d.base).map i.fst, rfl, ?_⟩
    have h₁ : ν'.map ((Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor d.base).map i.fst) =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map
          ((ν.app ⟨op d.base⟩).toFunctor.map i.fst) :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι ν d.base i.fst
    have h₂ : (Pseudofunctor.CoGrothendieck.map t).map
        (ptHom z (p ≫ q) (𝟙 _) ((Category.id_comp _).trans hp)) =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map
          ((t.app ⟨op d.base⟩).toFunctor.map i.snd) :=
      (congrArg (Pseudofunctor.CoGrothendieck.map t).map (schemeStack_arrow_ext
        (ptHom z (p ≫ q) (𝟙 _) ((Category.id_comp _).trans hp))
        ((Pseudofunctor.CoGrothendieck.ι (schemeStack T).toSchPseudofunctor d.base).map i.snd)
        rfl)).trans (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t d.base i.snd)
    refine (congrArg₂ (· ≫ ·) h₁ (hn (pt p))).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂.symm))
    exact ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map i.w).trans
        ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map_comp _ _))
  · intro V p p' hq k hk hkN
    obtain ⟨k', rfl⟩ := exists_ι_map_of_base_eq_id k hk
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν t a (schemeStackMap q) cell).app
      ⟨op V⟩).toFunctor
    have : L.IsEquivalence := hcell (op V)
    let S := (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩
    let o : (V ⟶ T) → S := fun w => show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨w⟩⟩
    let s : o (p ≫ q) ⟶ o (p' ≫ q) := eqToHom (congrArg o hq.symm)
    have h₁ : ν'.map ((Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor V).map k') =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor V).map
          ((ν.app ⟨op V⟩).toFunctor.map k') :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι ν V k'
    have h₂ : (Pseudofunctor.CoGrothendieck.map t).map
        (ptHom (p ≫ q) (p' ≫ q) (𝟙 _) ((Category.id_comp _).trans hq)) =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor V).map
          ((t.app ⟨op V⟩).toFunctor.map s) :=
      (congrArg (Pseudofunctor.CoGrothendieck.map t).map (schemeStack_arrow_ext
        (ptHom (p ≫ q) (p' ≫ q) (𝟙 _) ((Category.id_comp _).trans hq))
        ((Pseudofunctor.CoGrothendieck.ι (schemeStack T).toSchPseudofunctor V).map s)
        rfl)).trans (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t V s)
    have hw : (ν.app ⟨op V⟩).toFunctor.map k' ≫ (cell.hom.as.app ⟨op V⟩).toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p'⟩⟩) =
        (cell.hom.as.app ⟨op V⟩).toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p⟩⟩) ≫
          (t.app ⟨op V⟩).toFunctor.map s := by
      apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := Z.toSchPseudofunctor) V).map_injective
      refine ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor V).map_comp _ _).trans
        (Eq.trans ?_ ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor V).map_comp _ _).symm)
      exact (congrArg₂ (· ≫ ·) h₁ (hn (pt p'))).symm.trans
        (hkN.trans (congrArg₂ (· ≫ ·) (hn (pt p)) h₂))
    let m : L.obj (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p⟩⟩) ⟶
        L.obj (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p'⟩⟩) :=
      ({ fst := k', snd := s, w := hw } : Limits.CategoricalPullback.Hom _ _)
    obtain ⟨g, hg⟩ := L.map_surjective m
    have hp : p' = p := (Discrete.eq_of_hom g).symm
    refine ⟨hp, ?_⟩
    have hfst : k' = (a.app ⟨op V⟩).toFunctor.map g :=
      (congrArg Limits.CategoricalPullback.Hom.fst hg).symm
    exact (congrArg (Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor V).map hfst).trans
      ((Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι a V g).symm.trans
        (congrArg (Pseudofunctor.CoGrothendieck.map a).map (schemeStack_arrow_ext _ _ rfl)))

/-- **A 2-Cartesian square over schemes as a terminal arrow.** If the square with top `a : P ⟶ D`, left
edge a morphism of schemes `q : P ⟶ T`, right edge `ν` and bottom `t : T ⟶ Z` is 2-Cartesian, there is
an arrow over `q` from the image under `ν` of the object classified by `a` to the object classified by
`t` through which each arrow from an image `ν(d)` factors uniquely. -/
theorem IsTwoCartesian.exists_terminal_arrow {P T : Scheme.{u}} {D Z : StackInGroupoids.{u}}
    {a : StackInGroupoids.Hom (schemeStack P) D} {q : P ⟶ T} {ν : StackInGroupoids.Hom D Z}
    {t : StackInGroupoids.Hom (schemeStack T) Z} (h : IsTwoCartesian a (schemeStackMap q) ν t) :
    ∃ c : (Pseudofunctor.CoGrothendieck.map ν).obj (schemePointObject a) ⟶ schemePointObject t,
      c.base = q ∧ Nonempty (Limits.IsTerminal (CostructuredArrow.mk c)) := by
  obtain ⟨N, hN, hex, hun⟩ := exists_fibre_data h
  let A := Pseudofunctor.CoGrothendieck.map a
  let V := Pseudofunctor.CoGrothendieck.map ν
  let τ := Pseudofunctor.CoGrothendieck.map t
  let ηP : (schemeStack P).toSchPseudofunctor.CoGrothendieck := pt (𝟙 P)
  let ηT : (schemeStack T).toSchPseudofunctor.CoGrothendieck := pt (𝟙 T)
  let κ := Pseudofunctor.CoGrothendieck.map (schemeStackMap q)
  let μ : ∀ {W : Scheme.{u}} (p : W ⟶ P), κ.obj (pt p) ⟶ ηT := fun {W} p =>
    ptHom (p ≫ q) (𝟙 T) (p ≫ q) (Category.comp_id _)
  let c : V.obj (A.obj ηP) ⟶ τ.obj ηT := N.hom.app ηP ≫ τ.map (μ (𝟙 P))
  let l : ∀ {W : Scheme.{u}} (p : W ⟶ P), pt p ⟶ ηP := fun {W} p =>
    ptHom p (𝟙 P) p (Category.comp_id _)
  have hc : ∀ {W : Scheme.{u}} (p : W ⟶ P),
      V.map (A.map (l p)) ≫ c = N.hom.app (pt p) ≫ τ.map (μ p) := by
    intro W p
    have h₁ : V.map (A.map (l p)) ≫ N.hom.app ηP = N.hom.app (pt p) ≫ τ.map (κ.map (l p)) :=
      N.hom.naturality (l p)
    have h₂ : κ.map (l p) ≫ μ (𝟙 P) = μ p := schemeStack_arrow_ext _ _
      (congrArg (p ≫ ·) (Category.id_comp q))
    calc V.map (A.map (l p)) ≫ c = (V.map (A.map (l p)) ≫ N.hom.app ηP) ≫ τ.map (μ (𝟙 P)) :=
          (Category.assoc _ _ _).symm
      _ = (N.hom.app (pt p) ≫ τ.map (κ.map (l p))) ≫ τ.map (μ (𝟙 P)) :=
          congrArg (· ≫ τ.map (μ (𝟙 P))) h₁
      _ = N.hom.app (pt p) ≫ τ.map (κ.map (l p)) ≫ τ.map (μ (𝟙 P)) := Category.assoc _ _ _
      _ = N.hom.app (pt p) ≫ τ.map (μ p) :=
          congrArg (N.hom.app (pt p) ≫ ·) ((τ.map_comp _ _).symm.trans (congrArg τ.map h₂))
  have hcb : c.base = q := by
    change (N.hom.app ηP).base ≫ 𝟙 P ≫ q = q
    rw [hN ηP]
    exact (Category.id_comp _).trans (Category.id_comp _)
  have hfac : ∀ (d : D.toSchPseudofunctor.CoGrothendieck) (γ : V.obj d ⟶ τ.obj ηT),
      ∃! δ : d ⟶ A.obj ηP, V.map δ ≫ c = γ := by
    intro d γ
    have split : ∀ δ : d ⟶ A.obj ηP, ∃ k : d ⟶ A.obj (pt δ.base),
        k.base = 𝟙 _ ∧ k ≫ A.map (l δ.base) = δ := fun δ =>
      StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid δ (A.map (l δ.base))
        (𝟙 _) (Category.id_comp _)
    let z : d.base ⟶ T := γ.base
    let lz : pt z ⟶ ηT := ptHom z (𝟙 T) z (Category.comp_id _)
    obtain ⟨e, heb, he⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
      (W := V.obj d) (Y := τ.obj (pt z)) γ (τ.map lz) (𝟙 _) (Category.id_comp _)
    obtain ⟨p, hp, k, hk, hke⟩ := hex d z e heb
    have hz : ptHom z (p ≫ q) (𝟙 _) ((Category.id_comp _).trans hp) ≫ μ p = lz :=
      schemeStack_arrow_ext _ _ ((Category.id_comp _).trans hp)
    have hfirst : V.map (k ≫ A.map (l p)) ≫ c = γ :=
      calc V.map (k ≫ A.map (l p)) ≫ c = (V.map k ≫ V.map (A.map (l p))) ≫ c :=
            congrArg (· ≫ c) (V.map_comp _ _)
        _ = V.map k ≫ N.hom.app (pt p) ≫ τ.map (μ p) :=
            (Category.assoc _ _ _).trans (congrArg (V.map k ≫ ·) (hc p))
        _ = (e ≫ τ.map (ptHom z (p ≫ q) (𝟙 _) ((Category.id_comp _).trans hp))) ≫ τ.map (μ p) :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ.map (μ p)) hke)
        _ = e ≫ τ.map lz := (Category.assoc _ _ _).trans
            (congrArg (e ≫ ·) ((τ.map_comp _ _).symm.trans (congrArg τ.map hz)))
        _ = γ := he
    refine ⟨k ≫ A.map (l p), hfirst, ?_⟩
    · have key : ∀ δ δ' : d ⟶ A.obj ηP, V.map δ ≫ c = V.map δ' ≫ c → δ' = δ := by
        intro δ δ' hδ
        obtain ⟨k₁, hk₁, hk₁'⟩ := split δ
        obtain ⟨k₂, hk₂, hk₂'⟩ := split δ'
        let p₁ : d.base ⟶ P := δ.base
        let p₂ : d.base ⟶ P := δ'.base
        have hq : p₂ ≫ q = p₁ ≫ q := by
          have h₁ := congrArg (fun f => f.base) hδ
          have h₂ : δ.base ≫ c.base = δ'.base ≫ c.base := h₁
          rw [hcb] at h₂
          exact h₂.symm
        obtain ⟨j, hj, hjk⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor
          D.isGroupoid (𝟙 (A.obj (pt p₁))) k₁ (𝟙 _) ((Category.id_comp _).trans hk₁)
        have hj' : k₁ ≫ j = 𝟙 d := by
          refine eq_of_comp_eq_of_base_eq D.toSchPseudofunctor D.isGroupoid _ _ k₁ ?_ ?_
          · change k₁.base ≫ j.base = 𝟙 _
            rw [hj, hk₁]
            exact Category.id_comp _
          · exact (Category.assoc _ _ _).trans ((congrArg (k₁ ≫ ·) hjk).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm))
        let s : A.obj (pt p₁) ⟶ A.obj (pt p₂) := j ≫ k₂
        have hs : k₁ ≫ s = k₂ :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k₂) hj').trans (Category.id_comp _))
        have hsb : s.base = 𝟙 _ := by
          change j.base ≫ k₂.base = _
          rw [hj, hk₂]
          exact Category.id_comp _
        have hcomp : V.map s ≫ N.hom.app (pt p₂) = N.hom.app (pt p₁) ≫
            τ.map (ptHom (p₁ ≫ q) (p₂ ≫ q) (𝟙 _) ((Category.id_comp _).trans hq)) := by
          refine eq_of_comp_eq_of_base_eq Z.toSchPseudofunctor Z.isGroupoid _ _ (τ.map (μ p₂)) ?_ ?_
          · change s.base ≫ (N.hom.app (pt p₂)).base = (N.hom.app (pt p₁)).base ≫ 𝟙 _
            rw [hsb, hN, hN]
            rfl
          · have h₁ : ptHom (p₁ ≫ q) (p₂ ≫ q) (𝟙 _) ((Category.id_comp _).trans hq) ≫ μ p₂ = μ p₁ :=
              schemeStack_arrow_ext _ _ ((Category.id_comp _).trans hq)
            have h₂ : s ≫ A.map (l p₂) = j ≫ δ' :=
              (Category.assoc _ _ _).trans (congrArg (j ≫ ·) hk₂')
            have h₃ : A.map (l p₁) = j ≫ δ :=
              (Category.id_comp _).symm.trans ((congrArg (· ≫ A.map (l p₁)) hjk.symm).trans
                ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) hk₁')))
            calc (V.map s ≫ N.hom.app (pt p₂)) ≫ τ.map (μ p₂)
                = V.map s ≫ V.map (A.map (l p₂)) ≫ c :=
                  (Category.assoc _ _ _).trans (congrArg (V.map s ≫ ·) (hc p₂).symm)
              _ = V.map (j ≫ δ') ≫ c := (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ c) ((V.map_comp _ _).symm.trans (congrArg V.map h₂)))
              _ = V.map j ≫ V.map δ' ≫ c :=
                  (congrArg (· ≫ c) (V.map_comp _ _)).trans (Category.assoc _ _ _)
              _ = V.map j ≫ V.map δ ≫ c := congrArg (V.map j ≫ ·) hδ.symm
              _ = V.map (A.map (l p₁)) ≫ c := (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ c) ((V.map_comp _ _).symm.trans (congrArg V.map h₃.symm)))
              _ = N.hom.app (pt p₁) ≫ τ.map (μ p₁) := hc p₁
              _ = _ := (congrArg (N.hom.app (pt p₁) ≫ ·)
                  ((congrArg τ.map h₁.symm).trans (τ.map_comp _ _))).trans (Category.assoc _ _ _).symm
        obtain ⟨hp', hs'⟩ := hun p₁ p₂ hq s hsb hcomp
        have hl : ptHom p₁ p₂ (𝟙 _) ((Category.id_comp _).trans hp') ≫ l p₂ = l p₁ :=
          schemeStack_arrow_ext _ _ ((Category.id_comp _).trans hp')
        calc δ' = k₂ ≫ A.map (l p₂) := hk₂'.symm
          _ = (k₁ ≫ s) ≫ A.map (l p₂) := congrArg (· ≫ A.map (l p₂)) hs.symm
          _ = k₁ ≫ A.map (l p₁) := (Category.assoc _ _ _).trans (congrArg (k₁ ≫ ·)
              ((congrArg (· ≫ A.map (l p₂)) hs').trans
                ((A.map_comp _ _).symm.trans (congrArg A.map hl))))
          _ = δ := hk₁'
      exact fun δ hδ => key _ _ (hfirst.trans hδ.symm)
  refine ⟨c, hcb, ⟨Limits.IsTerminal.ofUniqueHom
    (fun Y => CostructuredArrow.homMk (hfac Y.left Y.hom).choose (hfac Y.left Y.hom).choose_spec.1)
    fun Y m => ?_⟩⟩
  exact CostructuredArrow.hom_ext _ _ ((hfac Y.left Y.hom).choose_spec.2 _ (CostructuredArrow.w m))

end HodgeAtoms.Stack
