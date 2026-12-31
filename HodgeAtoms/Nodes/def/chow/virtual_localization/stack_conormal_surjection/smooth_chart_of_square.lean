module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Charts of a closed immersion of stacks from charts of a base change

In a 2-Cartesian square of stacks, a chart of the base change of a closed immersion gives a chart of the
closed immersion, with the same closed immersion of schemes.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Every test point of a stack is the object classified by a morphism from its scheme. -/
theorem exists_schemePointObject_of_point {X : StackInGroupoids.{u}}
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (t : StackInGroupoids.Hom (schemeStack x.base) X) (m : x ⟶ schemePointObject t)
      (m' : schemePointObject t ⟶ x), m.base = 𝟙 _ ∧ m'.base = 𝟙 _ ∧ m ≫ m' = 𝟙 _ ∧
        m' ≫ m = 𝟙 _ := by
  obtain ⟨T, x⟩ := x
  let F := X.toSchPseudofunctor
  let t : StackInGroupoids.Hom (schemeStack T) X := (Pseudofunctor.yonedaPullback.{u + 1} F T).obj x
  let e := (Pseudofunctor.yonedaCounitIso.{u + 1} F T).app x
  let I := Pseudofunctor.CoGrothendieck.ι F T
  refine ⟨t, I.map e.inv, I.map e.hom, rfl, rfl, ?_, ?_⟩
  · exact (I.map_comp _ _).symm.trans ((congrArg I.map e.inv_hom_id).trans (I.map_id _))
  · exact (I.map_comp _ _).symm.trans ((congrArg I.map e.hom_inv_id).trans (I.map_id _))

/-- The component of the cell of a square of stacks lies over the identity. -/
theorem squareCellComponent_base {W F Z X : StackInGroupoids.{u}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ) (y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor) :
    (squareCellComponent pW f w pZ cell y).base = 𝟙 _ := by
  have h₁ : ((Pseudofunctor.CoGrothendieck.mapCompIso pW f).inv.app y).base = 𝟙 _ := rfl
  have h₂ : (totalModificationComponent cell y).hom.base = 𝟙 _ := rfl
  have h₃ : ((Pseudofunctor.CoGrothendieck.mapCompIso w pZ).hom.app y).base = 𝟙 _ := rfl
  exact (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₂ h₃)).trans
    ((Category.id_comp _).trans (Category.id_comp _))

/-- An arrow with the same base as a terminal arrow, whose base is a monomorphism, is terminal. -/
theorem terminal_arrow_of_base_eq {D Z : StackInGroupoids.{u}} {ν : StackInGroupoids.Hom D Z}
    {a d : D.toSchPseudofunctor.CoGrothendieck} {t : Z.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj a ⟶ t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c)))
    (c' : (Pseudofunctor.CoGrothendieck.map ν).obj d ⟶ t) (φ : a.base ≅ d.base)
    (h : c.base = φ.hom ≫ c'.base) [Mono (show d.base ⟶ t.base from c'.base)] :
    Nonempty (IsTerminal (CostructuredArrow.mk c')) := by
  let V := Pseudofunctor.CoGrothendieck.map ν
  obtain ⟨δ, hδ, -⟩ := (terminal_arrow_iff c).1 hc _ c'
  have hb : δ.base = φ.inv := by
    have k : δ.base ≫ c.base = c'.base := congrArg (fun k => k.base) hδ
    have k' : (δ.base ≫ φ.hom) ≫ (show d.base ⟶ t.base from c'.base) =
        𝟙 _ ≫ (show d.base ⟶ t.base from c'.base) :=
      ((Category.assoc _ _ _).trans ((congrArg (δ.base ≫ ·) h).symm.trans k)).trans
        (Category.id_comp _).symm
    exact (Iso.comp_hom_eq_id φ).1 ((cancel_mono _).1 k')
  -- the inverse of the comparison arrow
  obtain ⟨ε, hε, hεδ⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    (𝟙 a) δ φ.hom ((congrArg (φ.hom ≫ ·) hb).trans φ.hom_inv_id)
  have hε' : V.map ε ≫ c' = c := by
    refine (congrArg (V.map ε ≫ ·) hδ.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ c) ((V.map_comp ε δ).symm.trans
      ((congrArg V.map hεδ).trans (V.map_id _)))).trans (Category.id_comp _)
  refine (terminal_arrow_iff c').2 fun e γ => ?_
  obtain ⟨κ, hκ, hu⟩ := (terminal_arrow_iff c).1 hc e γ
  refine ⟨κ ≫ ε, ?_, fun κ' hκ' => ?_⟩
  · exact (congrArg (· ≫ c') (V.map_comp κ ε)).trans ((Category.assoc _ _ _).trans
      ((congrArg (V.map κ ≫ ·) hε').trans hκ))
  · refine eq_of_comp_eq_of_base_eq D.toSchPseudofunctor D.isGroupoid κ' (κ ≫ ε) δ ?_ ?_
    · have k : κ' ≫ δ = κ := hu _ ((congrArg (· ≫ c) (V.map_comp κ' δ)).trans
        ((Category.assoc _ _ _).trans ((congrArg (V.map κ' ≫ ·) hδ).trans hκ')))
      have kb : κ'.base ≫ φ.inv = κ.base :=
        (congrArg (κ'.base ≫ ·) hb.symm).trans (congrArg (fun k => k.base) k)
      exact ((Iso.comp_inv_eq φ).1 kb).trans (congrArg (κ.base ≫ ·) hε.symm)
    · refine (hu _ ((congrArg (· ≫ c) (V.map_comp κ' δ)).trans ((Category.assoc _ _ _).trans
        ((congrArg (V.map κ' ≫ ·) hδ).trans hκ')))).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) hεδ).trans (Category.comp_id _))).symm

/-- **Charts from a base change.** In a 2-Cartesian square of a closed immersion `f` and a morphism `pZ`,
with base change `w`, let `i` be an arrow from the image of a test point `v` of `W` to a test point `p` of
`Z`, terminal among such arrows. Then `f` has a chart over the scheme of `p`, classified by the image of
`p`, whose closed immersion is the base of `i`. The chart is smooth if the morphism classified by `p`
is smooth over the target of `pZ`. -/
theorem exists_closedBaseChangeChart_of_square {W F Z X : StackInGroupoids.{u}}
    {pW : StackInGroupoids.Hom W F} {f : StackInGroupoids.Hom F X} {w : StackInGroupoids.Hom W Z}
    {pZ : StackInGroupoids.Hom Z X}
    (cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≫
        (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w f pZ) (hw : IsClosedImmersion w)
    {v : W.toSchPseudofunctor.CoGrothendieck} {p : Z.toSchPseudofunctor.CoGrothendieck}
    (i : (Pseudofunctor.CoGrothendieck.map w).obj v ⟶ p)
    [AlgebraicGeometry.IsClosedImmersion (show v.base ⟶ p.base from i.base)]
    (hi : Nonempty (IsTerminal (CostructuredArrow.mk i)))
    (hp : ∀ (t : StackInGroupoids.Hom (schemeStack p.base) Z) (m : p ⟶ schemePointObject t),
      m.base = 𝟙 _ → IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ)) :
    ∃ (A : ClosedBaseChangeChart f) (_ : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : (Pseudofunctor.CoGrothendieck.map pW).obj v ⟶ A.u)
      (a' : A.u ⟶ (Pseudofunctor.CoGrothendieck.map pW).obj v)
      (b : (Pseudofunctor.CoGrothendieck.map pZ).obj p ⟶ schemePointObject A.t)
      (b' : schemePointObject A.t ⟶ (Pseudofunctor.CoGrothendieck.map pZ).obj p),
      a ≫ a' = 𝟙 _ ∧ b ≫ b' = 𝟙 _ ∧ b' ≫ b = 𝟙 _ ∧ a' ≫ a = 𝟙 _ ∧
        (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent pW f w pZ cell v ≫ (Pseudofunctor.CoGrothendieck.map pZ).map i ≫ b := by
  let PF := Pseudofunctor.CoGrothendieck.map f
  let PZ := Pseudofunctor.CoGrothendieck.map pZ
  let PW := Pseudofunctor.CoGrothendieck.map pW
  let Pw := Pseudofunctor.CoGrothendieck.map w
  obtain ⟨tz, m, m', hm, hm', hmm', hm'm⟩ := exists_schemePointObject_of_point p
  obtain ⟨tv, n, n', hn, hn', hnn', hn'n⟩ := exists_schemePointObject_of_point v
  -- the 2-Cartesian square of the scheme chart, and its pasting with the given square
  let i₀ : Pw.obj (schemePointObject tv) ⟶ schemePointObject tz := Pw.map n' ≫ i ≫ m
  have hi₀b : (show v.base ⟶ p.base from i₀.base) = i.base := by
    refine (congrArg₂ (· ≫ ·) hn' ((congrArg (i.base ≫ ·) hm).trans (Category.comp_id _))).trans
      (Category.id_comp _)
  have hi₀ : Nonempty (IsTerminal (CostructuredArrow.mk i₀)) := by
    refine (terminal_arrow_iff i₀).2 fun e γ => ?_
    obtain ⟨κ, hκ, hu⟩ := (terminal_arrow_iff i).1 hi e (γ ≫ m')
    refine ⟨κ ≫ n, ?_, fun κ' hκ' => ?_⟩
    · calc Pw.map (κ ≫ n) ≫ Pw.map n' ≫ i ≫ m
          = Pw.map (κ ≫ n ≫ n') ≫ i ≫ m := by simp only [Functor.map_comp, Category.assoc]
        _ = (Pw.map κ ≫ i) ≫ m := by rw [hnn', Category.comp_id, Category.assoc]
        _ = γ := by rw [hκ, Category.assoc, hm'm, Category.comp_id]
    · have k : κ' ≫ n' = κ := hu _ (by
        calc Pw.map (κ' ≫ n') ≫ i
            = (Pw.map κ' ≫ Pw.map n' ≫ i ≫ m) ≫ m' := by
              simp only [Functor.map_comp, Category.assoc, hmm', Category.comp_id]
          _ = γ ≫ m' := congrArg (· ≫ m') hκ')
      rw [← k, Category.assoc, hn'n, Category.comp_id]
  have hs := isTwoCartesian_paste_left hsq (isTwoCartesian_of_terminal_arrow hw tz tv i₀ hi₀) rfl rfl
  obtain ⟨c₀, hc₀b, hc₀⟩ := hs.exists_terminal_arrow
  -- the chart, classified by the composite of the chart of `Z` with `pZ`
  let c : PF.obj (PW.obj (schemePointObject tv)) ⟶ PZ.obj (schemePointObject tz) :=
    squareCellComponent pW f w pZ cell (schemePointObject tv) ≫ PZ.map i₀
  have hcb : (show v.base ⟶ p.base from c.base) = i.base :=
    (congrArg (· ≫ _) (squareCellComponent_base pW f w pZ cell _)).trans
      ((Category.id_comp _).trans hi₀b)
  have hcl : AlgebraicGeometry.IsClosedImmersion (show v.base ⟶ p.base from c.base) := by
    rw [hcb]; infer_instance
  have hcm : Mono (show v.base ⟶ p.base from c.base) := inferInstance
  have hc : Nonempty (IsTerminal (CostructuredArrow.mk c)) :=
    terminal_arrow_of_base_eq (ν := f) (a := schemePointObject (tv.vcomp pW))
      (d := PW.obj (schemePointObject tv)) (t := PZ.obj (schemePointObject tz)) c₀ hc₀ c (Iso.refl _)
      ((hc₀b.trans (hi₀b.trans hcb.symm)).trans (Category.id_comp _).symm)
  let A : ClosedBaseChangeChart f :=
    { T := p.base
      t := tz.vcomp pZ
      u := PW.obj (schemePointObject tv)
      arrow := c
      closed := hcl
      cartesian := hc }
  refine ⟨A, hp tz m hm, PW.map n, PW.map n', PZ.map m, PZ.map m', ?_, ?_, ?_, ?_, ?_⟩
  · exact (PW.map_comp _ _).symm.trans ((congrArg PW.map hnn').trans (PW.map_id _))
  · exact (PZ.map_comp _ _).symm.trans ((congrArg PZ.map hmm').trans (PZ.map_id _))
  · exact (PZ.map_comp _ _).symm.trans ((congrArg PZ.map hm'm).trans (PZ.map_id _))
  · exact (PW.map_comp _ _).symm.trans ((congrArg PW.map hn'n).trans (PW.map_id _))
  · change PF.map (PW.map n) ≫ c = _
    have k := squareCellComponent_naturality pW f w pZ cell n
    have k' : Pw.map n ≫ i₀ = i ≫ m := by
      calc Pw.map n ≫ Pw.map n' ≫ i ≫ m = Pw.map (n ≫ n') ≫ i ≫ m := by
            rw [Functor.map_comp, Category.assoc]
        _ = i ≫ m := (congrArg (· ≫ i ≫ m) ((congrArg Pw.map hnn').trans (Pw.map_id _))).trans
            (Category.id_comp _)
    calc PF.map (PW.map n) ≫ c
        = (PF.map (PW.map n) ≫ squareCellComponent pW f w pZ cell (schemePointObject tv)) ≫
            PZ.map i₀ := (Category.assoc _ _ _).symm
      _ = (squareCellComponent pW f w pZ cell v ≫ PZ.map (Pw.map n)) ≫ PZ.map i₀ :=
          congrArg (· ≫ PZ.map i₀) k
      _ = squareCellComponent pW f w pZ cell v ≫ PZ.map (Pw.map n ≫ i₀) :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (PZ.map_comp _ _).symm)
      _ = _ := congrArg (_ ≫ ·) ((congrArg PZ.map k').trans (PZ.map_comp _ _))

end HodgeAtoms.Stack
