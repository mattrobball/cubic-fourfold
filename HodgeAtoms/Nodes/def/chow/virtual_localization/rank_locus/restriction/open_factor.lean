module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.general
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The factorisation of the cell arrow of `A'` through a terminal arrow of `f` over the same
test point has open-immersion base: it is the base change of the open immersion `j`. -/
@[blueprint "rank_locus_restriction_open_factorisation"]
theorem exists_openImmersion_cell_factorisation {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X}
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')
    (hj : representableOpenImmersion _ _ j)
    (A' : ClosedBaseChangeChart f')
    {u : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor}
    {c : (Pseudofunctor.CoGrothendieck.map f).obj u ⟶ schemePointObject A'.t}
    (hterm : Nonempty (IsTerminal (CostructuredArrow.mk c))) :
    ∃ a0 : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u,
      (Pseudofunctor.CoGrothendieck.map f).map a0 ≫ c =
        conormalCellComponent cell A'.u ≫ A'.arrow ∧
      IsOpenImmersion a0.base := by
  obtain ⟨tA0, m, m', hm, hm', hmm', hm'm⟩ := exists_schemePointObject_of_point u
  obtain ⟨R, U, e, hU⟩ := hj.2.2 u.base tA0
  have hsq := spaceRep_isTwoCartesian j tA0 R e.symm
  obtain ⟨c₀, hc₀base, hc₀term⟩ := hsq.exists_terminal_arrow
  have hc₀'term : Nonempty (IsTerminal (CostructuredArrow.mk (c₀ ≫ m'))) := by
    refine (terminal_arrow_iff (c₀ ≫ m')).2 fun d γ => ?_
    obtain ⟨δ, hδ, hδu⟩ := (terminal_arrow_iff c₀).1 hc₀term d (γ ≫ m)
    refine ⟨δ, ?_, fun δ' hδ' => ?_⟩
    · calc (Pseudofunctor.CoGrothendieck.map j).map δ ≫ (c₀ ≫ m')
          = ((Pseudofunctor.CoGrothendieck.map j).map δ ≫ c₀) ≫ m' :=
            (Category.assoc _ _ _).symm
        _ = (γ ≫ m) ≫ m' := congrArg (· ≫ m') hδ
        _ = γ := by rw [Category.assoc, hmm', Category.comp_id]
    · refine hδu δ' ?_
      have h2 := congrArg (· ≫ m) hδ'
      simp only [Category.assoc, hm'm, Category.comp_id] at h2
      exact h2
  obtain ⟨sp, c₀', hc₀'term, hc₀'open⟩ :
      ∃ (sp : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor)
        (c₀' : (Pseudofunctor.CoGrothendieck.map j).obj sp ⟶ u),
        Nonempty (IsTerminal (CostructuredArrow.mk c₀')) ∧ IsOpenImmersion c₀'.base :=
    ⟨_, c₀ ≫ m', hc₀'term, by
      have hbase : (c₀ ≫ m').base = c₀.base := by
        change c₀.base ≫ m'.base = c₀.base
        rw [hm']
        exact Category.comp_id _
      rw [hbase, hc₀base, Iso.symm_hom]
      exact hU⟩
  have hnat : ∀ {y' y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor} (ε : y' ⟶ y),
      (Pseudofunctor.CoGrothendieck.map f).map
          ((Pseudofunctor.CoGrothendieck.map j).map ε) ≫ conormalCellComponent cell y =
        conormalCellComponent cell y' ≫
          (Pseudofunctor.CoGrothendieck.map f').map ε := by
    intro y' y ε
    exact conormalCellComponent_naturality cell ε
  let d : (Pseudofunctor.CoGrothendieck.map f').obj sp ⟶ schemePointObject A'.t :=
    conormalCellComponentInv cell sp ≫
      (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c
  have hdc : (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c =
      conormalCellComponent cell sp ≫ d := by
    show (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c =
      conormalCellComponent cell sp ≫ (conormalCellComponentInv cell sp ≫
        (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c)
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (conormalCellComponent_comp_inv cell sp).symm).trans
        (Category.assoc _ _ _))
  have hdterm : Nonempty (IsTerminal (CostructuredArrow.mk d)) := by
    refine (terminal_arrow_iff d).2 fun e γ => ?_
    obtain ⟨κ, hκ, hκu⟩ := (terminal_arrow_iff c).1 hterm
      ((Pseudofunctor.CoGrothendieck.map j).obj e)
      (conormalCellComponent cell e ≫ γ)
    obtain ⟨ε, hε, hεu⟩ := (terminal_arrow_iff c₀').1 hc₀'term e κ
    refine ⟨ε, ?_, fun ε' hε' => ?_⟩
    · have hnatInv : (Pseudofunctor.CoGrothendieck.map f').map ε ≫
            conormalCellComponentInv cell sp =
          conormalCellComponentInv cell e ≫
            (Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map ε) := by
        refine (cancel_epi (conormalCellComponent cell e)).mp ?_
        calc conormalCellComponent cell e ≫ (Pseudofunctor.CoGrothendieck.map f').map ε ≫
              conormalCellComponentInv cell sp
            = ((Pseudofunctor.CoGrothendieck.map f).map
                ((Pseudofunctor.CoGrothendieck.map j).map ε) ≫
                conormalCellComponent cell sp) ≫ conormalCellComponentInv cell sp :=
              (Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ conormalCellComponentInv cell sp) (hnat ε).symm)
          _ = (Pseudofunctor.CoGrothendieck.map f).map
                ((Pseudofunctor.CoGrothendieck.map j).map ε) :=
              (Category.assoc _ _ _).trans
                ((congrArg ((Pseudofunctor.CoGrothendieck.map f).map
                    ((Pseudofunctor.CoGrothendieck.map j).map ε) ≫ ·)
                  (conormalCellComponent_comp_inv cell sp)).trans (Category.comp_id _))
          _ = conormalCellComponent cell e ≫ (conormalCellComponentInv cell e ≫
                (Pseudofunctor.CoGrothendieck.map f).map
                  ((Pseudofunctor.CoGrothendieck.map j).map ε)) :=
              (Category.id_comp _).symm.trans
                ((congrArg (· ≫ _) (conormalCellComponent_comp_inv cell e).symm).trans
                  (Category.assoc _ _ _))
      calc (Pseudofunctor.CoGrothendieck.map f').map ε ≫ d
          = conormalCellComponentInv cell e ≫
              ((Pseudofunctor.CoGrothendieck.map f).map
                ((Pseudofunctor.CoGrothendieck.map j).map ε) ≫
                (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c) := by
            show (Pseudofunctor.CoGrothendieck.map f').map ε ≫
                (conormalCellComponentInv cell sp ≫
                  (Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c) = _
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ ((Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c))
                hnatInv).trans (Category.assoc _ _ _))
        _ = conormalCellComponentInv cell e ≫
              ((Pseudofunctor.CoGrothendieck.map f).map κ ≫ c) :=
            congrArg _ ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ c) (Functor.map_comp _ _ _).symm).trans
                (congrArg (· ≫ c) (congrArg _ hε))))
        _ = γ := by
            rw [hκ]
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ γ) (conormalCellComponent_inv_comp cell e)).trans
                (Category.id_comp _))
    · refine hεu ε' (hκu _ ?_)
      calc (Pseudofunctor.CoGrothendieck.map f).map
            ((Pseudofunctor.CoGrothendieck.map j).map ε' ≫ c₀') ≫ c
          = (Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map ε') ≫
              ((Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c) :=
            (congrArg (· ≫ c) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)
        _ = (Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map ε') ≫
              (conormalCellComponent cell sp ≫ d) :=
            congrArg _ hdc
        _ = conormalCellComponent cell e ≫
              ((Pseudofunctor.CoGrothendieck.map f').map ε' ≫ d) :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ d) (hnat ε')).trans (Category.assoc _ _ _))
        _ = conormalCellComponent cell e ≫ γ :=
            congrArg _ hε'
  obtain ⟨δ₁, hδ₁, -⟩ := (terminal_arrow_iff A'.arrow).1 A'.cartesian sp d
  obtain ⟨δ₂, hδ₂, -⟩ := (terminal_arrow_iff d).1 hdterm A'.u A'.arrow
  have hδ₂δ₁ : δ₂ ≫ δ₁ = 𝟙 A'.u := by
    obtain ⟨ι₁, -, hι₁u⟩ := (terminal_arrow_iff A'.arrow).1 A'.cartesian A'.u A'.arrow
    refine (hι₁u _ ?_).trans (hι₁u _ ?_).symm
    · calc (Pseudofunctor.CoGrothendieck.map f').map (δ₂ ≫ δ₁) ≫ A'.arrow
          = (Pseudofunctor.CoGrothendieck.map f').map δ₂ ≫ d :=
            (congrArg (· ≫ A'.arrow) (Functor.map_comp _ _ _)).trans
              ((Category.assoc _ _ _).trans (congrArg _ hδ₁))
        _ = A'.arrow := hδ₂
    · simp
  have hδ₁δ₂ : δ₁ ≫ δ₂ = 𝟙 sp := by
    obtain ⟨ι₂, -, hι₂u⟩ := (terminal_arrow_iff d).1 hdterm sp d
    refine (hι₂u _ ?_).trans (hι₂u _ ?_).symm
    · calc (Pseudofunctor.CoGrothendieck.map f').map (δ₁ ≫ δ₂) ≫ d
          = (Pseudofunctor.CoGrothendieck.map f').map δ₁ ≫ A'.arrow :=
            (congrArg (· ≫ d) (Functor.map_comp _ _ _)).trans
              ((Category.assoc _ _ _).trans (congrArg _ hδ₂))
        _ = d := hδ₁
    · simp
  obtain ⟨a0, ha0eq, ha0uniq⟩ := (terminal_arrow_iff c).1 hterm
    ((Pseudofunctor.CoGrothendieck.map j).obj A'.u)
    (conormalCellComponent cell A'.u ≫ A'.arrow)
  refine ⟨a0, ha0eq, ?_⟩
  have ha0eq' : a0 = (Pseudofunctor.CoGrothendieck.map j).map δ₂ ≫ c₀' := by
    refine (ha0uniq _ ?_).symm
    calc (Pseudofunctor.CoGrothendieck.map f).map
          ((Pseudofunctor.CoGrothendieck.map j).map δ₂ ≫ c₀') ≫ c
        = (Pseudofunctor.CoGrothendieck.map f).map
            ((Pseudofunctor.CoGrothendieck.map j).map δ₂) ≫
            ((Pseudofunctor.CoGrothendieck.map f).map c₀' ≫ c) :=
          (congrArg (· ≫ c) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)
      _ = (Pseudofunctor.CoGrothendieck.map f).map
            ((Pseudofunctor.CoGrothendieck.map j).map δ₂) ≫
            (conormalCellComponent cell sp ≫ d) :=
          congrArg _ hdc
      _ = conormalCellComponent cell A'.u ≫
            ((Pseudofunctor.CoGrothendieck.map f').map δ₂ ≫ d) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ d) (hnat δ₂)).trans (Category.assoc _ _ _))
      _ = conormalCellComponent cell A'.u ≫ A'.arrow :=
          congrArg _ hδ₂
  haveI : IsIso δ₂.base :=
    ⟨δ₁.base, congrArg (fun φ => φ.base) hδ₂δ₁, congrArg (fun φ => φ.base) hδ₁δ₂⟩
  have hbase : a0.base = δ₂.base ≫ c₀'.base := by
    rw [ha0eq']
    rfl
  rw [hbase]
  haveI : IsOpenImmersion c₀'.base := hc₀'open
  exact @IsOpenImmersion.comp _ _ _ _ _
    (@IsOpenImmersion.of_isIso _ _ δ₂.base
      ⟨δ₁.base, congrArg (fun φ => φ.base) hδ₂δ₁, congrArg (fun φ => φ.base) hδ₁δ₂⟩)
    hc₀'open

end HodgeAtoms.Stack
