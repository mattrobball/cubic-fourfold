module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Charts of the zero fibre of a deformation space are base changes of charts of the centre
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `ι` be a closed immersion of stacks. An arrow from the image of a test point to `d` whose base is a
monomorphism is terminal if the base of every arrow from an image to `d` factors through its base. -/
theorem isTerminal_arrow_of_isClosedImmersion {D₀ D : StackInGroupoids.{u}}
    {ι : StackInGroupoids.Hom D₀ D} (hι : IsClosedImmersion ι)
    {y : D₀.toSchPseudofunctor.CoGrothendieck} {d : D.toSchPseudofunctor.CoGrothendieck}
    (δ : (Pseudofunctor.CoGrothendieck.map ι).obj y ⟶ d) (hm : Mono (show y.base ⟶ d.base from δ.base))
    (hfac : ∀ (e : D₀.toSchPseudofunctor.CoGrothendieck)
      (ε : (Pseudofunctor.CoGrothendieck.map ι).obj e ⟶ d),
      ∃ v : e.base ⟶ y.base, v ≫ (show y.base ⟶ d.base from δ.base) = ε.base) :
    Nonempty (IsTerminal (CostructuredArrow.mk δ)) := by
  let J := Pseudofunctor.CoGrothendieck.map ι
  have hJ : J.Faithful := coGrothendieck_map_faithful ι fun U =>
    (isClosedImmersion_fibrewise_fullyFaithful ι hι U.unop).1
  refine (terminal_arrow_iff δ).2 fun e ε => ?_
  obtain ⟨v, hv⟩ := hfac e ε
  obtain ⟨b, -, hb⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    (Y := J.obj y) ε δ v hv
  obtain ⟨κ, hκ⟩ := hι.exists_map_eq b
  have hκδ : J.map κ ≫ δ = ε := (congrArg (· ≫ δ) hκ).trans hb
  refine ⟨κ, hκδ, fun κ' hκ' => hJ.map_injective ?_⟩
  refine eq_of_comp_eq_of_base_eq D.toSchPseudofunctor D.isGroupoid (J.map κ') (J.map κ) δ ?_
    (hκ'.trans hκδ.symm)
  have h : (J.map κ').base ≫ (show y.base ⟶ d.base from δ.base) =
      (J.map κ).base ≫ (show y.base ⟶ d.base from δ.base) :=
    congrArg (fun k => k.base) (hκ'.trans hκδ.symm)
  exact (cancel_mono (show y.base ⟶ d.base from δ.base)).1 h

/-- Let `D₀ ⟶ W` and `D₀ ⟶ D` be the maps from the zero fibre of a deformation space `D ⟶ Z` of `w : W ⟶ Z`.
If a chart `d` of `D` is the base change of a chart `t` of `Z`, and `y` is the chart of `D₀` in `d`, then the
arrow from `y` to the chart `u₁` of `W` over `t` is terminal. -/
theorem isTerminal_coneChart_arrow {D₀ D W Z : StackInGroupoids.{u}}
    {ι : StackInGroupoids.Hom D₀ D} {pr : StackInGroupoids.Hom D Z} {ζ : StackInGroupoids.Hom D₀ W}
    {w : StackInGroupoids.Hom W Z}
    (θ : Pseudofunctor.CoGrothendieck.map ζ ⋙ Pseudofunctor.CoGrothendieck.map w ≅
      Pseudofunctor.CoGrothendieck.map ι ⋙ Pseudofunctor.CoGrothendieck.map pr)
    {t : Z.toSchPseudofunctor.CoGrothendieck} {u₁ : W.toSchPseudofunctor.CoGrothendieck}
    (i₁ : (Pseudofunctor.CoGrothendieck.map w).obj u₁ ⟶ t)
    (hi₁ : Nonempty (IsTerminal (CostructuredArrow.mk i₁)))
    {d : D.toSchPseudofunctor.CoGrothendieck} (c : (Pseudofunctor.CoGrothendieck.map pr).obj d ⟶ t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c)))
    {y : D₀.toSchPseudofunctor.CoGrothendieck}
    (δ : (Pseudofunctor.CoGrothendieck.map ι).obj y ⟶ d)
    (hδ : Nonempty (IsTerminal (CostructuredArrow.mk δ)))
    (m : (Pseudofunctor.CoGrothendieck.map ζ).obj y ⟶ u₁)
    (hm : (Pseudofunctor.CoGrothendieck.map w).map m ≫ i₁ =
      θ.hom.app y ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ ≫ c) :
    Nonempty (IsTerminal (CostructuredArrow.mk m)) := by
  let I := Pseudofunctor.CoGrothendieck.map ι
  let P := Pseudofunctor.CoGrothendieck.map pr
  let V := Pseudofunctor.CoGrothendieck.map ζ
  let Q := Pseudofunctor.CoGrothendieck.map w
  -- an arrow to `y` composed with `m`, seen in `Z`
  have key : ∀ {e : D₀.toSchPseudofunctor.CoGrothendieck} (κ : e ⟶ y),
      Q.map (V.map κ ≫ m) ≫ i₁ = θ.hom.app e ≫ P.map (I.map κ ≫ δ) ≫ c := by
    intro e κ
    have n : Q.map (V.map κ) ≫ θ.hom.app y = θ.hom.app e ≫ P.map (I.map κ) := θ.hom.naturality κ
    calc Q.map (V.map κ ≫ m) ≫ i₁ = Q.map (V.map κ) ≫ Q.map m ≫ i₁ :=
          (congrArg (· ≫ i₁) (Q.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = Q.map (V.map κ) ≫ θ.hom.app y ≫ P.map δ ≫ c := congrArg (_ ≫ ·) hm
      _ = (θ.hom.app e ≫ P.map (I.map κ)) ≫ P.map δ ≫ c :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.map δ ≫ c) n)
      _ = θ.hom.app e ≫ P.map (I.map κ ≫ δ) ≫ c :=
          (Category.assoc _ _ _).trans (congrArg (θ.hom.app e ≫ ·)
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (P.map_comp _ _).symm)))
  have inv : ∀ (e : D₀.toSchPseudofunctor.CoGrothendieck) {z : Z.toSchPseudofunctor.CoGrothendieck}
      (k : Q.obj (V.obj e) ⟶ z), θ.hom.app e ≫ θ.inv.app e ≫ k = k := fun e _ k =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (θ.hom_inv_id_app e)).trans (Category.id_comp k))
  have inv' : ∀ (e : D₀.toSchPseudofunctor.CoGrothendieck) {z : Z.toSchPseudofunctor.CoGrothendieck}
      (k : P.obj (I.obj e) ⟶ z), θ.inv.app e ≫ θ.hom.app e ≫ k = k := fun e _ k =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (θ.inv_hom_id_app e)).trans (Category.id_comp k))
  refine (terminal_arrow_iff m).2 fun e γ => ?_
  obtain ⟨ε, hε, hεu⟩ := (terminal_arrow_iff c).1 hc (I.obj e) (θ.inv.app e ≫ Q.map γ ≫ i₁)
  obtain ⟨κ, hκ, hκu⟩ := (terminal_arrow_iff δ).1 hδ e ε
  obtain ⟨γ', -, hγu⟩ := (terminal_arrow_iff i₁).1 hi₁ (V.obj e) (Q.map γ ≫ i₁)
  refine ⟨κ, ?_, fun κ' hκ' => hκu κ' (hεu _ ?_)⟩
  · refine (hγu (V.map κ ≫ m) ?_).trans (hγu γ rfl).symm
    refine (key κ).trans ?_
    refine (congrArg (fun k => θ.hom.app e ≫ P.map k ≫ c) hκ).trans ?_
    exact (congrArg (θ.hom.app e ≫ ·) hε).trans (inv e _)
  · refine (inv' e _).symm.trans (congrArg (θ.inv.app e ≫ ·) ((key κ').symm.trans ?_))
    exact congrArg (fun k => Q.map k ≫ i₁) hκ'

/-- A terminal arrow for `ζ` is terminal for a factorization `e ≫ p` of `ζ`. -/
theorem isTerminal_vcomp_arrow {Y V X : StackInGroupoids.{u}} (e : StackInGroupoids.Hom Y V)
    (p : StackInGroupoids.Hom V X) {ζ : StackInGroupoids.Hom Y X} (he : e.vcomp p = ζ)
    {z : Y.toSchPseudofunctor.CoGrothendieck} {u₁ : X.toSchPseudofunctor.CoGrothendieck}
    (m : (Pseudofunctor.CoGrothendieck.map ζ).obj z ⟶ u₁)
    (hm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    (h : (Pseudofunctor.CoGrothendieck.map p).obj ((Pseudofunctor.CoGrothendieck.map e).obj z) =
      (Pseudofunctor.CoGrothendieck.map ζ).obj z)
    (m' : (Pseudofunctor.CoGrothendieck.map (e.vcomp p)).obj z ⟶ u₁) (hm' : m' = eqToHom h ≫ m) :
    Nonempty (IsTerminal (CostructuredArrow.mk m')) := by
  subst he
  obtain rfl : m' = m := hm'.trans (Category.id_comp m)
  exact hm

end HodgeAtoms.Stack
