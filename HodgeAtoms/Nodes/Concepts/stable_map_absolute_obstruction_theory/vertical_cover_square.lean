module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Paste two squares that are 2-Cartesian for given cells along their common side, and replace the
composite of the two right sides by an isomorphic map. The outer square is 2-Cartesian for the cell
which is the composite of the three cells at every point. -/
theorem isTwoCartesianWithCell_paste
    {N M C B W D : StackInGroupoids.{u}}
    {p₂ : St[M] ⟶ St[B]} {l : St[C] ⟶ St[B]} {n : St[N] ⟶ St[M]} {σ : St[N] ⟶ St[C]}
    {c₁ : n ≫ p₂ ≅ σ ≫ l}
    (h₁ : IsTwoCartesianWithCell (F := M) (X := B) (F' := N) (X' := C) p₂ l n σ c₁)
    {i : St[B] ⟶ St[D]} {a : St[W] ⟶ St[D]} {j : St[C] ⟶ St[W]} {c₂ : l ≫ i ≅ j ≫ a}
    (h₂ : IsTwoCartesianWithCell (F := B) (X := D) (F' := C) (X' := W) i a l j c₂)
    {p₁ : St[M] ⟶ St[D]} (e : p₁ ≅ p₂ ≫ i) (d : n ≫ p₁ ≅ (σ ≫ j) ≫ a)
    (hd : ∀ V (x : (St[N]).obj V), cellAt d.hom V x = cellAt e.hom V ((n.app V).toFunctor.obj x) ≫
      (i.app V).toFunctor.map (cellAt c₁.hom V x) ≫ cellAt c₂.hom V ((σ.app V).toFunctor.obj x)) :
    IsTwoCartesianWithCell (F := M) (X := D) (F' := N) (X' := W) p₁ a n (σ ≫ j) d := by
  obtain ⟨u₁, v₁, w₁⟩ := isTwoCartesianWithCell_iff_points.1 h₁
  obtain ⟨u₂, v₂, w₂⟩ := isTwoCartesianWithCell_iff_points.1 h₂
  have gB (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (St[B]).obj V} (f : x ⟶ y) : IsIso f :=
    (B.isGroupoid V.as.unop).all_isIso f
  have gD (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (St[D]).obj V} (f : x ⟶ y) : IsIso f :=
    (D.isGroupoid V.as.unop).all_isIso f
  have n₁ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (St[N]).obj V} (f : x ⟶ y) :
      (p₂.app V).toFunctor.map ((n.app V).toFunctor.map f) ≫ cellAt c₁.hom V y =
        cellAt c₁.hom V x ≫ (l.app V).toFunctor.map ((σ.app V).toFunctor.map f) :=
    (c₁.hom.as.app V).toNatTrans.naturality f
  have n₂ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (St[C]).obj V} (f : x ⟶ y) :
      (i.app V).toFunctor.map ((l.app V).toFunctor.map f) ≫ cellAt c₂.hom V y =
        cellAt c₂.hom V x ≫ (a.app V).toFunctor.map ((j.app V).toFunctor.map f) :=
    (c₂.hom.as.app V).toNatTrans.naturality f
  have n₃ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (St[M]).obj V} (f : x ⟶ y) :
      (p₁.app V).toFunctor.map f ≫ cellAt e.hom V y =
        cellAt e.hom V x ≫ (i.app V).toFunctor.map ((p₂.app V).toFunctor.map f) :=
    (e.hom.as.app V).toNatTrans.naturality f
  refine isTwoCartesianWithCell_iff_points.2 ⟨?_, ?_, ?_⟩
  · intro V x y f g hn hj
    refine u₁ V x y f g hn (u₂ V _ _ _ _ ?_ hj)
    have := gB V (cellAt c₁.hom V x)
    rw [← cancel_epi (cellAt c₁.hom V x), ← n₁, ← n₁, hn]
  · intro V x y q r h
    have := gB V (cellAt c₁.hom V x)
    have := gD V (cellAt e.hom V ((n.app V).toFunctor.obj x))
    obtain ⟨c, hc, hc'⟩ := v₂ V ((σ.app V).toFunctor.obj x) ((σ.app V).toFunctor.obj y)
      (inv (cellAt c₁.hom V x) ≫ (p₂.app V).toFunctor.map q ≫ cellAt c₁.hom V y) r (by
        have h' : (p₁.app V).toFunctor.map q ≫ cellAt d.hom V y =
          cellAt d.hom V x ≫ (a.app V).toFunctor.map r := h
        rw [hd, hd, ← Category.assoc, n₃, Category.assoc, Category.assoc, cancel_epi,
          Category.assoc] at h'
        have := gD V ((i.app V).toFunctor.map (cellAt c₁.hom V x))
        rw [← cancel_epi ((i.app V).toFunctor.map (cellAt c₁.hom V x)), ← h', ← Category.assoc,
          ← Functor.map_comp, IsIso.hom_inv_id_assoc, Functor.map_comp, Category.assoc])
    obtain ⟨f, hf, hf'⟩ := v₁ V x y q c (by rw [hc, IsIso.hom_inv_id_assoc])
    exact ⟨f, hf, by
      change (j.app V).toFunctor.map ((σ.app V).toFunctor.map f) = r
      rw [hf', hc']⟩
  · intro V m w θ
    have := gD V (cellAt e.hom V m)
    obtain ⟨t, f, g, hfg⟩ := w₂ V ((p₂.app V).toFunctor.obj m) w (inv (cellAt e.hom V m) ≫ θ)
    have := gB V f
    obtain ⟨x, f', g', h'⟩ := w₁ V m t (inv f)
    refine ⟨x, f', (j.app V).toFunctor.map g' ≫ g, ?_⟩
    change (p₁.app V).toFunctor.map f' ≫ θ = cellAt d.hom V x ≫ _
    have h'' : (p₂.app V).toFunctor.map f' = cellAt c₁.hom V x ≫ (l.app V).toFunctor.map g' ≫ f := by
      rw [← Category.assoc, ← h', Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hθ : θ = cellAt e.hom V m ≫ inv (cellAt e.hom V m) ≫ θ := by rw [IsIso.hom_inv_id_assoc]
    rw [hθ, ← Category.assoc, n₃, h'', Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, Category.assoc, hfg, hd, Category.assoc, Category.assoc, Functor.map_comp,
      ← Category.assoc ((i.app V).toFunctor.map ((l.app V).toFunctor.map g')), n₂, Category.assoc]

attribute [local instance] smallEtaleHasDerivedCategory

/-- Flat base change of the relative cotangent complex along a square that is 2-Cartesian for a cell. -/
theorem isIso_cotangentDescent_of_withCell
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : St[X] ⟶ St[S]) (f' : St[X'] ⟶ St[S']) (h : St[S'] ⟶ St[S]) (h' : St[X'] ⟶ St[X])
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hc : IsTwoCartesianWithCell (F := X) (X := S) (F' := X') (X' := S') f h h' f' comm)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f') :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' h' h comm A A').val := by
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := hc.exists_square
  let sq : TwoCartesianSquareAt f h h' f' := TwoCartesianSquareAt.mk s h₁ h₂ h₃
  refine isIso_cotangentDescent_of_cartesianSquareAt hX hX' hS hS' f f' h h' hflat sq comm ?_ A A'
  rw [cartesianSquareCell_eq_comm]
  have k := sq.comm_heq
  dsimp only [sq] at k
  rw [TwoCartesianSquareAt.square_mk] at k
  exact eq_of_heq (k.trans h₄)

end HodgeAtoms.Stack
