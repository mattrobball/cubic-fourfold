module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Transfer a section of `E` at `w` to a section of `E'` at `e(w)` along an arrow `a : w ⟶ u`
using a morphism `ψ : E|_u ⟶ E'|_{e(u)}` of finite locally free sheaves on `u.base`. -/
noncomputable def chartSectionTransfer {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E.pullback u ⟶ E'.pullback ((map e).obj u))
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)) :
    (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map e).obj w)) :=
  ((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom
    (((Scheme.Modules.pullback a.base).map ψ.hom).app ⊤
      (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s))

/-- Transfer a section of `E'` at `e(w)` back to a section of `E` at `w` along an arrow `a : w ⟶ u`
using a morphism `ψ : E'|_{e(u)} ⟶ E|_u` of finite locally free sheaves on `u.base`. -/
noncomputable def chartSectionTransferInv {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E'.pullback ((map e).obj u) ⟶ E.pullback u)
    (t : (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map e).obj w))) :
    (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w) :=
  ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
    (((Scheme.Modules.pullback a.base).map ψ.hom).app ⊤
      (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t))

/-- `chartSectionTransfer` and `chartSectionTransferInv` are mutual inverses for an isomorphism
`ψ : E|_u ≅ E'|_{e(u)}`. -/
theorem chartSectionTransferInv_chartSectionTransfer {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E.pullback u ≅ E'.pullback ((map e).obj u))
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)) :
    chartSectionTransferInv e E E' a ψ.inv (chartSectionTransfer e E E' a ψ.hom s) = s := by
  dsimp only [chartSectionTransfer, chartSectionTransferInv]
  let x := ((Scheme.Modules.pullback a.base).map ψ.hom.hom).app ⊤
    (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)
  have h1 : ((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
      (((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom x) = x :=
    congrArg (fun k => (k.app (op (Over.mk ((map e).map a)))).hom x)
      (E'.pullbackIso ((map e).obj u)).inv_hom_id
  have h2 : ((Scheme.Modules.pullback a.base).map ψ.inv.hom).app ⊤ x =
      ((E.pullbackIso u).hom.app (op (Over.mk a))).hom s := by
    have hcomp : ((Scheme.Modules.pullback a.base).map ψ.hom.hom ≫
        (Scheme.Modules.pullback a.base).map ψ.inv.hom) = 𝟙 _ := by
      rw [← (Scheme.Modules.pullback a.base).map_comp]
      have hψ : ψ.hom.hom ≫ ψ.inv.hom = 𝟙 _ := congrArg (fun f => f.hom) ψ.hom_inv_id
      rw [hψ, (Scheme.Modules.pullback a.base).map_id]
    exact congrArg (fun k => k.app ⊤ (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)) hcomp
  have h3 : ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
      (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) = s :=
    congrArg (fun k => (k.app (op (Over.mk a))).hom s) (E.pullbackIso u).hom_inv_id
  change ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
    (((Scheme.Modules.pullback a.base).map ψ.inv.hom).app ⊤
      (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
        (((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom x))) = s
  rw [h1, h2, h3]

/-- Right inverse identity for `chartSectionTransfer` and `chartSectionTransferInv`. -/
theorem chartSectionTransfer_chartSectionTransferInv {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E.pullback u ≅ E'.pullback ((map e).obj u))
    (t : (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map e).obj w))) :
    chartSectionTransfer e E E' a ψ.hom (chartSectionTransferInv e E E' a ψ.inv t) = t := by
  dsimp only [chartSectionTransfer, chartSectionTransferInv]
  let y := ((Scheme.Modules.pullback a.base).map ψ.inv.hom).app ⊤
    (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t)
  have h1 : ((E.pullbackIso u).hom.app (op (Over.mk a))).hom
      (((E.pullbackIso u).inv.app (op (Over.mk a))).hom y) = y :=
    congrArg (fun k => (k.app (op (Over.mk a))).hom y) (E.pullbackIso u).inv_hom_id
  have h2 : ((Scheme.Modules.pullback a.base).map ψ.hom.hom).app ⊤ y =
      ((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t := by
    have hcomp : ((Scheme.Modules.pullback a.base).map ψ.inv.hom ≫
        (Scheme.Modules.pullback a.base).map ψ.hom.hom) = 𝟙 _ := by
      rw [← (Scheme.Modules.pullback a.base).map_comp]
      have hψ : ψ.inv.hom ≫ ψ.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) ψ.inv_hom_id
      rw [hψ, (Scheme.Modules.pullback a.base).map_id]
    exact congrArg (fun k => k.app ⊤
      (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t)) hcomp
  have h3 : ((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom
      (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t) = t :=
    congrArg (fun k => (k.app (op (Over.mk ((map e).map a)))).hom t)
      (E'.pullbackIso ((map e).obj u)).hom_inv_id
  change ((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom
    (((Scheme.Modules.pullback a.base).map ψ.hom.hom).app ⊤
      (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
        (((E.pullbackIso u).inv.app (op (Over.mk a))).hom y))) = t
  rw [h1, h2, h3]

/-- Evaluation of `chartSectionTransfer` on `bundleChartSection E a φ` is postcomposition of `φ`
with the total-space morphism `(totalSpaceScheme u.base).map ψ`. -/
theorem chartSectionTransfer_bundleChartSection {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E.pullback u ⟶ E'.pullback ((map e).obj u))
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) :
    chartSectionTransfer e E E' a ψ (bundleChartSection E a φ) =
      bundleChartSection E' ((map e).map a)
        (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ)) := by
  have hE : ((E.pullbackIso u).hom.app (op (Over.mk a))).hom (bundleChartSection E a φ) =
      Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)
        (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ) := by
    have h0 := (bundleChartSection_eq_iff E a φ (bundleChartSection E a φ)).1 rfl
    exact ((Equiv.symm_apply_eq _).1 ((Equiv.symm_apply_eq _).1 h0))
  symm
  refine (bundleChartSection_eq_iff E' ((map e).map a)
    (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ))
    (chartSectionTransfer e E E' a ψ (bundleChartSection E a φ))).2 ?_
  dsimp only [chartSectionTransfer]
  let x := ((Scheme.Modules.pullback a.base).map ψ.hom).app ⊤
    (((E.pullbackIso u).hom.app (op (Over.mk a))).hom (bundleChartSection E a φ))
  have h1 : ((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
      (((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom x) = x :=
    congrArg (fun k => (k.app (op (Over.mk ((map e).map a)))).hom x)
      (E'.pullbackIso ((map e).obj u)).inv_hom_id
  change (totalSpaceHomEquiv (E'.pullback ((map e).obj u)) (Over.mk a.base)).symm
    ((Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback a.base).obj (E'.pullback ((map e).obj u)).obj)).symm
      (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
        (((E'.pullbackIso ((map e).obj u)).inv.app (op (Over.mk ((map e).map a)))).hom x))) = _
  rw [h1]
  dsimp only [x]
  rw [hE, ← Scheme.Modules.unitHomEquivTop_comp
    ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)
    (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ)
    ((Scheme.Modules.pullback a.base).map ψ.hom),
    Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq _).2 (totalSpaceHomEquiv_comp_map ψ (Over.mk a.base) φ).symm

/-- Evaluation of `chartSectionTransferInv` on `bundleChartSection E' ((map e).map a) φ` is
postcomposition of `φ` with the total-space morphism `(totalSpaceScheme u.base).map ψ`. -/
theorem chartSectionTransferInv_bundleChartSection {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u)
    (ψ : E'.pullback ((map e).obj u) ⟶ E.pullback u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u)))) :
    chartSectionTransferInv e E E' a ψ (bundleChartSection E' ((map e).map a) φ) =
      bundleChartSection E a
        (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ)) := by
  have hE' : ((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
      (bundleChartSection E' ((map e).map a) φ) =
      Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback a.base).obj (E'.pullback ((map e).obj u)).obj)
        (totalSpaceHomEquiv (E'.pullback ((map e).obj u)) (Over.mk a.base) φ) := by
    have h0 := (bundleChartSection_eq_iff E' ((map e).map a) φ
      (bundleChartSection E' ((map e).map a) φ)).1 rfl
    exact ((Equiv.symm_apply_eq _).1 ((Equiv.symm_apply_eq _).1 h0))
  symm
  refine (bundleChartSection_eq_iff E a
    (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ))
    (chartSectionTransferInv e E E' a ψ (bundleChartSection E' ((map e).map a) φ))).2 ?_
  dsimp only [chartSectionTransferInv]
  let y := ((Scheme.Modules.pullback a.base).map ψ.hom).app ⊤
    (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom
      (bundleChartSection E' ((map e).map a) φ))
  have h1 : ((E.pullbackIso u).hom.app (op (Over.mk a))).hom
      (((E.pullbackIso u).inv.app (op (Over.mk a))).hom y) = y :=
    congrArg (fun k => (k.app (op (Over.mk a))).hom y) (E.pullbackIso u).inv_hom_id
  change (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)).symm
    ((Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
      (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
        (((E.pullbackIso u).inv.app (op (Over.mk a))).hom y))) = _
  rw [h1]
  dsimp only [y]
  rw [hE', ← Scheme.Modules.unitHomEquivTop_comp
    ((Scheme.Modules.pullback a.base).obj (E'.pullback ((map e).obj u)).obj)
    (totalSpaceHomEquiv (E'.pullback ((map e).obj u)) (Over.mk a.base) φ)
    ((Scheme.Modules.pullback a.base).map ψ.hom),
    Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq _).2 (totalSpaceHomEquiv_comp_map ψ (Over.mk a.base) φ).symm

/-- `chartSectionTransfer` is natural with respect to precomposition `h : w' ⟶ w`. -/
theorem chartSectionTransfer_natural {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w' w u : Z.toSchPseudofunctor.CoGrothendieck} (h : w' ⟶ w) (a : w ⟶ u)
    (ψ : E.pullback u ⟶ E'.pullback ((map e).obj u))
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)) :
    chartSectionTransfer e E E' (h ≫ a) ψ
        ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map h.op s) =
      (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map ((map e).map h).op
        (chartSectionTransfer e E E' a ψ s) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u)), bundleChartSection E a φ = s :=
    ⟨(totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)).symm
      ((Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
        (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)),
      (bundleChartSection_eq_iff E a _ s).2 rfl⟩
  rw [map_bundleChartSection E h a φ, chartSectionTransfer_bundleChartSection,
    chartSectionTransfer_bundleChartSection, map_bundleChartSection E' ((map e).map h) ((map e).map a)]
  have htr : ∀ (k₁ k₂ : (map e).obj w' ⟶ (map e).obj u) (hk : k₁ = k₂)
      (t₁ : Over.mk k₁.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u))))
      (t₂ : Over.mk k₂.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u)))),
      t₁.left = t₂.left → bundleChartSection E' k₁ t₁ = bundleChartSection E' k₂ t₂ := by
    intro k₁ k₂ hk t₁ t₂ ht; subst hk; congr 1; exact Over.OverMorphism.ext ht
  refine htr _ _ ((map e).map_comp h a) _ _ ?_
  simp only [Over.comp_left, Over.homMk_left]
  exact Category.assoc _ _ _

/-- `chartSectionTransferInv` is natural with respect to precomposition `h : w' ⟶ w`. -/
theorem chartSectionTransferInv_natural {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w' w u : Z.toSchPseudofunctor.CoGrothendieck} (h : w' ⟶ w) (a : w ⟶ u)
    (ψ : E'.pullback ((map e).obj u) ⟶ E.pullback u)
    (t : (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map e).obj w))) :
    chartSectionTransferInv e E E' (h ≫ a) ψ
        ((E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map ((map e).map h).op t) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map h.op
        (chartSectionTransferInv e E E' a ψ t) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u))),
      bundleChartSection E' ((map e).map a) φ = t :=
    ⟨(totalSpaceHomEquiv (E'.pullback ((map e).obj u)) (Over.mk a.base)).symm
      ((Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback a.base).obj (E'.pullback ((map e).obj u)).obj)).symm
        (((E'.pullbackIso ((map e).obj u)).hom.app (op (Over.mk ((map e).map a)))).hom t)),
      (bundleChartSection_eq_iff E' ((map e).map a) _ t).2 rfl⟩
  rw [map_bundleChartSection E' ((map e).map h) ((map e).map a) φ,
    chartSectionTransferInv_bundleChartSection, map_bundleChartSection E h a]
  have htr : ∀ (k₁ k₂ : (map e).obj w' ⟶ (map e).obj u) (hk : k₁ = k₂)
      (t₁ : Over.mk k₁.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u))))
      (t₂ : Over.mk k₂.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u)))),
      t₁.left = t₂.left → bundleChartSection E' k₁ t₁ = bundleChartSection E' k₂ t₂ := by
    intro k₁ k₂ hk t₁ t₂ ht; subst hk; congr 1; exact Over.OverMorphism.ext ht
  have hrew := htr ((map e).map h ≫ (map e).map a) ((map e).map (h ≫ a))
    ((map e).map_comp h a).symm
    ((Over.homMk ((map e).map h).base rfl :
        Over.mk (((map e).map h ≫ (map e).map a).base) ⟶ Over.mk ((map e).map a).base) ≫ φ)
    ((Over.homMk h.base rfl : Over.mk (h ≫ a).base ⟶ Over.mk a.base) ≫ φ)
    rfl
  refine (congrArg (chartSectionTransferInv e E E' (h ≫ a) ψ) hrew).trans ?_
  refine (chartSectionTransferInv_bundleChartSection e E E' (h ≫ a) ψ
    ((Over.homMk h.base rfl : Over.mk (h ≫ a).base ⟶ Over.mk a.base) ≫ φ)).trans ?_
  exact congrArg (bundleChartSection E (h ≫ a)) (Category.assoc _ _ _)

/-- If two chart bundle morphisms `ψ₁ : E|_{u₁} ⟶ E'|_{e(u₁)}` and `ψ₂ : E|_{u₂} ⟶ E'|_{e(u₂)}`
have equal pullbacks along `g₁ : w ⟶ u₁` and `g₂ : w ⟶ u₂` (conjugated by the canonical bundle
transition isomorphisms), then they induce the same section transfer at `w`. -/
theorem chartSectionTransfer_eq_of_pullback_eq {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {w u₁ u₂ : Z.toSchPseudofunctor.CoGrothendieck}
    (g₁ : w ⟶ u₁) (g₂ : w ⟶ u₂)
    (ψ₁ : E.pullback u₁ ⟶ E'.pullback ((map e).obj u₁))
    (ψ₂ : E.pullback u₂ ⟶ E'.pullback ((map e).obj u₂))
    (h : (stackFiniteLocallyFree_trans E g₁).inv ≫
          (FiniteLocallyFreeSheaf.pullback g₁.base).map ψ₁ ≫
          (stackFiniteLocallyFree_trans E' ((map e).map g₁)).hom =
        (stackFiniteLocallyFree_trans E g₂).inv ≫
          (FiniteLocallyFreeSheaf.pullback g₂.base).map ψ₂ ≫
          (stackFiniteLocallyFree_trans E' ((map e).map g₂)).hom)
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)) :
    chartSectionTransfer e E E' g₁ ψ₁ s = chartSectionTransfer e E E' g₂ ψ₂ s := by
  let ψ_w : E.pullback w ⟶ E'.pullback ((map e).obj w) :=
    (stackFiniteLocallyFree_trans E g₁).inv ≫
      (FiniteLocallyFreeSheaf.pullback g₁.base).map ψ₁ ≫
      (stackFiniteLocallyFree_trans E' ((map e).map g₁)).hom
  have key : ∀ {u : Z.toSchPseudofunctor.CoGrothendieck} (g : w ⟶ u)
      (ψ : E.pullback u ⟶ E'.pullback ((map e).obj u)),
      chartSectionTransfer e E E' g ψ s =
        chartSectionTransfer e E E' (𝟙 w)
          ((stackFiniteLocallyFree_trans E g).inv ≫
            (FiniteLocallyFreeSheaf.pullback g.base).map ψ ≫
            (stackFiniteLocallyFree_trans E' ((map e).map g)).hom) s := by
    intro u g ψ
    let idw : w ⟶ w := 𝟙 w
    obtain ⟨φ_w, hs_w⟩ : ∃ φ_w : Over.mk idw.base ⟶ (MorphismProperty.Over.forget _ _ w.base).obj
        ((totalSpaceScheme w.base).obj (E.pullback w)), bundleChartSection E idw φ_w = s :=
      ⟨(totalSpaceHomEquiv (E.pullback w) (Over.mk idw.base)).symm
        ((Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback idw.base).obj (E.pullback w).obj)).symm
          (((E.pullbackIso w).hom.app (op (Over.mk idw))).hom s)),
        (bundleChartSection_eq_iff E idw _ s).2 rfl⟩
    have hs_g : bundleChartSection E (idw ≫ g)
        ((Over.map g.base).map φ_w ≫ bundleChartTransition E g) = s :=
      (bundleChartSection_transition E idw g φ_w).trans hs_w
    have hs_g' : bundleChartSection E g
        ((Over.isoMk (Iso.refl w.base) (by simp [idw]) :
            Over.mk g.base ≅ (Over.map g.base).obj (Over.mk idw.base)).hom ≫
          (Over.map g.base).map φ_w ≫ bundleChartTransition E g) = s := by
      have htr : ∀ (g' : w ⟶ u) (hg : g' = idw ≫ g)
          (t₁ : Over.mk g'.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
            ((totalSpaceScheme u.base).obj (E.pullback u)))
          (t₂ : Over.mk (idw ≫ g).base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
            ((totalSpaceScheme u.base).obj (E.pullback u))),
          t₁.left = t₂.left → bundleChartSection E g' t₁ = bundleChartSection E (idw ≫ g) t₂ := by
        intro g' hg t₁ t₂ ht; subst hg; congr 1; exact Over.OverMorphism.ext ht
      refine (htr g (Category.id_comp g).symm _ _ ?_).trans hs_g
      simp
    let ψ_loc : E.pullback w ⟶ E'.pullback ((map e).obj w) :=
      (stackFiniteLocallyFree_trans E g).inv ≫
        (FiniteLocallyFreeSheaf.pullback g.base).map ψ ≫
        (stackFiniteLocallyFree_trans E' ((map e).map g)).hom
    have hLHS : chartSectionTransfer e E E' g ψ s =
        bundleChartSection E' ((map e).map g)
          (((Over.isoMk (Iso.refl w.base) (by simp [idw]) :
              Over.mk g.base ≅ (Over.map g.base).obj (Over.mk idw.base)).hom ≫
            (Over.map g.base).map φ_w ≫ bundleChartTransition E g) ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ)) :=
      (congrArg (chartSectionTransfer e E E' g ψ) hs_g'.symm).trans
        (chartSectionTransfer_bundleChartSection e E E' g ψ _)
    have hRHS : chartSectionTransfer e E E' idw ψ_loc s =
        bundleChartSection E' ((map e).map idw)
          (φ_w ≫ (MorphismProperty.Over.forget _ _ w.base).map
            ((totalSpaceScheme w.base).map ψ_loc)) :=
      (congrArg (chartSectionTransfer e E E' idw ψ_loc) hs_w.symm).trans
        (chartSectionTransfer_bundleChartSection e E E' idw ψ_loc _)
    change chartSectionTransfer e E E' g ψ s = chartSectionTransfer e E E' idw ψ_loc s
    rw [hLHS, hRHS, ← bundleChartSection_transition E' ((map e).map idw) ((map e).map g)]
    have hcomp_g : (map e).map idw ≫ (map e).map g = (map e).map g := by
      dsimp only [idw]
      rw [(map e).map_id, Category.id_comp]
    have htr' : ∀ (k₁ k₂ : (map e).obj w ⟶ (map e).obj u) (hk : k₁ = k₂)
        (t₁ : Over.mk k₁.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u))))
        (t₂ : Over.mk k₂.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u)))),
        t₁.left = t₂.left → bundleChartSection E' k₁ t₁ = bundleChartSection E' k₂ t₂ := by
      intro k₁ k₂ hk t₁ t₂ ht; subst hk; congr 1; exact Over.OverMorphism.ext ht
    refine htr' _ _ hcomp_g.symm _ _ ?_
    -- Compare the two maps into `(totalSpaceScheme u.base).obj (E'.pullback ((map e).obj u))`
    have hnat_pb :
        (Over.map g.base).map ((MorphismProperty.Over.forget _ _ w.base).map
          ((totalSpaceScheme w.base).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ))) ≫
          totalSpacePullbackFst g.base (E'.pullback ((map e).obj u)) =
        totalSpacePullbackFst g.base (E.pullback u) ≫
          (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ) := by
      apply (totalSpaceHomEquiv (E'.pullback ((map e).obj u)) _).injective
      refine (totalSpaceHomEquiv_map_comp_totalSpacePullbackFst g.base
        (E'.pullback ((map e).obj u)) _).trans ?_
      refine Eq.trans ?_ (totalSpaceHomEquiv_comp_map ψ _ _).symm
      have hL0 : totalSpaceHomEquiv
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (E'.pullback ((map e).obj u)))
            ((MorphismProperty.Over.forget _ _ w.base).obj
              ((totalSpaceScheme w.base).obj ((FiniteLocallyFreeSheaf.pullback g.base).obj (E.pullback u))))
            ((MorphismProperty.Over.forget _ _ w.base).map
              ((totalSpaceScheme w.base).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ))) =
          totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback g.base).obj (E.pullback u)) _ (𝟙 _) ≫
            (Scheme.Modules.pullback _).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ).hom := by
        have h := totalSpaceHomEquiv_comp_map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ)
          ((MorphismProperty.Over.forget _ _ w.base).obj
            ((totalSpaceScheme w.base).obj ((FiniteLocallyFreeSheaf.pullback g.base).obj (E.pullback u))))
          (𝟙 _)
        rw [Category.id_comp] at h
        exact h
      rw [hL0]
      have h1 := totalSpaceHomEquiv_map_comp_totalSpacePullbackFst g.base (E.pullback u)
        (𝟙 ((MorphismProperty.Over.forget _ _ w.base).obj
          ((totalSpaceScheme w.base).obj ((FiniteLocallyFreeSheaf.pullback g.base).obj (E.pullback u)))))
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
      rw [h1]
      simp only [Category.assoc]
      congr 1
      let p₀ := ((totalSpaceScheme w.base).obj ((FiniteLocallyFreeSheaf.pullback g.base).obj (E.pullback u))).hom
      have hnat := (Scheme.Modules.pullbackComp p₀ g.base).hom.naturality ψ.hom
      have hbase_hom : ((FiniteLocallyFreeSheaf.pullback g.base).map ψ).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E'.pullback ((map e).obj u))) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E.pullback u)) ≫
          (Scheme.Modules.pullback g.base).map ψ.hom :=
        (congrArg (· ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E'.pullback ((map e).obj u))))
          (FiniteLocallyFreeSheaf.pullback_map_hom g.base ψ)).trans
          ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
            ((congrArg _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)))))
      have h1' : (Scheme.Modules.pullback p₀).map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ).hom ≫
          eqToHom (congrArg (Scheme.Modules.pullback p₀).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E'.pullback ((map e).obj u)))) =
          eqToHom (congrArg (Scheme.Modules.pullback p₀).obj
            (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E.pullback u))) ≫
          (Scheme.Modules.pullback p₀).map ((Scheme.Modules.pullback g.base).map ψ.hom) :=
        ((congrArg (_ ≫ ·) (eqToHom_map (Scheme.Modules.pullback p₀) _).symm).trans
          ((Scheme.Modules.pullback p₀).map_comp _ _).symm).trans
          ((congrArg (Scheme.Modules.pullback p₀).map hbase_hom).trans
            (((Scheme.Modules.pullback p₀).map_comp _ _).trans
              (congrArg (· ≫ _) (eqToHom_map (Scheme.Modules.pullback p₀) _))))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Scheme.Modules.pullbackComp p₀ g.base).hom.app (E'.pullback ((map e).obj u)).obj)
          h1').trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat)))
    have hLHS_over :
        (Over.map g.base).map φ_w ≫ bundleChartTransition E g ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ) =
          (Over.map g.base).map (φ_w ≫ (MorphismProperty.Over.forget _ _ w.base).map
            ((totalSpaceScheme w.base).map ψ_loc)) ≫ bundleChartTransition E' ((map e).map g) := by
      let Fw := (totalSpaceScheme w.base) ⋙ (MorphismProperty.Over.forget _ _ w.base) ⋙ Over.map g.base
      have hnat_pb' : Fw.map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) ≫
            totalSpacePullbackFst g.base (E'.pullback ((map e).obj u)) =
          totalSpacePullbackFst g.base (E.pullback u) ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ) :=
        hnat_pb
      have hmid : Fw.map (stackFiniteLocallyFree_trans E g).inv ≫
            totalSpacePullbackFst g.base (E.pullback u) ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ) =
          Fw.map ψ_loc ≫ Fw.map (stackFiniteLocallyFree_trans E' ((map e).map g)).inv ≫
            totalSpacePullbackFst g.base (E'.pullback ((map e).obj u)) := by
        rw [← hnat_pb', ← Category.assoc (Fw.map (stackFiniteLocallyFree_trans E g).inv)]
        have hcomp : Fw.map ψ_loc ≫ Fw.map (stackFiniteLocallyFree_trans E' ((map e).map g)).inv =
            Fw.map (stackFiniteLocallyFree_trans E g).inv ≫
              Fw.map ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) :=
          (Fw.map_comp ψ_loc (stackFiniteLocallyFree_trans E' ((map e).map g)).inv).symm.trans
            ((congrArg Fw.map
              ((Category.assoc (stackFiniteLocallyFree_trans E g).inv _ _).trans
                (congrArg ((stackFiniteLocallyFree_trans E g).inv ≫ ·)
                  ((Category.assoc ((FiniteLocallyFreeSheaf.pullback g.base).map ψ) _ _).trans
                    ((congrArg ((FiniteLocallyFreeSheaf.pullback g.base).map ψ ≫ ·)
                      (stackFiniteLocallyFree_trans E' ((map e).map g)).hom_inv_id).trans
                      (Category.comp_id _)))))).trans
              (Fw.map_comp (stackFiniteLocallyFree_trans E g).inv
                ((FiniteLocallyFreeSheaf.pullback g.base).map ψ)))
        exact (congrArg (· ≫ totalSpacePullbackFst g.base (E'.pullback ((map e).obj u)))
          hcomp.symm).trans (Category.assoc _ _ _)
      rw [bundleChartTransition_eq, bundleChartTransition_eq, Category.assoc]
      change (Over.map g.base).map φ_w ≫ (Fw.map (stackFiniteLocallyFree_trans E g).inv ≫
            totalSpacePullbackFst g.base (E.pullback u) ≫
            (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map ψ)) = _
      rw [hmid]
      refine Eq.trans ?_ (congrArg (· ≫ Fw.map (stackFiniteLocallyFree_trans E' ((map e).map g)).inv ≫
        totalSpacePullbackFst g.base (E'.pullback ((map e).obj u)))
        ((Over.map g.base).map_comp φ_w _).symm)
      exact (Category.assoc _ _ _).symm
    have hL := congrArg CommaMorphism.left hLHS_over
    simp only [Over.comp_left, Over.map_map_left] at hL ⊢
    change (𝟙 w.base ≫ φ_w.left ≫ (bundleChartTransition E g).left) ≫ _ = _
    rw [Category.id_comp, Category.assoc]
    exact hL
  rw [key g₁ ψ₁, key g₂ ψ₂, h]

/-- **Gluing a section-presheaf isomorphism from an fppf/étale cover.**
Given a family of test points `u : I → Z.CoGrothendieck` covering `Z` in the restricted fppf
topology, a family of local bundle isomorphisms `ψ i : E|_{u i} ≅ E'|_{e(u i)}`, and compatibility
of `chartSectionTransfer` on all overlaps, there exists a global isomorphism of section presheaves
`α : (E.carrier.val.presheaf ⋙ forget) ≅ (map e).op ⋙ (E'.carrier.val.presheaf ⋙ forget)`
restricting on every slice over `u i` to `chartSectionTransfer e E E' a (ψ i).hom`. -/
theorem exists_sectionIso_of_etaleCover {Z Z' : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z Z')
    (E : StackFiniteLocallyFreeModule Z) (E' : StackFiniteLocallyFreeModule Z')
    {I : Type*} (u : I → Z.toSchPseudofunctor.CoGrothendieck)
    (hcov : ((forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop u)
    (ψ : ∀ i, E.pullback (u i) ≅ E'.pullback ((map e).obj (u i)))
    (hcompat : ∀ (i₁ i₂ : I) (w : Z.toSchPseudofunctor.CoGrothendieck)
      (g₁ : w ⟶ u i₁) (g₂ : w ⟶ u i₂)
      (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)),
      chartSectionTransfer e E E' g₁ (ψ i₁).hom s =
        chartSectionTransfer e E E' g₂ (ψ i₂).hom s) :
    ∃ α : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
        (map e).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat),
      ∀ (i : I) {w : Z.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ u i)
        (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op w)),
        α.hom.app (op w) s = chartSectionTransfer e E E' a (ψ i).hom s := by
  let J := (forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let FE := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let FE' := (map e).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
  have hSheafE : Presheaf.IsSheaf J FE := by
    have : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      E.carrier.isSheaf
  have hSheafE' : Presheaf.IsSheaf J FE' := by
    have : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat.{u})
      (stackFiniteLocallyFree_pullback_isSheaf e E')
  have hcompatInv : ∀ (i₁ i₂ : I) (w : Z.toSchPseudofunctor.CoGrothendieck)
      (g₁ : w ⟶ u i₁) (g₂ : w ⟶ u i₂)
      (t : FE'.obj (op w)),
      chartSectionTransferInv e E E' g₁ (ψ i₁).inv t =
        chartSectionTransferInv e E E' g₂ (ψ i₂).inv t := by
    intro i₁ i₂ w g₁ g₂ t
    let s := chartSectionTransferInv e E E' g₂ (ψ i₂).inv t
    have h1 := hcompat i₁ i₂ w g₁ g₂ s
    have h2 := chartSectionTransfer_chartSectionTransferInv e E E' g₂ (ψ i₂) t
    have h3 : chartSectionTransfer e E E' g₁ (ψ i₁).hom s = t := h1.trans h2
    exact (congrArg (chartSectionTransferInv e E E' g₁ (ψ i₁).inv) h3.symm).trans
      (chartSectionTransferInv_chartSectionTransfer e E E' g₁ (ψ i₁) s)
  -- Glue `α_hom` on each object `z` and section `s : FE.obj (op z)`
  have hglueHom : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : FE.obj (op z)),
      ∃! t : FE'.obj (op z),
        ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
          FE'.map g.op t = chartSectionTransfer e E E' a (ψ i).hom (FE.map g.op s) := by
    intro z s
    let S : Sieve z := Sieve.ofObjects u z
    have hS : S ∈ J z := hcov z
    let fam : Presieve.FamilyOfElements FE' S.arrows := fun w g hg =>
      let i := Classical.choose hg
      let a := Classical.choice (Classical.choose_spec hg)
      chartSectionTransfer e E E' a (ψ i).hom (FE.map g.op s)
    have hfam_eq : ∀ {w : Z.toSchPseudofunctor.CoGrothendieck} (g : w ⟶ z) (hg : S.arrows g)
        (i : I) (a : w ⟶ u i),
        fam g hg = chartSectionTransfer e E E' a (ψ i).hom (FE.map g.op s) := by
      intro w g hg i a
      exact hcompat (Classical.choose hg) i w (Classical.choice (Classical.choose_spec hg)) a
        (FE.map g.op s)
    have hfam_compat : fam.Compatible := by
      intro w₁ w₂ w' h₁ h₂ g₁ g₂ hg₁ hg₂ heq
      obtain ⟨i₁, ⟨a₁⟩⟩ := hg₁
      obtain ⟨i₂, ⟨a₂⟩⟩ := hg₂
      rw [hfam_eq g₁ ⟨i₁, ⟨a₁⟩⟩ i₁ a₁, hfam_eq g₂ ⟨i₂, ⟨a₂⟩⟩ i₂ a₂]
      have hmap : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck} (f₁ : a ⟶ b) (f₂ : b ⟶ z),
          FE.map f₁.op (FE.map f₂.op s) = FE.map (f₁ ≫ f₂).op s := fun f₁ f₂ => by
        rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
      have hL : FE'.map h₁.op (chartSectionTransfer e E E' a₁ (ψ i₁).hom (FE.map g₁.op s)) =
          chartSectionTransfer e E E' (h₁ ≫ a₁) (ψ i₁).hom (FE.map (h₁ ≫ g₁).op s) :=
        (chartSectionTransfer_natural e E E' h₁ a₁ (ψ i₁).hom (FE.map g₁.op s)).symm.trans
          (congrArg (chartSectionTransfer e E E' (h₁ ≫ a₁) (ψ i₁).hom) (hmap h₁ g₁))
      have hR : FE'.map h₂.op (chartSectionTransfer e E E' a₂ (ψ i₂).hom (FE.map g₂.op s)) =
          chartSectionTransfer e E E' (h₂ ≫ a₂) (ψ i₂).hom (FE.map (h₂ ≫ g₂).op s) :=
        (chartSectionTransfer_natural e E E' h₂ a₂ (ψ i₂).hom (FE.map g₂.op s)).symm.trans
          (congrArg (chartSectionTransfer e E E' (h₂ ≫ a₂) (ψ i₂).hom) (hmap h₂ g₂))
      refine hL.trans ?_
      rw [heq]
      exact (hcompat i₁ i₂ w' (h₁ ≫ a₁) (h₂ ≫ a₂) (FE.map (h₂ ≫ g₂).op s)).trans hR.symm
    obtain ⟨t, ht, ht_uniq⟩ := ((isSheaf_iff_isSheaf_of_type J FE').1 hSheafE' S hS) fam hfam_compat
    refine ⟨t, fun w g i a => ?_, fun t' ht' => ht_uniq t' fun w g hg => ?_⟩
    · exact (ht g ⟨i, ⟨a⟩⟩).trans (hfam_eq g ⟨i, ⟨a⟩⟩ i a)
    · obtain ⟨i, ⟨a⟩⟩ := hg
      exact (ht' w g i a).trans (hfam_eq g ⟨i, ⟨a⟩⟩ i a).symm
  -- Glue `α_inv` on each object `z` and section `t : FE'.obj (op z)`
  have hglueInv : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : FE'.obj (op z)),
      ∃! s : FE.obj (op z),
        ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
          FE.map g.op s = chartSectionTransferInv e E E' a (ψ i).inv (FE'.map g.op t) := by
    intro z t
    let S : Sieve z := Sieve.ofObjects u z
    have hS : S ∈ J z := hcov z
    let fam : Presieve.FamilyOfElements FE S.arrows := fun w g hg =>
      let i := Classical.choose hg
      let a := Classical.choice (Classical.choose_spec hg)
      chartSectionTransferInv e E E' a (ψ i).inv (FE'.map g.op t)
    have hfam_eq : ∀ {w : Z.toSchPseudofunctor.CoGrothendieck} (g : w ⟶ z) (hg : S.arrows g)
        (i : I) (a : w ⟶ u i),
        fam g hg = chartSectionTransferInv e E E' a (ψ i).inv (FE'.map g.op t) := by
      intro w g hg i a
      exact hcompatInv (Classical.choose hg) i w (Classical.choice (Classical.choose_spec hg)) a
        (FE'.map g.op t)
    have hfam_compat : fam.Compatible := by
      intro w₁ w₂ w' h₁ h₂ g₁ g₂ hg₁ hg₂ heq
      obtain ⟨i₁, ⟨a₁⟩⟩ := hg₁
      obtain ⟨i₂, ⟨a₂⟩⟩ := hg₂
      rw [hfam_eq g₁ ⟨i₁, ⟨a₁⟩⟩ i₁ a₁, hfam_eq g₂ ⟨i₂, ⟨a₂⟩⟩ i₂ a₂]
      have hmap : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck} (f₁ : a ⟶ b) (f₂ : b ⟶ z),
          FE'.map f₁.op (FE'.map f₂.op t) = FE'.map (f₁ ≫ f₂).op t := fun f₁ f₂ => by
        rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
      have hL : FE.map h₁.op (chartSectionTransferInv e E E' a₁ (ψ i₁).inv (FE'.map g₁.op t)) =
          chartSectionTransferInv e E E' (h₁ ≫ a₁) (ψ i₁).inv (FE'.map (h₁ ≫ g₁).op t) :=
        (chartSectionTransferInv_natural e E E' h₁ a₁ (ψ i₁).inv (FE'.map g₁.op t)).symm.trans
          (congrArg (chartSectionTransferInv e E E' (h₁ ≫ a₁) (ψ i₁).inv) (hmap h₁ g₁))
      have hR : FE.map h₂.op (chartSectionTransferInv e E E' a₂ (ψ i₂).inv (FE'.map g₂.op t)) =
          chartSectionTransferInv e E E' (h₂ ≫ a₂) (ψ i₂).inv (FE'.map (h₂ ≫ g₂).op t) :=
        (chartSectionTransferInv_natural e E E' h₂ a₂ (ψ i₂).inv (FE'.map g₂.op t)).symm.trans
          (congrArg (chartSectionTransferInv e E E' (h₂ ≫ a₂) (ψ i₂).inv) (hmap h₂ g₂))
      refine hL.trans ?_
      rw [heq]
      exact (hcompatInv i₁ i₂ w' (h₁ ≫ a₁) (h₂ ≫ a₂) (FE'.map (h₂ ≫ g₂).op t)).trans hR.symm
    obtain ⟨s, hs, hs_uniq⟩ := ((isSheaf_iff_isSheaf_of_type J FE).1 hSheafE S hS) fam hfam_compat
    refine ⟨s, fun w g i a => ?_, fun s' hs' => hs_uniq s' fun w g hg => ?_⟩
    · exact (hs g ⟨i, ⟨a⟩⟩).trans (hfam_eq g ⟨i, ⟨a⟩⟩ i a)
    · obtain ⟨i, ⟨a⟩⟩ := hg
      exact (hs' w g i a).trans (hfam_eq g ⟨i, ⟨a⟩⟩ i a).symm
  let homApp (z : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (s : FE.obj z) : FE'.obj z :=
    (hglueHom z.unop s).choose
  let invApp (z : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ) (t : FE'.obj z) : FE.obj z :=
    (hglueInv z.unop t).choose
  have hhom_spec : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : FE.obj (op z))
      (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
      FE'.map g.op (homApp (op z) s) = chartSectionTransfer e E E' a (ψ i).hom (FE.map g.op s) :=
    fun z s => (hglueHom z s).choose_spec.1
  have hhom_uniq : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : FE.obj (op z))
      (t : FE'.obj (op z)),
      (∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
        FE'.map g.op t = chartSectionTransfer e E E' a (ψ i).hom (FE.map g.op s)) →
      t = homApp (op z) s :=
    fun z s t ht => (hglueHom z s).choose_spec.2 t ht
  have hinv_spec : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : FE'.obj (op z))
      (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
      FE.map g.op (invApp (op z) t) = chartSectionTransferInv e E E' a (ψ i).inv (FE'.map g.op t) :=
    fun z t => (hglueInv z t).choose_spec.1
  have hinv_uniq : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : FE'.obj (op z))
      (s : FE.obj (op z)),
      (∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (g : w ⟶ z) (i : I) (a : w ⟶ u i),
        FE.map g.op s = chartSectionTransferInv e E E' a (ψ i).inv (FE'.map g.op t)) →
      s = invApp (op z) t :=
    fun z t s hs => (hglueInv z t).choose_spec.2 s hs
  let αHom : FE ⟶ FE' :=
    { app := fun z => TypeCat.ofHom (homApp z)
      naturality := fun {z₁ z₂} f => by
        ext s
        change homApp z₂ (FE.map f s) = FE'.map f (homApp z₁ s)
        symm
        refine hhom_uniq z₂.unop (FE.map f s) (FE'.map f (homApp z₁ s)) fun w g i a => ?_
        have h1 : FE'.map g.op (FE'.map f (homApp z₁ s)) = FE'.map (g ≫ f.unop).op (homApp z₁ s) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        have h2 : FE.map g.op (FE.map f s) = FE.map (g ≫ f.unop).op s := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        rw [h1, h2]
        exact hhom_spec z₁.unop s w (g ≫ f.unop) i a }
  let αInv : FE' ⟶ FE :=
    { app := fun z => TypeCat.ofHom (invApp z)
      naturality := fun {z₁ z₂} f => by
        ext t
        change invApp z₂ (FE'.map f t) = FE.map f (invApp z₁ t)
        symm
        refine hinv_uniq z₂.unop (FE'.map f t) (FE.map f (invApp z₁ t)) fun w g i a => ?_
        have h1 : FE.map g.op (FE.map f (invApp z₁ t)) = FE.map (g ≫ f.unop).op (invApp z₁ t) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        have h2 : FE'.map g.op (FE'.map f t) = FE'.map (g ≫ f.unop).op t := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        rw [h1, h2]
        exact hinv_spec z₁.unop t w (g ≫ f.unop) i a }
  let α : FE ≅ FE' :=
    { hom := αHom
      inv := αInv
      hom_inv_id := by
        apply NatTrans.ext
        funext z
        ext s
        change invApp z (homApp z s) = s
        symm
        refine hinv_uniq z.unop (homApp z s) s fun w g i a => ?_
        rw [hhom_spec z.unop s w g i a, chartSectionTransferInv_chartSectionTransfer]
      inv_hom_id := by
        apply NatTrans.ext
        funext z
        ext t
        change homApp z (invApp z t) = t
        symm
        refine hhom_uniq z.unop (invApp z t) t fun w g i a => ?_
        rw [hinv_spec z.unop t w g i a, chartSectionTransfer_chartSectionTransferInv] }
  refine ⟨α, fun i w a s => ?_⟩
  have h1 := hhom_spec w s w (𝟙 w) i a
  have hFEid : FE.map (𝟙 w).op s = s := by rw [op_id, CategoryTheory.Functor.map_id]; rfl
  have hFE'id : FE'.map (𝟙 w).op (homApp (op w) s) = homApp (op w) s := by
    rw [op_id, CategoryTheory.Functor.map_id]; rfl
  rw [hFEid, hFE'id] at h1
  exact h1

end HodgeAtoms.Stack
