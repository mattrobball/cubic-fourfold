module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_cell
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_cells
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Terminality of the target charts lifts the comparison to compatible
arrows on the deformation and the special fibre. -/
theorem coneSpecialization_towerArrows
    {W Z Z₁ Dtot Dtot₁ D0 D0₁ : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w₁ : StackInGroupoids.Hom W Z₁}
    {p : StackInGroupoids.Hom Z₁ Z} (h : w₁.vcomp p = w)
    {pr : StackInGroupoids.Hom Dtot Z} {pr₁ : StackInGroupoids.Hom Dtot₁ Z₁}
    {inc : StackInGroupoids.Hom D0 Dtot} {inc₁ : StackInGroupoids.Hom D0₁ Dtot₁}
    {zp : StackInGroupoids.Hom D0 W} {zp₁ : StackInGroupoids.Hom D0₁ W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp pr))
    (hcomm₁ : @Iso (D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from zp₁.vcomp w₁)
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from inc₁.vcomp pr₁))
    {m : StackInGroupoids.Hom Dtot₁ Dtot} {c : StackInGroupoids.Hom D0₁ D0}
    {μ : @Iso (Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from m.vcomp pr)
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from pr₁.vcomp p)}
    {η : @Iso (D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from c.vcomp inc)
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from inc₁.vcomp m)}
    (κ : @Iso (D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (c.vcomp zp) zp₁)
    (hκ : ∀ y : D0₁.toSchPseudofunctor.CoGrothendieck,
        (map w).map ((coGrothendieckMapIso κ).hom.app y) ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            ((congrArg map h.symm).trans (map_comp_eq w₁ p)) ((map zp₁).obj y)) ≫
          (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso hcomm₁).hom.app y) =
        (coGrothendieckMapIso hcomm).hom.app ((Pseudofunctor.CoGrothendieck.map c).obj y) ≫
          (Pseudofunctor.CoGrothendieck.map pr).map ((coGrothendieckMapIso η).hom.app y) ≫
          (coGrothendieckMapIso μ).hom.app ((Pseudofunctor.CoGrothendieck.map inc₁).obj y))
    {t : Z.toSchPseudofunctor.CoGrothendieck} {t₁ : Z₁.toSchPseudofunctor.CoGrothendieck}
    {u u₁ : W.toSchPseudofunctor.CoGrothendieck}
    {d : Dtot.toSchPseudofunctor.CoGrothendieck} {d₁ : Dtot₁.toSchPseudofunctor.CoGrothendieck}
    {y : D0.toSchPseudofunctor.CoGrothendieck} {y₁ : D0₁.toSchPseudofunctor.CoGrothendieck}
    (i : (map w).obj u ⟶ t) (i₁ : (map w₁).obj u₁ ⟶ t₁)
    (a : u₁ ⟶ u) (b : (map p).obj t₁ ⟶ t)
    (hab : (map w).map a ≫ i = eqToHom (Functor.congr_obj
      ((congrArg map h.symm).trans (map_comp_eq w₁ p)) u₁) ≫ (map p).map i₁ ≫ b)
    (δ : (map inc).obj y ⟶ d) (δ₁ : (map inc₁).obj y₁ ⟶ d₁)
    (r : (map pr).obj d ⟶ t) (r₁ : (map pr₁).obj d₁ ⟶ t₁)
    (n : (map zp).obj y ⟶ u) (n₁ : (map zp₁).obj y₁ ⟶ u₁)
    (hn : (map w).map n ≫ i = (coGrothendieckMapIso hcomm).hom.app y ≫ (map pr).map δ ≫ r)
    (hn₁ : (map w₁).map n₁ ≫ i₁ = (coGrothendieckMapIso hcomm₁).hom.app y₁ ≫ (map pr₁).map δ₁ ≫ r₁)
    (hr : Nonempty (IsTerminal (CostructuredArrow.mk r)))
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk n))) :
    ∃ (f : (map m).obj d₁ ⟶ d) (g : (map c).obj y₁ ⟶ y),
      (map pr).map f ≫ r = (coGrothendieckMapIso μ).hom.app d₁ ≫ (map p).map r₁ ≫ b ∧
      (map zp).map g ≫ n = (coGrothendieckMapIso κ).hom.app y₁ ≫ n₁ ≫ a ∧
      (map inc).map g ≫ δ = (coGrothendieckMapIso η).hom.app y₁ ≫ (map m).map δ₁ ≫ f := by
  obtain ⟨f, hf, -⟩ := (terminal_arrow_iff r).1 hr ((map m).obj d₁)
    ((coGrothendieckMapIso μ).hom.app d₁ ≫ (map p).map r₁ ≫ b)
  obtain ⟨g, hg, -⟩ := (terminal_arrow_iff n).1 ht ((map c).obj y₁)
    ((coGrothendieckMapIso κ).hom.app y₁ ≫ n₁ ≫ a)
  refine ⟨f, g, hf, hg, ?_⟩
  have hnatur := coGrothendieckMapIso_naturality_comp zp w inc pr hcomm g
  have hμ := coGrothendieckMapIso_naturality_comp m pr pr₁ p μ δ₁
  let e := (congrArg map h.symm).trans (map_comp_eq w₁ p)
  have hnat : (map w).map n₁ ≫ eqToHom (Functor.congr_obj e u₁) =
      eqToHom (Functor.congr_obj e _) ≫ (map p).map ((map w₁).map n₁) :=
    by simpa only [eqToHom_app, Functor.comp_map] using (eqToHom e).naturality n₁
  let l := (map inc).map g ≫ δ
  let k := (coGrothendieckMapIso η).hom.app y₁ ≫ (map m).map δ₁ ≫ f
  suffices he : (map pr).map l ≫ r = (map pr).map k ≫ r by
    obtain ⟨j, -, hj⟩ := (terminal_arrow_iff r).1 hr _ ((map pr).map k ≫ r)
    exact (hj l he).trans (hj k rfl).symm
  apply (cancel_epi ((coGrothendieckMapIso hcomm).hom.app ((map c).obj y₁))).1
  unfold l k
  rw [Functor.map_comp, Category.assoc, ← Category.assoc, ← hnatur, Category.assoc, ← hn,
    ← Functor.map_comp_assoc, hg, Functor.map_comp_assoc, Functor.map_comp_assoc, hab,
    ← Category.assoc ((map w).map n₁), hnat, Category.assoc, ← Functor.map_comp_assoc,
    hn₁, Functor.map_comp_assoc, Functor.map_comp_assoc]
  rw [← Category.assoc ((map w).map ((coGrothendieckMapIso κ).hom.app y₁)),
    ← Category.assoc, Category.assoc _ _ ((map p).map ((coGrothendieckMapIso hcomm₁).hom.app y₁)), hκ]
  simp only [Functor.map_comp, Category.assoc, hf]
  rw [← Category.assoc ((map pr).map ((map m).map δ₁)), hμ, Category.assoc]

end HodgeAtoms.Stack
