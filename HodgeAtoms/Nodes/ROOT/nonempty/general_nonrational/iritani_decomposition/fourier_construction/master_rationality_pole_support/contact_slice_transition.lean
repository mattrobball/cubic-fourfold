module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.Module
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A comparison on the two slices compatible on all tests respects the Cartesian transition. -/
theorem contact_slice_transition {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y)
    {U : x.base.Modules} {V : y.base.Modules}
    (c : (Scheme.Modules.pullback k.base).obj V ≅ U)
    (e : (B.pullback x).obj ≅ U) (g : (B.pullback y).obj ≅ V)
    (h : ∀ {z : Q.toSchPseudofunctor.CoGrothendieck} (b : z ⟶ x),
      (B.pullbackIso x).hom.app (op (Over.mk b)) ≫
        ((Scheme.Modules.pullback b.base).map e.hom).val.app (op ⊤) =
      ((B.pullbackIso y).hom.app (op (Over.mk (b ≫ k))) ≫
        ((Scheme.Modules.pullback (b ≫ k).base).map g.hom).val.app (op ⊤)) ≫
        ((Scheme.Modules.pullbackComp b.base k.base).inv.app V ≫
          (Scheme.Modules.pullback b.base).map c.hom).val.app (op ⊤)) :
    (stackFiniteLocallyFree_trans B k).hom.hom ≫ e.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
        (Scheme.Modules.pullback k.base).map g.hom ≫ c.hom := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Wo
  let W : x.base.Opens := Wo.unop
  apply ModuleCat.hom_ext
  ext s
  let A := (B.pullback y).obj
  let φ := (Scheme.Modules.pullback k.base).map g.hom ≫ c.hom
  let s₀ : Γ((Scheme.Modules.pullback k.base).obj A, W) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y))).app W s
  let z : Q.toSchPseudofunctor.CoGrothendieck :=
    ⟨W.toScheme, (Q.toSchPseudofunctor.map (Quiver.Hom.toLoc (op W.ι))).toFunctor.obj x.fiber⟩
  let b : z ⟶ x := ⟨W.ι, 𝟙 _⟩
  let a := op (Over.mk (b ≫ k))
  let t := Scheme.Modules.bigSectionsRestrictLE A W.ι
    (rfl : W.ι ≫ k.base = W.ι ≫ k.base) W ⊤ (by simp) s₀
  let β := W.ι.pullbackSectionsLE (B.pullback x).obj W ⊤ (by simp)
  have hβ : Function.Bijective β :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (B.pullback x).obj W ⊤ rfl
  have hl : β ((stackFiniteLocallyFree_trans B k).hom.hom.app W s) =
      (B.pullbackIso x).hom.app (op (Over.mk b)) ((B.pullbackIso y).inv.app a t) := by
    change β ((Equiv.ofBijective β hβ).symm _) = _
    exact (Equiv.ofBijective β hβ).apply_symm_apply _
  have hm : (Scheme.Modules.pullback (b ≫ k).base).map g.hom ≫
        (Scheme.Modules.pullbackComp b.base k.base).inv.app V ≫
          (Scheme.Modules.pullback b.base).map c.hom =
      (Scheme.Modules.pullbackComp W.ι k.base).inv.app A ≫
        (Scheme.Modules.pullback W.ι).map φ := by
    exact ((Scheme.Modules.pullbackComp b.base k.base).inv.naturality_assoc g.hom
      ((Scheme.Modules.pullback b.base).map c.hom)).trans (by
        dsimp [φ, A, b]
        rw [Functor.map_comp])
  have hh := congrArg (fun f => (B.pullbackIso y).inv.app a ≫ f) (h b)
  have hcancel := congrArg (fun f => f.app a) (B.pullbackIso y).inv_hom_id
  simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app] at hcancel
  change (B.pullbackIso y).inv.app a ≫ _ =
    (B.pullbackIso y).inv.app a ≫ ((B.pullbackIso y).hom.app a ≫ _) ≫ _ at hh
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hcancel, Category.id_comp] at hh
  have hh' :
      ((Scheme.Modules.pullback W.ι).map e.hom).app ⊤
        ((B.pullbackIso x).hom.app (op (Over.mk b)) ((B.pullbackIso y).inv.app a t)) =
      ((Scheme.Modules.pullbackComp W.ι k.base).inv.app A ≫
        (Scheme.Modules.pullback W.ι).map φ).app ⊤ t := by
    rw [← hm]
    exact congrArg (fun f => f t) hh
  apply (Scheme.Modules.bijective_pullbackSectionsLE_ι U W ⊤ rfl).injective
  change W.ι.pullbackSectionsLE U W ⊤ (by simp)
      (e.hom.app W ((stackFiniteLocallyFree_trans B k).hom.hom.app W s)) =
    W.ι.pullbackSectionsLE U W ⊤ (by simp) (φ.app W s₀)
  rw [← Scheme.Hom.pullbackSectionsLE_naturality, ← Scheme.Hom.pullbackSectionsLE_naturality W.ι _ W ⊤ _ φ s₀]
  rw [show W.ι.pullbackSectionsLE (B.pullback x).obj W ⊤ (by simp) = β from rfl, hl, hh']
  dsimp only [t]
  rw [Scheme.Modules.bigSectionsRestrictLE_apply]
  have hid :
      ((Scheme.Modules.pullbackComp W.ι k.base).hom.app A ≫
        (Scheme.Modules.pullbackCongr (rfl : W.ι ≫ k.base = W.ι ≫ k.base)).hom.app A) ≫
        (Scheme.Modules.pullbackComp W.ι k.base).inv.app A ≫
          (Scheme.Modules.pullback W.ι).map φ =
        (Scheme.Modules.pullback W.ι).map φ := by
    change ((Scheme.Modules.pullbackComp W.ι k.base).hom.app A ≫ 𝟙 _) ≫
      (Scheme.Modules.pullbackComp W.ι k.base).inv.app A ≫ _ = _
    rw [Category.comp_id, Iso.hom_inv_id_app_assoc]
  exact congrArg (fun f => f.app ⊤
    (W.ι.pullbackSectionsLE ((Scheme.Modules.pullback k.base).obj A) W ⊤ (by simp) s₀)) hid

end HodgeAtoms
