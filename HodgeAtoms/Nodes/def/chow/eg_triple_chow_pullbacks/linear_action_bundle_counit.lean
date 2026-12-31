module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_cocycle
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory
section LinearizedBundle

def cocycleEquivCounit {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (Q_V Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    (hSub : ∀ x, Subsingleton (Q_pt.obj x))
    (hPt : ∀ x, Q_pt.obj x)
    (coords : ∀ x, Q_V.obj x ≃ (ULift.{u} (Fin r) → Γ(x.base.unop.left, ⊤)))
    (L : ∀ (U : Over S), (U ⟶ G.X) →
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)))
    (hcoords_map : ∀ {x y : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (φ : x ⟶ y)
      (v : Q_V.obj x),
      coords y (Q_V.map φ v) =
        L y.base.unop (deloopedGrpElem G φ) (fun i => φ.base.unop.left.appTop (coords x v i)))
    (hL_one : ∀ U s, L U (1 : U ⟶ G.X) s = s)
    (hL_mul : ∀ U g₁ g₂ s, L U (g₁ * g₂) s = L U g₁ (L U g₂ s))
    (hL_nat : ∀ {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
      (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)),
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i))) :
    let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      L hL_one hL_mul hL_nat
    let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
    cocycleEquivBwd G r Q_V Q_pt coords L hcoords_map hL_one hL_mul hL_nat ⋙
      cocycleEquivFwd G r Q_V Q_pt hSub hPt coords L hcoords_map hL_one hL_mul hL_nat ≅
      𝟭 Sec.Elements :=
  NatIso.ofComponents
    (fun y =>
      { hom := ⟨⟨𝟙 y.1.base, discreteCat_hom_of_eq ((hSub y.1.base).elim _ _)⟩, by
          let v : ULift.{u} (Fin r) → Γ(y.1.base.base.unop.left, ⊤) := y.2
          have hbase_id : (Grothendieck.Hom.base (𝟙 y.1.base)).unop = 𝟙 y.1.base.base.unop := by
            erw [Grothendieck.id_base, unop_id]
          change L y.1.base.base.unop (deloopedGrpElem G (𝟙 y.1.base))
            (fun i => (Grothendieck.Hom.base (𝟙 y.1.base)).unop.left.appTop
              (coords y.1.base ((coords y.1.base).symm v) i)) = v
          simp only [Equiv.apply_symm_apply]
          rw [deloopedGrpElem_id, hbase_id, hL_one]
          funext i
          change (Scheme.Hom.appTop (𝟙 y.1.base.base.unop.left)) (v i) = v i; simp⟩
        inv := ⟨⟨𝟙 y.1.base, discreteCat_hom_of_eq ((hSub y.1.base).elim _ _)⟩, by
          let v : ULift.{u} (Fin r) → Γ(y.1.base.base.unop.left, ⊤) := y.2
          have hbase_id : (Grothendieck.Hom.base (𝟙 y.1.base)).unop = 𝟙 y.1.base.base.unop := by
            erw [Grothendieck.id_base, unop_id]
          change L y.1.base.base.unop (deloopedGrpElem G (𝟙 y.1.base))
            (fun i => (Grothendieck.Hom.base (𝟙 y.1.base)).unop.left.appTop (v i)) =
            coords y.1.base ((coords y.1.base).symm v)
          rw [Equiv.apply_symm_apply, deloopedGrpElem_id, hbase_id, hL_one]
          funext i
          change (Scheme.Hom.appTop (𝟙 y.1.base.base.unop.left)) (v i) = v i; simp⟩
        hom_inv_id := by
          apply Functor.Elements.Hom.ext
          exact Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) (Discrete.hom_eq)
        inv_hom_id := by
          apply Functor.Elements.Hom.ext
          exact Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) (Discrete.hom_eq) })
    (fun φ => by
      apply Functor.Elements.Hom.ext
      exact Pseudofunctor.Grothendieck.Hom.ext _ _
        ((Category.comp_id φ.1.base).trans (Category.id_comp φ.1.base).symm)
        (Discrete.hom_eq))


end LinearizedBundle

end HodgeAtoms.Stack
