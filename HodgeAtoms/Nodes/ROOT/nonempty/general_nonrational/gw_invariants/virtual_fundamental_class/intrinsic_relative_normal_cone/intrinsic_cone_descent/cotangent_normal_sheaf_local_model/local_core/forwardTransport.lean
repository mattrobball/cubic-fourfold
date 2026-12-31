module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.liftChange
public import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardTotalTransport {A Z : StackInGroupoids.{0}}
    {N X M D : Type*} [Category* N] [Category* X] [Category* M] [Category* D]
    {p : N ⥤ X} {r : M ⥤ D} {W : X} {q : D}
    (E : A.toSchPseudofunctor.CoGrothendieck ⥤ CostructuredArrow p W) [E.IsEquivalence]
    (G : Z.toSchPseudofunctor.CoGrothendieck ⥤ CostructuredArrow r q) [G.IsEquivalence]
    (n : N ⥤ M) [n.IsEquivalence] (b : X ⥤ D) [b.IsEquivalence]
    (s : n ⋙ r ≅ p ⋙ b) (i : b.obj W ≅ q) (B : D ⥤ Scheme.{0})
    (a : E ⋙ CostructuredArrow.proj p W ⋙ n ⋙ r ⋙ B ≅ forget A.toSchPseudofunctor)
    (z : G ⋙ CostructuredArrow.proj r q ⋙ r ⋙ B ≅ forget Z.toSchPseudofunctor) :
    ∃ φ : StackInGroupoids.Hom Z A, φ.IsFiberwiseEquiv ∧
      ∃ α : map φ ⋙ E ⋙ CostructuredArrow.proj p W ⋙ n ≅ G ⋙ CostructuredArrow.proj r q,
        ∀ x, let y := (map φ).obj x
             (r.map (α.hom.app x) ≫ (G.obj x).hom =
               s.hom.app (E.obj y).left ≫ b.map (E.obj y).hom ≫ i.hom) ∧
             B.map (r.map (α.inv.app x)) ≫ a.hom.app y = z.hom.app x := by
  let K := CostructuredArrow.map₂ s.hom i.hom
  let L := CostructuredArrow.proj r q ⋙ r ⋙ B
  have hK : K.IsEquivalence := CostructuredArrow.isEquivalenceMap₂ _ _
  obtain ⟨φ, j, hj⟩ := strongTrans_of_comparison
    (F := Z.toSchPseudofunctor) (H := A.toSchPseudofunctor)
    (fun U => A.isGroupoid U.unop) L (E ⋙ K) G a z
  have h : (map φ ⋙ E ⋙ K).IsEquivalence := Functor.isEquivalence_of_iso j
  have hφ := Functor.isEquivalence_of_comp_right (map φ) (E ⋙ K)
  refine ⟨φ, isFiberwiseEquiv_of_map_isEquivalence (V := Z) (L := A) φ hφ,
    Functor.isoWhiskerRight j.symm (CostructuredArrow.proj r q), fun x => ?_⟩
  exact ⟨CostructuredArrow.w (j.inv.app x), hj x⟩

end HodgeAtoms.Stack.CotangentLocal
