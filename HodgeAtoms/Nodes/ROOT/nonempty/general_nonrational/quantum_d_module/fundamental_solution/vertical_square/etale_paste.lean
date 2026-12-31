module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonProjections

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
open Stacks.CategoryTheory.Limits.CategoricalPullback
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
local notation "cmp" => Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison

/-- Paste the base change of a family with its presentation as a fibre product,
retaining the prescribed comparison to the second projection. -/
theorem verticalEtalePaste {M N C D U : Type*}
    [Category* M] [Category* N] [Category* C] [Category* D] [Category* U]
    (p : M ⥤ D) (q : C ⥤ D) (k : N ⥤ M) (r : U ⥤ N)
    (ρ : U ⥤ C) (θ : U ⥤ CategoricalPullback p q)
    (a : θ ⋙ CategoricalPullback.π₁ p q ≅ r ⋙ k)
    (b : θ ⋙ CategoricalPullback.π₂ p q ≅ ρ)
    (e : r ⋙ k ⋙ p ≅ ρ ⋙ q)
    (h : ∀ x, p.map (a.hom.app x) ≫ e.hom.app x =
      (θ.obj x).iso.hom ≫ q.map (b.hom.app x))
    (ha : (cmp θ r (CategoricalPullback.π₁ p q) k a).IsEquivalence) :
    (cmp r ρ (k ⋙ p) q e).IsEquivalence := by
  let f := CategoricalPullback.π₁ p q
  let g := CategoricalPullback.π₂ p q
  let c := CatCommSq.iso f g p q
  have hc : (cmp f g p q c).IsEquivalence := by
    have he : cmp f g p q c = 𝟭 _ := squareComparison_proj p q (𝟭 _)
    rw [he]
    infer_instance
  have := squareComparison_symm_isEquivalence f g p q c hc
  have ht := (isEquivalence_squareComparison_paste_iff θ r f k a g q p c.symm).2 ha
  have ht' := (isEquivalence_squareComparison_congr_top _ _ _ _
    (pasteFiller θ r f k a g q p c.symm) ρ b).1 ht
  have he : topIsoFiller (θ ⋙ g) r q (k ⋙ p) (pasteFiller θ r f k a g q p c.symm) ρ b = e.symm := by
    ext x
    rw [topIsoFiller_hom_app, pasteFiller_hom_app]
    change q.map (b.inv.app x) ≫ (θ.obj x).iso.inv ≫ p.map (a.hom.app x) = e.inv.app x
    rw [← cancel_mono (e.hom.app x), Category.assoc, Category.assoc, h,
      Iso.inv_hom_id_assoc, ← q.map_comp, Iso.inv_hom_id_app, q.map_id, Iso.inv_hom_id_app]
    rfl
  rw [he] at ht'
  exact squareComparison_symm_isEquivalence _ _ _ _ e.symm ht'

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false
local notation "fib[" f "," Z "]" => (Pseudofunctor.StrongTrans.app f ⟨op Z⟩).toFunctor
local notation "cell[" e "," Z "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op Z⟩)

/-- The prescribed evaluation square after étale restriction is Cartesian
on each test scheme, with its given cell. -/
theorem verticalEtaleCartesian {M N C D U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M D) (q : StackInGroupoids.Hom C D)
    (k : StackInGroupoids.Hom N M) (r : StackInGroupoids.Hom U N)
    (ρ : StackInGroupoids.Hom U C)
    (ec : (r ≫ k.vcomp p : St[U] ⟶ St[D]) ≅ ρ ≫ q)
    (θ : StackInGroupoids.Hom U (twoFibreProductStack p q))
    (sq : TwoCartesianSquareAt (Y := St[U]) (TauCeti.Stack.twoFiberProduct.fst p q) k θ r)
    (eρ : (θ ≫ TauCeti.Stack.twoFiberProduct.snd p q : St[U] ⟶ St[C]) ≅ ρ)
    (hpt : ∀ (Z : Scheme.{0}) (x : (St[U]).obj ⟨op Z⟩),
        (p.app ⟨op Z⟩).toFunctor.map (((cartesianSquareCell sq).hom.as.app ⟨op Z⟩).toNatTrans.app x) ≫
          (ec.hom.as.app ⟨op Z⟩).toNatTrans.app x =
        ((twoFibreProductComm p q).hom.as.app ⟨op Z⟩).toNatTrans.app
          ((θ.app ⟨op Z⟩).toFunctor.obj x) ≫
        (q.app ⟨op Z⟩).toFunctor.map ((eρ.hom.as.app ⟨op Z⟩).toNatTrans.app x)) :
    ∀ Z : Scheme.{0}, (cmp fib[r,Z] fib[ρ,Z] fib[k.vcomp p,Z] fib[q,Z] cell[ec,Z]).IsEquivalence := by
  intro Z
  refine verticalEtalePaste fib[p,Z] fib[q,Z] fib[k,Z] fib[r,Z] fib[ρ,Z] fib[θ,Z]
    cell[cartesianSquareCell sq,Z] cell[eρ,Z] cell[ec,Z] ?_
    (isEquivalence_of_twoCartesianSquareAt (cartesianSquareCell sq) sq
      (cartesianSquareCell_eq_comm sq).symm (op Z))
  intro x
  simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact (hpt Z x).trans (congrArg (fun t => t ≫
    (q.app ⟨op Z⟩).toFunctor.map ((eρ.hom.as.app ⟨op Z⟩).toNatTrans.app x))
    (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app p q ⟨op Z⟩
      ((θ.app ⟨op Z⟩).toFunctor.obj x)))

end HodgeAtoms
