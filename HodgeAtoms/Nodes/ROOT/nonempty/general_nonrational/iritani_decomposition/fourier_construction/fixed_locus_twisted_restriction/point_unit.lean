module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_sub.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluation along a section where the character differs from one by a unit
gives an invertible difference on every derived object. -/
theorem bigJFixed_point_unit {S : Scheme.{0}} (M : StackOver S) (hM : IsDeligneMumford M.X) :
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let N := (groupSchemeActionProduct G.X M).X
    ∀ (hN : IsDeligneMumford N) (t : Over.mk (𝟙 S) ⟶ G.X)
      (σ : StackInGroupoids.Hom M.X N),
      σ.vcomp (TauCeti.Stack.twoFiberProduct.fst (schemeOverStack G.X).toBase M.toBase) =
        M.toBase.vcomp (schemeStackMap t.left) →
      ∀ (W : DerivedCategory (DifferentialStackModules N)) (χ : Fin 1 → ℤ),
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1) →
      IsIso ((dmStackDerivedPullback σ hN hM).map
        (derivedUnitAction (Z := N) (splitTorusMonomialMultiplication M χ) W) - 𝟙 ((dmStackDerivedPullback σ hN hM).obj W)) := by
  intro G N hN t σ fst W χ ht
  rw [dmStackDerivedPullback_map_splitTorusMonomial M hN hM σ χ W]
  let f := σ.vcomp (actFst (G := G.X) M.toBase)
  let a := dmMonomialEndo f χ
  have hu : IsIso (a - 𝟙 _) := by
    apply bigJFixed_monomial_sub_iso
    intro U j
    have hf : f = M.toBase.vcomp (schemeStackMap t.left) := fst
    rw [hf]
    let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    let z := (M.toBase.app ⟨j.1⟩).toFunctor.obj x
    have hobj :
        (((M.toBase.vcomp (schemeStackMap t.left)).app ⟨j.1⟩).toFunctor.obj x) =
          ((schemeStackMap t.left).app ⟨j.1⟩).toFunctor.obj z := rfl
    rw [hobj,schemeStackMap_point_down_as,op_comp,Functor.map_comp]
    have H := ht.map (Scheme.Γ.map z.down.as.op).hom
    rw [map_sub,map_one] at H
    exact H
  let X := (dmStackDerivedPullback σ hN hM).obj W
  change IsIso (derivedUnitAction (Z := M.X) a X - 𝟙 X)
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro n
  let Y := (DerivedCategory.homologyFunctor (DifferentialStackModules M.X) n).obj X
  have eq : (λ_ Y).inv ≫ ((a - 𝟙 _) ▷ Y) ≫ (λ_ Y).hom =
      ((λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom) - 𝟙 Y := by
    erw [sub_whiskerRight,Preadditive.sub_comp,Preadditive.comp_sub,
      MonoidalCategory.id_whiskerRight,Category.id_comp,Iso.inv_hom_id]
  erw [Functor.map_sub,homologyFunctor_map_derivedUnitAction,CategoryTheory.Functor.map_id,← eq]
  infer_instance
end HodgeAtoms.Stack
