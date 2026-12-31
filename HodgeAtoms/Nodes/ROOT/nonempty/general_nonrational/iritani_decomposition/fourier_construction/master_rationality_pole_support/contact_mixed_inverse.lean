module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Transport the quotient line to a scheme representing the mixed target, retaining the inverse
morphism whose composite with the equivalence is strictly the identity on the scheme stack. -/
theorem contact_mixed_inverse {M Z : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (q : StackInGroupoids.Hom M Z) (yr : StackInGroupoids.Hom M (schemeStack Y))
    (he : ∀ a, (yr.app a).toFunctor.IsEquivalence)
    (L : StackFiniteLocallyFreeModule Z)
    (hr : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1) :
    ∃ g : StackInGroupoids.Hom (schemeStack Y) M,
      (∀ V (x : (schemeStack Y).toSchPseudofunctor.obj V),
        (yr.app V).toFunctor.obj ((g.app V).toFunctor.obj x) = x) ∧
      let b := g.vcomp q
      let B := stackFiniteLocallyFree_pullback b L
      (∀ (x : (schemeStack Y).toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (B.pullback x).rank t = 1) ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
        (B.pullback ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩).obj ∧
      Nonempty ((stackFiniteLocallyFree_pullback q L).carrier ≅
        (stackFiniteLocallyFree_pullback yr B).carrier) := by
  obtain ⟨g, ⟨e⟩, ⟨e₂⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence yr
  have hrightMap :
      g.vcomp yr = Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor :=
    hom_schemeStack_eq_of_iso e₂
  have hObj : ∀ V (x : (schemeStack Y).toSchPseudofunctor.obj V),
      (yr.app V).toFunctor.obj ((g.app V).toFunctor.obj x) = x := by
    intro V x
    have hV : (g.vcomp yr).app V =
        (Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor).app V :=
      congrArg (fun f : StackInGroupoids.Hom (schemeStack Y) (schemeStack Y) => f.app V)
        hrightMap
    change g.app V ≫ yr.app V = 𝟙 ((schemeStack Y).toSchPseudofunctor.obj V) at hV
    have hx := congrArg
      (fun f : ((schemeStack Y).toSchPseudofunctor.obj V) ⟶
          ((schemeStack Y).toSchPseudofunctor.obj V) => f.toFunctor.obj x) hV
    rw [CategoryTheory.Cat.Hom.comp_obj, CategoryTheory.Cat.Hom.id_obj] at hx
    exact hx
  let b := g.vcomp q
  let f : M.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := q
  let a : M.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := yr
  let σ : @Iso _ Pseudofunctor.StrongTrans.homCategory (yr.vcomp b) q :=
    (α_ a g f).symm ≪≫ Bicategory.whiskerRightIso e f ≪≫ (λ_ f)
  have h := stackFiniteLocallyFree_pullback_rank b L 1 hr
  let B := stackFiniteLocallyFree_pullback b L
  let y : (schemeStack Y).toSchPseudofunctor.CoGrothendieck := ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (B.pullback y).obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one (B.pullback y)).mpr (h y)
  obtain ⟨i⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso yr b q σ L
  exact ⟨g, hObj, h, hInv, ⟨i.symm⟩⟩

end HodgeAtoms
