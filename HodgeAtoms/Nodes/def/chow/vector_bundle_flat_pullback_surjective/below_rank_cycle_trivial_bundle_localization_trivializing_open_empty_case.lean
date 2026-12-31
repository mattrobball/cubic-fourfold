module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Empty-atlas case of the trivializing-open step: if an étale surjective
representable atlas `U` of `Y` has empty underlying scheme, then `Y` has no
test schemes with points, so every module sheaf on its big site is zero and
the carrier of `E` is isomorphic to the product of `r` copies of the
structure module. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.trivializing_open.empty_case"]
theorem vectorBundleBelowRankCycleLocalizationTrivializingOpenEmptyCase
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ Y)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (hUe : IsEmpty U.left) :
    Nonempty (E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))) := by
  have hempty : ∀ x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor,
      IsEmpty x.base := by
    intro x
    let t : (schemeStack x.base).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
      Pseudofunctor.yonedaPullbackObj Y.X.toSchPseudofunctor x.base x.fiber
    obtain ⟨R, π, hπ⟩ := hSurj.2.2 x.base t
    let fU : π.U ⟶ U.left := yoneda.preimage (π.a ≫ R.toSource)
    let fT : π.U ⟶ x.base := yoneda.preimage (π.a ≫ R.toBase)
    have hsurj : Surjective fT := hπ
    refine ⟨fun pt => ?_⟩
    obtain ⟨z, _hz⟩ := hsurj.surj pt
    exact hUe.false (fU z)
  have hring : ∀ x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor,
      Subsingleton ((StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor
        Y.X.isGroupoid).obj.obj (Opposite.op x)) := by
    intro x
    have htop : (⊤ : x.base.Opens) = ⊥ := by
      ext t
      exact ⟨fun _ => ((hempty x).false t).elim, fun h => False.elim h⟩
    rw [StackBigFlatSite.structureSheaf_obj_op Y.X.toSchPseudofunctor Y.X.isGroupoid x]
    show Subsingleton Γ(x.base, ⊤)
    rw [htop]
    exact inferInstanceAs (Subsingleton Γ(x.base, ⊥))
  have hzero : ∀ M : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid)),
      CategoryTheory.Limits.IsZero M := by
    intro M
    have key : ∀ {N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))}
        (y : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor)
        (s : N.val.obj (Opposite.op y)), s = 0 := by
      intro N y s
      have : Subsingleton ((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor
            Y.X.isGroupoid)).obj.obj (Opposite.op y)) := hring y
      calc s = (1 : (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor
              Y.X.isGroupoid)).obj.obj (Opposite.op y)) • s := (one_smul _ s).symm
        _ = 0 := by
          rw [show (1 : (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor
                Y.X.isGroupoid)).obj.obj (Opposite.op y)) = 0 from Subsingleton.elim _ _]
          exact zero_smul _ s
    refine ⟨fun Y => ⟨{ default := 0, uniq := fun φ => ?_ }⟩,
      fun Y => ⟨{ default := 0, uniq := fun φ => ?_ }⟩⟩
    · ext x m
      show φ.val.app x m = 0
      exact key x.unop _
    · ext x m
      show φ.val.app x m = 0
      exact key x.unop _
  exact ⟨CategoryTheory.Limits.IsZero.iso (hzero _) (hzero _)⟩

end HodgeAtoms.Stack
