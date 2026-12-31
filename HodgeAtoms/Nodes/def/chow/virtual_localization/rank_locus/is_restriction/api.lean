module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `StackConormalSurjection.IsRestriction`. -/
theorem StackConormalSurjection.isRestriction_iff {F' F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    {N : StackFiniteLocallyFreeModule F} (j : StackInGroupoids.Hom F' F)
    (q' : StackConormalSurjection f' (stackFiniteLocallyFree_pullback j N))
    (q : StackConormalSurjection f N) :
    q'.IsRestriction j q ↔
      IsAlgebraicStack X ∧ IsClosedImmersion f ∧ IsClosedImmersion f' ∧
      ∃ cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f',
        ∀ (A' : ClosedBaseChangeChart f') (A : ClosedBaseChangeChart f)
          (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
          (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
          (a : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ A.u)
          (b : schemePointObject A'.t ⟶ schemePointObject A.t)
          (hcomm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
            ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app A'.u ≫
              (totalModificationComponent cell A'.u).hom) ≫ A'.arrow ≫ b),
          (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
              @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
                a.base b.base A.closed A'.closed (by
                  have hbase :
                      (show A'.u.base ⟶ A.u.base from a.base) ≫
                          (show A.u.base ⟶ A.T from A.arrow.base) =
                        (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                          (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                            (show A'.T ⟶ A.T from b.base) := by
                    have h :=
                      congrArg
                        (fun φ => (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map φ)
                        hcomm
                    simp only [Functor.map_comp] at h
                    exact h
                  rw [Category.id_comp, Category.id_comp] at hbase
                  exact hbase.symm) =
            (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
              ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
              (stackFiniteLocallyFree_trans N a)).hom ≫ q'.map A' hA' := by
  rfl

end HodgeAtoms.Stack
