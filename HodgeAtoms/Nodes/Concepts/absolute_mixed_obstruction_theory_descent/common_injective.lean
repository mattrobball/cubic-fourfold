module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common_cover
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On the common comparison space, equality of arrows into the cotangent complex
can be checked on the pullback of the first principal cover. -/
theorem goodPairCommonCotangentInjective {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (a c : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (hZ : IsDeligneMumford (a.common c q).X)
    (hA : IsDeligneMumford (a.mixed q).X)
    (hP : IsDeligneMumford (a.principalCover q).X) :
    let Z := a.common c q
    let P := StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)
    let π := StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)
    ∃ h : IsDeligneMumford P.X,
    ∀ {W : StackInGroupoids.{0}} {t : StackInGroupoids.Hom Z.X W}
      (hW : IsAlgebraicStack W) (B : RelativeDmCotangentPresentation t)
      (E : DerivedCategory (DifferentialStackModules Z.X)),
      Function.Injective (fun f : E ⟶ B.cotangentObject hZ hW =>
        (dmStackDerivedPullback π.left hZ h).map f) := by
  intro Z P π
  have h : IsDeligneMumford P.X := dmStackFibreProduct_isDeligneMumford
    (a.commonFst c q).left (a.principalProjection q).left hZ hA hP
  refine ⟨h, ?_⟩
  intro W t hW B E
  obtain ⟨z, e, w, hc⟩ := goodPairCommonPrincipalCoverClassified a c q
  have hK := (isDmSmallQcoh_iff hZ (B.cotangentObject hZ hW)).mpr
    (relativeDmCotangent_cohomology_isQuasicoherent B hZ hW)
  exact (torusTorsorDerivedHomDescent r π h hZ E (B.cotangentObject hZ hW) hK z e w hc).1

end HodgeAtoms.Stack
