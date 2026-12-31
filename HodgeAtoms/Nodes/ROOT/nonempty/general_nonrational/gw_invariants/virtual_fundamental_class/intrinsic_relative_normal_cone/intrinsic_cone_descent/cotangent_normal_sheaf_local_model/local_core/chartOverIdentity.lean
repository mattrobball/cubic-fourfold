module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverRestrict
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- On the identity pair the normalized pullback keeps the original section. -/
theorem chartOver_identity {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let U := ofAlgSpace Z.V
    let hU := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hU
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (ordinary : Sheaf.modulePullback R T η ≅ res), normalChartModulePullbackComparison hX Z ordinary →
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R))
        (Q : AlgebraicSpaceEtaleObject U.toSchPseudofunctor),
      let A := ((sliceChartFunctor hX Z).obj Q).left
      let s : (sectionPairPresheaf Z.v A hX hU).obj (op Q) :=
        ⟨𝟙 Q.V, (EtaleSiteHom.iso (𝟙 A)).symm⟩
      ∀ x : M.val.obj (op A),
      (ordinary.hom.app M).val.app (op Q) (etaleSectionPullbackPub Z.v hX hU M A Q s x) = x := by
  intro U hU R T η res ordinary ho M Q A s x
  refine (chartOver_restrict hX Z ordinary ho M A Q s x).trans ?_
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op A)) x

end HodgeAtoms.Stack.CotangentLocal
