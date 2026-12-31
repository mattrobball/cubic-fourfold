module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverRestrict
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- To recognize the normalized pullback map it suffices to test one invertible section pair at each object. -/
theorem chartOver_hom_ext {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let U := ofAlgSpace Z.V
    let hU := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hU
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (ordinary : Sheaf.modulePullback R T η ≅ res), normalChartModulePullbackComparison hX Z ordinary →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R))
      (p : (Sheaf.modulePullback R T η).obj M ⟶ res.obj M),
    (∀ Q : AlgebraicSpaceEtaleObject U.toSchPseudofunctor,
      ∃ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : (sectionPairPresheaf Z.v A hX hU).obj (op Q)),
      let f : ((sliceChartFunctor hX Z).obj Q).left ⟶ A := ⟨s.1, s.2.symm⟩
      IsIso f ∧ ∀ y : M.val.obj (op A),
        p.val.app (op Q) (etaleSectionPullbackPub Z.v hX hU M A Q s y) = M.val.map f.op y) →
    p = ordinary.hom.app M := by
  intro U hU R T η res ordinary ho M p hp
  ext Q x
  cases Q with | op Q =>
  obtain ⟨A, s, hi, hv⟩ := hp Q
  let f : ((sliceChartFunctor hX Z).obj Q).left ⟶ A := ⟨s.1, s.2.symm⟩
  let i := asIso f
  let y := M.val.map i.inv.op ((ordinary.hom.app M).val.app (op Q) x)
  have hd := chartOver_restrict hX Z ordinary ho M A Q s y
  have hx : etaleSectionPullbackPub Z.v hX hU M A Q s y = x := by
    have he : Function.Injective ((ordinary.hom.app M).val.app (op Q)) := by
      refine Function.LeftInverse.injective (g := (ordinary.inv.app M).val.app (op Q)) ?_
      intro z
      have hw := congrArg (fun w => w.val.app (op Q) z) (ordinary.hom_inv_id_app M)
      exact hw
    apply he
    refine hd.trans ?_
    exact ConcreteCategory.congr_hom (M.val.presheaf.mapIso i.op).inv_hom_id
      ((ordinary.hom.app M).val.app (op Q) x)
  rw [← hx]
  exact (hv y).trans hd.symm

end HodgeAtoms.Stack.CotangentLocal
