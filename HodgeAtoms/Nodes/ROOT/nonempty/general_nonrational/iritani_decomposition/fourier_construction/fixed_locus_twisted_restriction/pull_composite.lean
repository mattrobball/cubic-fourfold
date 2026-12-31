module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_one
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf MonoidalCategory Functor.Monoidal
open scoped Pseudofunctor.StrongTrans

/-- The normalized frame transported through a second pullback
evaluates to the section on the composite pair. -/
theorem bigJFixed_pull_composite {X Y Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W))
    (x : ↥(M.val.obj (op V))) :
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let T := structureSheafCommRing Z.toSchPseudofunctor
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let P := modulePullback S T G
    letI := modulePullbackMonoidal S T G
    let c := (etaleModuleCompIso f g hX hY hZ).app M
    ∀ b : SheafOfModules.unit (ringCatSheaf S) ≅
        (modulePullback _ _ (inducedEtaleRingedToposMorphism f hX hY)).obj M,
      b.hom.val.app (op U) (1 : S.obj.obj (op U)) = etaleSectionPullback f hX hY M V U s x →
      (εIso P ≪≫ P.mapIso b ≪≫ c.symm).hom.val.app (op W) (1 : T.obj.obj (op W)) =
        etaleSectionPullback (g.vcomp f) hX hZ M V W
          (etaleCompositeSectionPair f g hX hY hZ V U W s t) x := by
  intro S T G P c b hb
  let := modulePullbackMonoidal S T G
  let z := etaleSectionPullback (g.vcomp f) hX hZ M V W
    (etaleCompositeSectionPair f g hX hY hZ V U W s t) x
  have hc : c.hom.val.app (op W) z =
      etaleSectionPullback g hY hZ
        ((modulePullback _ _ (inducedEtaleRingedToposMorphism f hX hY)).obj M) U W t
        (etaleSectionPullback f hX hY M V U s x) := by
    unfold c
    rw [Iso.app_hom, etaleModuleCompIso_hom_app]
    exact etaleSectionPullback_comp f g hX hY hZ M V U W s t x
  change c.inv.val.app (op W) ((P.map b.hom).val.app (op W)
    ((εIso P).hom.val.app (op W) (1 : T.obj.obj (op W)))) = z
  have he := etaleSectionPullback_naturality g hY hZ b.hom U W t (1 : S.obj.obj (op U))
  rw [hb, ← hc, ← bigJFixed_pull_one hY hZ g U W t] at he
  refine (congrArg (c.inv.val.app (op W)) he.symm).trans ?_
  exact DFunLike.congr_fun (congrArg (fun k => SheafOfModules.Hom.val k |>.app (op W) |>.hom)
    c.hom_inv_id) z
end HodgeAtoms.Stack
