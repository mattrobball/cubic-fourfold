module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_point_germ
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers

/-!
# Chart data for an induced étale point along a morphism of algebraic spaces

Given a morphism `f : X0' ⟶ X0` of algebraic spaces, a geometric point `x` of the source
stack, an étale atlas chart of the target and one of the source, the pullback chart of the
target atlas along the source chart composed with `f` carries a lift of `x`, compatibly with
lifts of the image point and of `x` itself to the two atlases; the resulting 2-cell and
fibre identification are the data needed to induce a point of the target étale site along `f`.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Chart data for inducing a point along a morphism of algebraic spaces: the pullback of the
target atlas along the source atlas composed with the morphism, with lifts of the geometric
point and of its image, the 2-cell comparing the two routes to the target, and the fibre
identification at the lifted point. -/
theorem exists_chartData_inducedEtalePoint {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0)
    (x : GeometricPoint (ofAlgSpace X0'))
    {AU AV : Scheme.{u}} (aU : yoneda.obj AU ⟶ X0.obj)
    (haU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aU)
    (aV : yoneda.obj AV ⟶ X0'.obj)
    (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV) :
    ∃ (P : Scheme.{u})
      (bP : StackInGroupoids.Hom (schemeStack P) (ofAlgSpace X0'))
      (hbP : IsRepresentableWith (HoldsViaSome @Etale) bP)
      (f' : P ⟶ AU)
      (η : @Iso ((schemeStack P).toSchPseudofunctor ⟶ (ofAlgSpace X0).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack P).toSchPseudofunctor) (G := (ofAlgSpace X0).toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f')) (ofPresheafHom aU))
        (Pseudofunctor.StrongTrans.vcomp bP (SpaceMap f)))
      (tU : Spec (CommRingCat.of x.K) ⟶ AU) (tP : Spec (CommRingCat.of x.K) ⟶ P),
      (tP ≫ f' = tU) ∧
      Nonempty ((bP.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk tP)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) := by
  classical
  let xval : X0'.obj.obj (op (Spec (CommRingCat.of x.K))) :=
    CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of x.K)))
      ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
  let xUval : X0.obj.obj (op (Spec (CommRingCat.of x.K))) :=
    f.hom.app (op (Spec (CommRingCat.of x.K))) xval
  obtain ⟨tV, htV⟩ := algebraicallyClosedEtalePresentationPoint x.K ⟨AV, aV, haV⟩ xval
  obtain ⟨tU, htU⟩ := algebraicallyClosedEtalePresentationPoint x.K ⟨AU, aU, haU⟩ xUval
  let P := haU.relativelyRepresentable.pullback (aV ≫ f.hom)
  let fst' : P ⟶ AU := haU.relativelyRepresentable.fst' (aV ≫ f.hom)
  let snd' := haU.relativelyRepresentable.snd (aV ≫ f.hom)
  have hpb : IsPullback (yoneda.map fst') (yoneda.map snd') aU (aV ≫ f.hom) :=
    haU.relativelyRepresentable.isPullback' _
  have hcomp : yoneda.map tU ≫ aU = yoneda.map tV ≫ (aV ≫ f.hom) := by
    apply yonedaEquiv.injective
    show aU.app (op (Spec (CommRingCat.of x.K))) tU =
      f.hom.app (op (Spec (CommRingCat.of x.K))) (aV.app (op (Spec (CommRingCat.of x.K))) tV)
    rw [htU, htV]
  let tPpres := hpb.lift (yoneda.map tU) (yoneda.map tV) hcomp
  let tP : Spec (CommRingCat.of x.K) ⟶ P := yoneda.preimage tPpres
  have htPmap : yoneda.map tP = tPpres := yoneda.map_preimage tPpres
  have htPf : tP ≫ fst' = tU := by
    apply CategoryTheory.Functor.map_injective yoneda
    rw [Functor.map_comp, htPmap]
    exact hpb.lift_fst _ _ _
  have htPs : tP ≫ snd' = tV := by
    apply CategoryTheory.Functor.map_injective yoneda
    rw [Functor.map_comp, htPmap]
    exact hpb.lift_snd _ _ _
  haveI : Etale snd' := haU.etale_snd _
  haveI : Surjective snd' := haU.surjective_snd _
  have haP : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map snd' ≫ aV) :=
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.yoneda_map_comp haV snd'
  let bP : StackInGroupoids.Hom (schemeStack P) (ofAlgSpace X0') :=
    ofPresheafHom (yoneda.map snd' ≫ aV)
  have hbP : IsRepresentableWith (HoldsViaSome @Etale) bP :=
    (etalePresentation_representable ⟨_, yoneda.map snd' ≫ aV, haP⟩).1
  have hη : @Iso ((schemeStack P).toSchPseudofunctor ⟶ (ofAlgSpace X0).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack P).toSchPseudofunctor) (G := (ofAlgSpace X0).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map fst')) (ofPresheafHom aU))
      (Pseudofunctor.StrongTrans.vcomp bP (SpaceMap f)) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (hpb.w.trans (Category.assoc _ _ _).symm)
  have ebt : (bP.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk tP)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))) :=
    eqToIso (by
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (op (Spec (CommRingCat.of x.K)))).injective
      change aV.app (op (Spec (CommRingCat.of x.K))) (tP ≫ snd') = xval
      rw [htPs]
      exact htV)
  exact ⟨P, bP, hbP, fst', hη, tU, tP, htPf, ⟨ebt⟩⟩

end HodgeAtoms.Stack
