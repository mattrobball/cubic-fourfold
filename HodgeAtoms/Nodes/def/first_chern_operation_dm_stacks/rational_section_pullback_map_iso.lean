module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pullback of rational sections commutes with transport along an isomorphism of sheaves
of modules, up to the induced isomorphism of pullback targets. -/
@[blueprint "rational_section_pullback_map_iso"]
theorem rationalSectionPullback_rationalSectionMapIso
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (ψ : F ≅ G)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (t : rationalSection Y F) :
    ∃ ι : rationalSectionPullbackTarget φ hX hY F ≅
        rationalSectionPullbackTarget φ hX hY G,
    rationalSectionPullback φ hX hY G fPts hfPts hfPtsEq hPullDense
        (rationalSectionMapIso ψ t) =
      rationalSectionMapIso ι
        (rationalSectionPullback φ hX hY F fPts hfPts hfPtsEq hPullDense t) := by
  set ι : rationalSectionPullbackTarget φ hX hY F ≅
      rationalSectionPullbackTarget φ hX hY G :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).mapIso
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hY hX)).mapIso
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).mapIso ψ)) with hιdef
  refine ⟨ι, ?_⟩
  refine rationalSection.inductionOn t (fun r => ?_)
  have hPullMk : ∀ {L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
      (s : rationalSectionRepresentative Y L),
      rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense
          (rationalSection.mk s) =
        rationalSection.mk
          (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq
            hPullDense s) := by
    intro L s
    simp only [rationalSectionPullback, rationalSection.lift_mk]
  set rp : rationalSectionRepresentative X (rationalSectionPullbackTarget φ hX hY F) :=
    rationalSectionRepresentative.pullback φ hX hY F fPts hfPts hfPtsEq hPullDense r with hrpdef
  let rψ : rationalSectionRepresentative Y G :=
    ⟨r.1,
      ⟨fun W => (ψ.hom.val.app (op W.unop.1)).hom (r.2.1 (op W.unop)), by
        intro W W' g
        exact ((ConcreteCategory.congr_hom
          (ψ.hom.val.naturality ((ObjectProperty.ι _).op.map g))
          (r.2.1 (op W.unop))).symm.trans
          (congrArg ((ψ.hom.val.app (op W'.unop.1)).hom) (r.2.2 g)))⟩⟩
  have hLHS : rationalSectionPullback φ hX hY G fPts hfPts hfPtsEq hPullDense
        (rationalSectionMapIso ψ (rationalSection.mk r)) =
      rationalSection.mk
        (rationalSectionRepresentative.pullback φ hX hY G fPts hfPts hfPtsEq
          hPullDense rψ) := by
    have h1 : rationalSectionMapIso ψ (rationalSection.mk r) =
        rationalSection.mk rψ := rationalSectionMapIso_mk ψ r
    rw [h1]
    exact hPullMk rψ
  have hRHS : rationalSectionMapIso ι
        (rationalSectionPullback φ hX hY F fPts hfPts hfPtsEq hPullDense
          (rationalSection.mk r)) =
      rationalSection.mk
        (⟨rp.1,
          ⟨fun W => (ι.hom.val.app (op W.unop.1)).hom (rp.2.1 (op W.unop)), by
            intro W W' g
            exact ((ConcreteCategory.congr_hom
              (ι.hom.val.naturality ((ObjectProperty.ι _).op.map g))
              (rp.2.1 (op W.unop))).symm.trans
              (congrArg ((ι.hom.val.app (op W'.unop.1)).hom) (rp.2.2 g)))⟩⟩ :
          rationalSectionRepresentative X (rationalSectionPullbackTarget φ hX hY G)) := by
    rw [hPullMk r]
    exact rationalSectionMapIso_mk ι rp
  refine hLHS.trans ((rationalSection.sound ?_).trans hRHS.symm)
  refine ⟨(rationalSectionRepresentative.pullback φ hX hY G fPts hfPts hfPtsEq
    hPullDense rψ).1, fun x hx => ⟨hx, hx⟩, ?_⟩
  intro W
  set geom := (inducedEtaleRingedToposMorphism φ hY hX).geometric with hgeomdef
  set uψ := (sheafCompose (etaleTopology Y.toSchPseudofunctor)
      (CategoryTheory.forget AddCommGrpCat.{u + 1})).map
    ((SheafOfModules.toSheaf _).map
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).map ψ.hom)) with huψdef
  set w := op W.unop.1 with hwdef
  let HG := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r.1.1 r.1.2.1 W.unop.1 W.unop.2)
  let HF := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r.1.1 r.1.2.1 W.unop.1 W.unop.2)
  have keySub : rationalSectionRepresentative.toSubterminalHom hY G rψ =
      rationalSectionRepresentative.toSubterminalHom hY F r ≫ uψ.hom := by
    ext V z
    rfl
  have key1 : rationalSectionRepresentative.toSheafHom hY G rψ =
      rationalSectionRepresentative.toSheafHom hY F r ≫ uψ := by
    unfold rationalSectionRepresentative.toSheafHom
    rw [keySub]
    exact (sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor)
      (Type (u + 1))).homEquiv_naturality_right_symm
      (rationalSectionRepresentative.toSubterminalHom hY F r) uψ
  have hunit := rationalSectionPullbackUnit_natural φ hX hY ψ.hom
  have hk := congrArg (fun m => (rationalSectionPullbackUnit φ hX hY G).app w
    ((geom.L.map m).hom.app w HG.default)) key1
  simp only [Functor.map_comp] at hk
  have hunitApp : (rationalSectionPullbackUnit φ hX hY G).app w
        (((geom.L.map uψ).hom.app w)
          (((geom.L.map (rationalSectionRepresentative.toSheafHom hY F r)).hom.app w)
            HG.default)) =
      (ι.hom.val.app w).hom ((rationalSectionPullbackUnit φ hX hY F).app w
        (((geom.L.map (rationalSectionRepresentative.toSheafHom hY F r)).hom.app w)
          HG.default)) := by
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.app w) hunit)
      (((geom.L.map (rationalSectionRepresentative.toSheafHom hY F r)).hom.app w)
        HG.default)
  have hFinish := congrArg (fun z => (ι.hom.val.app w).hom
      ((rationalSectionPullbackUnit φ hX hY F).app w
        (((geom.L.map (rationalSectionRepresentative.toSheafHom hY F r)).hom.app w) z)))
    (@Subsingleton.elim _ (@Unique.instSubsingleton _ HF) HG.default HF.default)
  refine Eq.trans ?_ (hk.trans (hunitApp.trans hFinish))
  exact congrArg (fun z => (rationalSectionPullbackUnit φ hX hY G).app w
    (((geom.L.map (rationalSectionRepresentative.toSheafHom hY G rψ)).hom.app w) z))
    (@Subsingleton.elim _ (@Unique.instSubsingleton _ HG) _ _)

end HodgeAtoms.Stack
