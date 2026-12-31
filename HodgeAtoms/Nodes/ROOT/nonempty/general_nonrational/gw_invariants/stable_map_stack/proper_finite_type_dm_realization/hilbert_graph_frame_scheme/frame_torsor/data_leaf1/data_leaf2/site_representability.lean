module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_base_change
public import StacksFrontier.AlgebraicGeometry.Quot.DerivedPullbackPseudofunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FinitePresentationModuleAffineSystem
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_geometry
import StacksFrontier.AlgebraicGeometry.Quot.RelativeHomSpaceAffine
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.SpacePointsOverBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.RelHomFunctorConeComparison
import StacksFrontier.AlgebraicGeometry.Quot.RelativeHomPullbackDataBridge
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

noncomputable section

/-- Over the big fppf site of `S`, the relative Hom functor of two invertible sheaves on a
proper flat locally finitely presented curve family, read along the projections
`t ×_S C ⟶ C`, is represented by an object of the site which is affine and locally of finite
presentation over `S` (Stacks 08K6). -/
theorem exists_relHom_representing_of_site (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    ∃ W : Stacks.AlgebraicGeometry.BigFppfOver B S hS,
      AlgebraicGeometry.IsAffineHom
        ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj W).hom ∧
      AlgebraicGeometry.LocallyOfFinitePresentation
        ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj W).hom ∧
      Nonempty (yoneda.obj W ⋙ uliftFunctor.{u + 1, u} ≅
        (Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS).relHomFunctor
          (Stacks.AlgebraicGeometry.Space.modulePullbackData_isCoherent B S hS)
          (siteFiberCone B S C hS hC π)
          ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
            (siteC B S C hS hC π)).obj L.obj)
          ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
            (siteC B S C hS hC π)).obj M.obj)) := by
  have hLqc : L.obj.IsQuasicoherent := inferInstance
  have hMqc : M.obj.IsQuasicoherent := inferInstance
  have hLff := invertibleSheaf_isFiniteLocallyFree L
  have hMff := invertibleSheaf_isFiniteLocallyFree M
  let s : Stacks.AlgebraicGeometry.Space.HomSituation B S hS :=
    { X := Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)
      base := (Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).obj (siteS B S hS)
      f := Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)
      F := (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj L.obj
      G := (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj M.obj
      quasicoherent_F :=
        Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedZariskiToEtale B S hS _
          hLqc
      quasicoherent_G :=
        Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedZariskiToEtale B S hS _
          hMqc }
  have h := Stacks.AlgebraicGeometry.Space.HomSituation.isAffineFinitePresentationAlgebraicSpaceOverBase_of_isFinitePresentation
    s (spaceIsFinitePresentation_siteπ B S C hS hC π)
    (Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_representedZariskiToEtale B S hS _
      (Stacks.Chow.isFinitePresentation_of_isFiniteLocallyFree L.obj hLff))
    (Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_representedZariskiToEtale B S hS _
      (Stacks.Chow.isFinitePresentation_of_isFiniteLocallyFree M.obj hMff))
    (spaceIsFlatOver_siteπ B S C hS hC π M)
    (spaceHasProperSupportOver_siteπ B S C hS hC π M)
  obtain ⟨W, w, haff, hlfp, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.Space.IsAffineFinitePresentationAlgebraicSpaceOver.exists_scheme
      (T := siteS B S hS) h
  have hw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map w =
      ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj W).hom := by
    rw [siteToS_unique B S hS W w (siteToS B S hS W)]
    rfl
  refine ⟨W, hw ▸ haff, hw ▸ hlfp, ⟨?_⟩⟩
  -- The test schemes of the site as test schemes over the base of the situation.
  let Θ : Stacks.AlgebraicGeometry.BigFppfOver B S hS ⥤ s.SchemesOver :=
    { obj := fun t => CostructuredArrow.mk
        ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map (siteToS B S hS t))
      map := fun {t t'} g => CostructuredArrow.homMk g (by
        refine ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map_comp _ _).symm.trans ?_
        exact congrArg (Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map
          (siteToS_unique B S hS _ _ _))
      map_id := fun t => CostructuredArrow.hom_ext _ _ rfl
      map_comp := fun f g => CostructuredArrow.hom_ext _ _ rfl }
  -- Points of `W` over the base are all morphisms into `W`.
  let e₀ : yoneda.obj W ⋙ uliftFunctor.{u + 1, u} ≅
      Θ.op ⋙ (Stacks.AlgebraicGeometry.Space.spacePointsOver
        ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map w) ⋙ uliftFunctor.{u + 1, u}) :=
    NatIso.ofComponents (fun t => Equiv.toIso
      { toFun := fun x => ULift.up ⟨x.down, siteToS_unique B S hS t.unop (x.down ≫ w) _⟩
        invFun := fun x => ULift.up x.down.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (fun _ => rfl)
  -- The fibre product in the site is the base change of the algebraic spaces.
  have hsq : ∀ t : Stacks.AlgebraicGeometry.BigFppfOver B S hS, IsPullback
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteFiberSnd B S C hS hC π t))
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteFiberFst B S C hS hC π t))
      s.f (Θ.obj t).hom := fun t =>
    Stacks.AlgebraicGeometry.isPullback_schemeSpaceMap (isPullback_siteFiber B S C hS hC π t)
  have hbc : ∀ T : s.SchemesOver, IsPullback
      (Stacks.AlgebraicGeometry.Space.baseChangeProjection s.f T)
      (Stacks.AlgebraicGeometry.Space.baseChangeInclusion s.f T) s.f T.hom := fun T =>
    Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS s.f T.hom
  let σ : siteFiberFunctor B S C hS hC π ⋙ Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS ≅
      Θ ⋙ Stacks.AlgebraicGeometry.Space.homTestBaseChanges s.f :=
    NatIso.ofComponents (fun t => (hsq t).isoIsPullback _ _ (hbc (Θ.obj t))) (by
      intro t t' g
      refine Stacks.AlgebraicGeometry.Space.baseChange_hom_ext s.f ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((hsq t').isoIsPullback_hom_fst _ _ (hbc (Θ.obj t')))).trans ?_
        refine ((siteFiberCone B S C hS hC π).w g).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).trans ?_)
        refine (congrArg (_ ≫ ·)
          (Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_projection s.f (Θ.map g))).trans ?_
        exact (hsq t).isoIsPullback_hom_fst _ _ (hbc (Θ.obj t))
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((hsq t').isoIsPullback_hom_snd _ _ (hbc (Θ.obj t')))).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).trans ?_)
        refine (congrArg (_ ≫ ·)
          (Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_inclusion s.f (Θ.map g))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _) ((hsq t).isoIsPullback_hom_snd _ _ (hbc (Θ.obj t)))).trans ?_
        refine ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map_comp _ _).symm.trans ?_
        refine Eq.trans ?_ ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map_comp _ _)
        exact congrArg (Stacks.AlgebraicGeometry.schemeSpaceFunctor B S hS).map
          (siteFiberFunctor_map_fst B S C hS hC π g).symm)
  exact e₀ ≪≫ Functor.isoWhiskerLeft Θ.op
      (e ≪≫ s.homFunctorIsoRelHom (Stacks.AlgebraicGeometry.Space.modulePushforwardCoherence B S hS)) ≪≫
    Stacks.CategoryTheory.PullbackData.relHomFunctorConeIso
      (Stacks.AlgebraicGeometry.Space.modulePullbackData B S hS)
      (Stacks.AlgebraicGeometry.Space.modulePullbackData_isCoherent B S hS)
      (siteFiberCone B S C hS hC π)
      (Stacks.AlgebraicGeometry.Space.homTestBaseChangeCone s.f) Θ σ
      (fun t => (hsq t).isoIsPullback_hom_fst _ _ (hbc (Θ.obj t))) s.F s.G

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
