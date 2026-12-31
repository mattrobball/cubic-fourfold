module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frameRestrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.frameDEq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.chartComparisonLine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.omegaBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.conormalBaseChangeEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.detDiffBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.frameDBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.affineDetBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

set_option quotPrecheck false
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

private theorem nodalDualizingLine_chartComparison_norm {S S' C C' : Scheme.{u}}
    {f : C ⟶ S} [PrestableFamily f] {f' : C' ⟶ S'} [PrestableFamily f']
    {g : S' ⟶ S} {g' : C' ⟶ C} (sq : IsPullback g' f' f g)
    (A : LCICurveChart f) (A' : LCICurveChart f')
    (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P) (hd : A.d = A'.d)
    (he : IsPullback k A'.e A.e g') (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l)
    (lam : (pullback g').obj DualizingLine[f] ≅ DualizingLine[f'])
    (hlam : lam = ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose ‹PrestableFamily f› sq)) :
    IsNormalizedLCIBaseChange g k l hd
      (schemeNodalDualizingLine_chartComparison ‹PrestableFamily f› ‹PrestableFamily f'›
        lam A A' k he.w) := by
  rw [hlam]
  exact (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose_spec.2.1
    ‹PrestableFamily f› sq A A' k l hd ⟨he, hl, hi⟩

private theorem lci_det_from_norm {S S' C C' : Scheme.{u}}
    {f : C ⟶ S} {f' : C' ⟶ S'} (g : S' ⟶ S) (gC : C' ⟶ C)
    (A : LCICurveChart f) (A' : LCICurveChart f')
    (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P) (hd : A.d = A'.d)
    (sqP : IsPullback l A'.p A.p g) (sqi : IsPullback k A'.i A.i l)
    (eAmb : (pullback l).obj (schemeDifferentialPair A.p).1 ≅ (schemeDifferentialPair A'.p).1)
    (heAmb_pull :
      ∀ (O : A.P.Opens) (O' : A'.P.Opens) (hOO' : O' ≤ l ⁻¹ᵁ O) (s : Γ(A.P, O)),
        (ConcreteCategory.hom (Scheme.Modules.Hom.app eAmb.hom O'))
          (l.pullbackSectionsLE (schemeDifferentialPair A.p).1 O O' hOO'
            ((schemeDifferentialPair A.p).2.d s)) =
        (schemeDifferentialPair A'.p).2.d (l.appLE O O' hOO' s))
    (θ : (pullback k).obj
        (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank) ≅
      localDeterminantLine A'.p A'.i A'.d A'.smooth A'.positive A'.regular A'.conormalRank)
    (hnorm : IsNormalizedLCIBaseChange g k l hd θ) :
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion A'.i := A'.regular.1
    let Ω {X Y : Scheme.{u}} (q : X ⟶ Y) : X.Modules :=
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat q.base).homEquiv
            Y.sheaf X.sheaf).symm ⟨q.c⟩).hom)
    ∀ (N : (pullback k).obj A.i.conormal.obj ≅ A'.i.conormal.obj)
      (_ : IsConormalBaseChange sqi.w N)
      (ν : (pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj) ≅
        (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj A'.i.conormal.obj)
      (_ : ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app A.i.conormal.obj ≫
        (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).map N.hom ≫
        eqToHom (congrArg (fun m => (SheafOfModules.exteriorPower A'.W.sheaf (m - 1)).obj A'.i.conormal.obj) hd)),
    ∃ detD : (pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((pullback A.i).obj (Ω A.p))) ≅
        (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj ((pullback A'.i).obj (Ω A'.p)),
      (detD.hom =
        (Scheme.Modules.pullbackExteriorPowerComparison k A.d).app ((pullback A.i).obj (Ω A.p)) ≫
          (SheafOfModules.exteriorPower A'.W.sheaf A.d).map
            ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app (Ω A.p) ≫
              (pullback A'.i).map eAmb.hom) ≫
          eqToHom (congrArg (fun m => (SheafOfModules.exteriorPower A'.W.sheaf m).obj ((pullback A'.i).obj (Ω A'.p))) hd)) ∧
      (letI : Closed (show A.W.Modules from (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj) :=
          MonoidalClosed.closed _;
        (pullback k).map (eqToHom (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular A.conormalRank).symm) ≫
          θ.hom ≫ eqToHom (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular A'.conormalRank) =
        Functor.OplaxMonoidal.δ (pullback k)
            ((SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((pullback A.i).obj (Ω A.p)))
            ((ihom ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj)).obj (𝟙_ A.W.Modules)) ≫
          (detD.hom ⊗ₘ
            (((pullback k).ihomComparison ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj)).app
                (𝟙_ A.W.Modules) ≫
              (ihom ((pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj))).map
                (Scheme.Modules.pullbackObjUnitIso k).hom ≫
              ((MonoidalClosed.internalHom.mapIso ν.symm.op).app (𝟙_ A'.W.Modules)).hom))) := by
  intro Ω N hN ν hν
  let _ : IsClosedImmersion A.i := A.regular.1
  let _ : IsClosedImmersion A'.i := A'.regular.1
  obtain ⟨e₀, e₁, hn, hq, hdet, htests⟩ :=
    (isNormalizedLCIBaseChange_iff g k l hd θ).mp hnorm
  obtain ⟨he₀, he₁⟩ :=
    (lci_affine_tests_iff (gC := gC) A A' k l hd sqP sqi
      eAmb heAmb_pull e₀ e₁).mp htests
  have he₁N : e₁ = N := Iso.ext (he₁.trans (isConormalBaseChange_eq_lci sqi hN).symm)
  let detD : (pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((pullback A.i).obj (Ω A.p))) ≅
      (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj ((pullback A'.i).obj (Ω A'.p)) :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison k A.d).app ((pullback A.i).obj (Ω A.p)))
      inferInstance ≪≫ (SheafOfModules.exteriorPower A'.W.sheaf A.d).mapIso e₀ ≪≫
      eqToIso (congrArg (fun m => (SheafOfModules.exteriorPower A'.W.sheaf m).obj ((pullback A'.i).obj (Ω A'.p))) hd)
  let detE₁ : (pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj) ≅
      (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj A'.i.conormal.obj :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app A.i.conormal.obj) hn ≪≫
      (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).mapIso e₁ ≪≫
      eqToIso (congrArg (fun m => (SheafOfModules.exteriorPower A'.W.sheaf (m - 1)).obj A'.i.conormal.obj) hd)
  have hdetC_eq : detE₁ = ν := by
    apply Iso.ext
    change (Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app A.i.conormal.obj ≫
        (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).map e₁.hom ≫
        eqToHom (congrArg (fun m => (SheafOfModules.exteriorPower A'.W.sheaf (m - 1)).obj A'.i.conormal.obj) hd) = ν.hom
    rw [he₁N, hν]
  refine ⟨detD, ?_, ?_⟩
  · change (Scheme.Modules.pullbackExteriorPowerComparison k A.d).app ((pullback A.i).obj (Ω A.p)) ≫
        (SheafOfModules.exteriorPower A'.W.sheaf A.d).map e₀.hom ≫ _ = _
    rw [he₀]
    rfl
  · let _ : Closed (show A.W.Modules from (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj) :=
      MonoidalClosed.closed _
    exact hdet.trans (congrArg (Functor.OplaxMonoidal.δ (pullback k) _ _ ≫ ·)
      (congrArg (detD.hom ⊗ₘ ·)
        (congrArg ((((pullback k).ihomComparison _).app (𝟙_ A.W.Modules) ≫
            (ihom ((pullback k).obj _)).map (Scheme.Modules.pullbackObjUnitIso k).hom) ≫ ·)
          (congrArg (fun x : (pullback k).obj ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj) ≅
              (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj A'.i.conormal.obj =>
            ((MonoidalClosed.internalHom.mapIso x.symm.op).app (𝟙_ A'.W.Modules)).hom) hdetC_eq))))

private theorem nodalKoszulFrame_chase_abstract {C C' : Scheme.{u}} {B B' : Type u}
    [CommRing B] [CommRing B']
    (g' : C' ⟶ C) (k : Spec (CommRingCat.of B) ⟶ C) (k' : Spec (CommRingCat.of B') ⟶ C')
    (qhat : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (ek : k' ≫ g' = qhat ≫ k)
    {L K : C.Modules} {L' K' : C'.Modules}
    (α : L ≅ K) (α' : L' ≅ K') (lam : (pullback g').obj L ≅ L') (θ : (pullback g').obj K ≅ K')
    (hchart : (pullback g').mapIso α ≪≫ θ = lam ≪≫ α')
    (aff : (pullback k).obj K ≅
      𝟙_ (Spec (CommRingCat.of B)).Modules ⊗
        ((ihom (𝟙_ (Spec (CommRingCat.of B)).Modules)).obj (𝟙_ (Spec (CommRingCat.of B)).Modules)))
    (aff' : (pullback k').obj K' ≅
      𝟙_ (Spec (CommRingCat.of B')).Modules ⊗
        ((ihom (𝟙_ (Spec (CommRingCat.of B')).Modules)).obj (𝟙_ (Spec (CommRingCat.of B')).Modules)))
    (h2 : ((Scheme.Modules.pullbackComp qhat k).app K ≪≫
        (pullbackSquareTransport ek θ).symm) ≪≫ aff' =
      (pullback qhat).mapIso aff ≪≫ pullbackTargetComparison qhat)
    (frame : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B)))
    (frame' : (pullback k').obj L' ≅ tilde (ModuleCat.of B' (ULift.{u} B')))
    (hL : frame' =
      (pullback k').mapIso α' ≪≫ aff' ≪≫
        MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
        MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of B')).mapIso
          (ULift.moduleEquiv.toModuleIso :
            ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm)
    (hR : frame =
      (pullback k).mapIso α ≪≫ aff ≪≫
        MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
        MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ULift.moduleEquiv.toModuleIso :
            ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm) :
    frame' = pullbackSquareTransport ek lam ≪≫ lineFrameRestrict qhat k frame := by
  have h1 : (pullback k').mapIso α' =
      ((Scheme.Modules.pullbackComp qhat k).app L ≪≫
          (pullbackSquareTransport ek lam).symm).symm ≪≫
        (pullback qhat).mapIso ((pullback k).mapIso α) ≪≫
        ((Scheme.Modules.pullbackComp qhat k).app K ≪≫
          (pullbackSquareTransport ek θ).symm) :=
    pullbackSquareTransport_naturality ek α α' lam θ hchart
  have hline : lineFrameRestrict qhat k frame =
      (((Scheme.Modules.pullbackComp qhat k).app L).symm ≪≫
          (pullback qhat).mapIso (frame ≪≫ (unitIsoTildeULift B).symm) ≪≫
          Scheme.Modules.pullbackObjUnitIso qhat) ≪≫
        unitIsoTildeULift B' := by
    rw [lineFrameRestrict_eq_frame, pullbackFrameRestrict_eq]
  have hcL_symm :
      ((Scheme.Modules.pullbackComp qhat k).app L ≪≫
          (pullbackSquareTransport ek lam).symm).symm =
        pullbackSquareTransport ek lam ≪≫
          ((Scheme.Modules.pullbackComp qhat k).app L).symm := by
    simp only [Iso.trans_symm, Iso.symm_symm_eq]
  have hchase := frameLine_restrict_chase (pullback qhat)
    ((pullback k).mapIso α) aff _ _ _ _ _ (unitIsoTildeULift_eq B)
    ((Scheme.Modules.pullbackComp qhat k).app L ≪≫ (pullbackSquareTransport ek lam).symm)
    ((Scheme.Modules.pullbackComp qhat k).app K ≪≫ (pullbackSquareTransport ek θ).symm)
    ((pullback k').mapIso α') aff' _ _ _ _ _ (unitIsoTildeULift_eq B')
    (pullbackTargetComparison qhat) (Scheme.Modules.pullbackObjUnitIso qhat)
    h1 h2 (pullbackTargetComparison_tail qhat)
  have hchase' := hchase.trans
    ((congrArg (fun c => (c ≪≫
        (pullback qhat).mapIso
          (((pullback k).mapIso α ≪≫ aff ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ _) ≪≫
            (unitIsoTildeULift B).symm) ≪≫
        Scheme.Modules.pullbackObjUnitIso qhat) ≪≫ unitIsoTildeULift B') hcL_symm).trans
      ((congrArg (fun x => ((pullbackSquareTransport ek lam ≪≫
          ((Scheme.Modules.pullbackComp qhat k).app L).symm) ≪≫
          (pullback qhat).mapIso (x ≪≫ (unitIsoTildeULift B).symm) ≪≫
          Scheme.Modules.pullbackObjUnitIso qhat) ≪≫ unitIsoTildeULift B') hR.symm).trans
        ((Iso.trans_assoc (pullbackSquareTransport ek lam ≪≫
            ((Scheme.Modules.pullbackComp qhat k).app L).symm) _ _).trans
          ((Iso.trans_assoc (pullbackSquareTransport ek lam)
              ((Scheme.Modules.pullbackComp qhat k).app L).symm _).trans
            (congrArg (pullbackSquareTransport ek lam ≪≫ ·)
              ((Iso.trans_assoc ((Scheme.Modules.pullbackComp qhat k).app L).symm _ _).symm.trans
                hline.symm))))))
  exact hL.trans hchase'

private theorem nodalKoszulFrame_baseChange_core
    {S S' P P' C C' A_sc A'_sc : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (g : S' ⟶ S) (p : P ⟶ S) (p' : P' ⟶ S') (h : P' ⟶ P) (sqP : IsPullback h p' p g)
    (f : C ⟶ S) [PrestableFamily f] (i : C ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = f)
    (f' : C' ⟶ S') [PrestableFamily f'] (i' : C' ⟶ P') [IsClosedImmersion i'] (hi' : i' ≫ p' = f')
    (g' : C' ⟶ C) (sq : IsPullback g' f' f g) (sqi : IsPullback g' i' i h)
    (c : ℕ) (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) p)
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hr' : IsRegularClosedImmersion i') (hs' : SmoothOfRelativeDimension (c + 1) p')
    (rank' : ∀ x : C', ∃ U : C'.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C'.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i'.conormal.obj.over U))
    (eAmb : (pullback h).obj (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair p').1)
    (heAmb_pull :
      ∀ (O : P.Opens) (O' : P'.Opens) (hOO' : O' ≤ h ⁻¹ᵁ O) (s : Γ(P, O)),
        (ConcreteCategory.hom (Scheme.Modules.Hom.app eAmb.hom O'))
          (h.pullbackSectionsLE (schemeDifferentialPair p).1 O O' hOO'
            ((schemeDifferentialPair p).2.d s)) =
        (schemeDifferentialPair p').2.d (h.appLE O O' hOO' s))
    (a : A_sc ⟶ P) (a' : A'_sc ⟶ P') (χSpec : A'_sc ⟶ A_sc) (sqa : a' ≫ h = χSpec ≫ a)
    (k : Spec (CommRingCat.of B) ⟶ C) [Flat k] (q : Spec (CommRingCat.of B) ⟶ A_sc)
    (sqk : k ≫ i = q ≫ a)
    (k' : Spec (CommRingCat.of B') ⟶ C') [Flat k'] (q' : Spec (CommRingCat.of B') ⟶ A'_sc)
    (sq' : k' ≫ i' = q' ≫ a')
    (qhat : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (ek : k' ≫ g' = qhat ≫ k) (hqa : qhat ≫ q = q' ≫ χSpec)
    (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj) (hN : IsConormalBaseChange sqi.w N)
    (ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
      (SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj)
    (hν : ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj ≫
      (SheafOfModules.exteriorPower C'.sheaf c).map N.hom)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (lam : (pullback g').obj DualizingLine[f] ≅ DualizingLine[f'])
    (hlam : lam = ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose ‹PrestableFamily f› sq))
    {T : P.Modules} {T' : P'.Modules} (θT : (pullback h).obj T ≅ T')
    (eΩ : (SheafOfModules.exteriorPower P.sheaf (c + 1)).obj (schemeDifferentialPair p).1 ≅ T)
    (eΩ' : (SheafOfModules.exteriorPower P'.sheaf (c + 1)).obj (schemeDifferentialPair p').1 ≅ T')
    (hc0_eΩ :
      let c0 := (@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i (c + 1)).app
          (schemeDifferentialPair p).1) inferInstance).symm ≪≫ (pullback i).mapIso eΩ
      let c0' := (@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i' (c + 1)).app
          (schemeDifferentialPair p').1) inferInstance).symm ≪≫ (pullback i').mapIso eΩ'
      ((Scheme.Modules.pullbackExteriorPowerComparison g' (c + 1)).app
            ((pullback i).obj (schemeDifferentialPair p).1) ≫
          (SheafOfModules.exteriorPower C'.sheaf (c + 1)).map
            ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app
                (schemeDifferentialPair p).1 ≫
              (pullback i').map eAmb.hom)) ≫ c0'.hom =
        (pullback g').map c0.hom ≫
          (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app T ≫
          (pullback i').map θT.hom)
    (tU : (pullback a).obj T ≅ 𝟙_ A_sc.Modules)
    (tU' : (pullback a').obj T' ≅ 𝟙_ A'_sc.Modules)
    (htU' : tU' = pullbackSquareTransport sqa θT ≪≫ pullbackFrameRestrict χSpec a tU)
    [((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
          S.sheaf P.sheaf).symm ⟨p.c⟩).hom)) : P.Modules))).IsQuasicoherent]
    [((SheafOfModules.exteriorPower C'.sheaf (c + 1)).obj ((pullback i').obj (((PresheafOfModules.sheafification (𝟙 P'.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p'.base).homEquiv
          S'.sheaf P'.sheaf).symm ⟨p'.c⟩).hom)) : P'.Modules))).IsQuasicoherent]
    (eD : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
      ((pullback i).obj (schemeDifferentialPair p).1)) ≅ 𝟙_ (Spec (CommRingCat.of B)).Modules)
    (eD' : (pullback k').obj ((SheafOfModules.exteriorPower C'.sheaf (c + 1)).obj
      ((pullback i').obj (schemeDifferentialPair p').1)) ≅ 𝟙_ (Spec (CommRingCat.of B')).Modules)
    (heD_L : eD' =
      (pullback k').mapIso
          ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i' (c + 1)).app
              (schemeDifferentialPair p').1) inferInstance).symm ≪≫ (pullback i').mapIso eΩ') ≪≫
        (Scheme.Modules.pullbackComp k' i').app T' ≪≫ (Scheme.Modules.pullbackCongr sq').app T' ≪≫
        ((Scheme.Modules.pullbackComp q' a').app T').symm ≪≫ (pullback q').mapIso tU' ≪≫
        Scheme.Modules.pullbackObjUnitIso q')
    (heD_R : eD =
      (pullback k).mapIso
          ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i (c + 1)).app
              (schemeDifferentialPair p).1) inferInstance).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
        (Scheme.Modules.pullbackComp k i).app T ≪≫ (Scheme.Modules.pullbackCongr sqk).app T ≪≫
        ((Scheme.Modules.pullbackComp q a).app T).symm ≪≫ (pullback q).mapIso tU ≪≫
        Scheme.Modules.pullbackObjUnitIso q)
    (α : DualizingLine[f] ≅ localDeterminantLine p i (c + 1) hs (Nat.succ_pos c) hr rank)
    (α' : DualizingLine[f'] ≅ localDeterminantLine p' i' (c + 1) hs' (Nat.succ_pos c) hr' rank')
    (hchart :
      let chart : LCICurveChart f :=
        { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := c + 1,
          positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr,
          comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
      let chart' : LCICurveChart f' :=
        { W := C', e := 𝟙 C', etale := inferInstance, P := P', p := p', d := c + 1,
          positive := Nat.succ_pos c, smooth := hs', i := i', regular := hr',
          comm := hi'.trans (Category.id_comp f').symm, conormalRank := rank' }
      (pullback g').mapIso α ≪≫
        schemeNodalDualizingLine_chartComparison (S := S) (S' := S')
          ‹PrestableFamily f› ‹PrestableFamily f'› lam chart chart' g'
          (by rw [Category.comp_id, Category.id_comp]) =
        lam ≪≫ α')
    (frame : (pullback k).obj DualizingLine[f] ≅ tilde (ModuleCat.of B (ULift.{u} B)))
    (frame' : (pullback k').obj DualizingLine[f'] ≅ tilde (ModuleCat.of B' (ULift.{u} B')))
    (hL : frame' =
      (pullback k').mapIso α' ≪≫
        affineLocalDeterminantIdentification p' i' (c + 1) hs' (Nat.succ_pos c) hr' rank'
          k' (𝟙_ _) (𝟙_ _) eD' (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict qhat k eE) ≪≫
        MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
        MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of B')).mapIso
          (ULift.moduleEquiv.toModuleIso :
            ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm)
    (hR : frame =
      (pullback k).mapIso α ≪≫
        affineLocalDeterminantIdentification p i (c + 1) hs (Nat.succ_pos c) hr rank
          k (𝟙_ _) (𝟙_ _) eD eE ≪≫
        MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
        MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ULift.moduleEquiv.toModuleIso :
            ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm) :
    frame' = pullbackSquareTransport ek lam ≪≫ lineFrameRestrict qhat k frame := by
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := c + 1,
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr,
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let chart' : LCICurveChart f' :=
    { W := C', e := 𝟙 C', etale := inferInstance, P := P', p := p', d := c + 1,
      positive := Nat.succ_pos c, smooth := hs', i := i', regular := hr',
      comm := hi'.trans (Category.id_comp f').symm, conormalRank := rank' }
  let θ := schemeNodalDualizingLine_chartComparison (S := S) (S' := S')
    ‹PrestableFamily f› ‹PrestableFamily f'› lam chart chart' g'
    (by rw [Category.comp_id, Category.id_comp])
  have hg'_pb : IsPullback g' (𝟙 C') (𝟙 C) g' :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  have hnorm :=
    nodalDualizingLine_chartComparison_norm sq chart chart' g' h rfl hg'_pb sqP sqi lam hlam
  obtain ⟨detD, hdetD_hom, hθ_det⟩ :=
    lci_det_from_norm g g' chart chart' g' h rfl sqP sqi eAmb heAmb_pull θ hnorm
      N hN ν (hν.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  have hc0 : detD.hom ≫
      ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i' (c + 1)).app
          (schemeDifferentialPair p').1) inferInstance).symm ≪≫ (pullback i').mapIso eΩ').hom =
      (pullback g').map
        ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i (c + 1)).app
            (schemeDifferentialPair p).1) inferInstance).symm ≪≫ (pullback i).mapIso eΩ).hom ≫
      (Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app T ≫
      (pullback i').map θT.hom := by
    have hdetD_hom' : detD.hom =
        (Scheme.Modules.pullbackExteriorPowerComparison g' (c + 1)).app
            ((pullback i).obj (schemeDifferentialPair p).1) ≫
          (SheafOfModules.exteriorPower C'.sheaf (c + 1)).map
            ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso sqi.w).hom.app
                (schemeDifferentialPair p).1 ≫
              (pullback i').map eAmb.hom) :=
      hdetD_hom.trans (congrArg (_ ≫ ·) (Category.comp_id _))
    rw [hdetD_hom']
    exact hc0_eΩ
  have heD : eD' = pullbackSquareTransport ek detD ≪≫ pullbackFrameRestrict qhat k eD := by
    have hchain := pullbackFrameBaseChange_chain k i q a k' i' q' a' g' h qhat χSpec
      ek sqi.w sqk sq' sqa hqa θT detD
      ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i (c + 1)).app
          (schemeDifferentialPair p).1) inferInstance).symm ≪≫ (pullback i).mapIso eΩ)
      ((@asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison i' (c + 1)).app
          (schemeDifferentialPair p').1) inferInstance).symm ≪≫ (pullback i').mapIso eΩ')
      hc0 tU
    subst htU'
    rw [heD_L, heD_R]
    exact hchain
  have h2 := affineLocalDeterminantIdentification_baseChange
    p i (c + 1) hs (Nat.succ_pos c) hr rank
    p' i' hs' hr' rank'
    g' k k' qhat ek θ detD ν hθ_det eD eE eD'
    (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict qhat k eE) heD rfl
  exact nodalKoszulFrame_chase_abstract g' k k' qhat ek α α' lam θ hchart
    (affineLocalDeterminantIdentification p i (c + 1) hs (Nat.succ_pos c) hr rank
      k (𝟙_ _) (𝟙_ _) eD eE)
    (affineLocalDeterminantIdentification p' i' (c + 1) hs' (Nat.succ_pos c) hr' rank'
      k' (𝟙_ _) (𝟙_ _) eD' (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict qhat k eE))
    h2 frame frame' hL hR

/-- The frame of the nodal dualizing line at a chart commutes with base change. -/
theorem nodalKoszulFrame_baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n))
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    {C' : Scheme.{u}} (f' : C' ⟶ Spec (CommRingCat.of R')) [PrestableFamily f']
    (i' : C' ⟶ Proj (homogeneousSubmodule R' M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R' M' = f') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
    (sqi : IsPullback g' i' i (Proj.map ψ hψ))
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hr' : IsRegularClosedImmersion i') (hs' : SmoothOfRelativeDimension (c + 1) (projToSpec R' M'))
    (rank' : ∀ x : C', ∃ U : C'.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C'.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i'.conormal.obj.over U))
    {A A' : Type u} [CommRing A] [CommRing A'] (χ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))).comap χ)
    (a : Spec (CommRingCat.of A) ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (a' : Spec (CommRingCat.of A') ⟶ Proj (homogeneousSubmodule R' M')) [IsOpenImmersion a']
    (sqa : IsPullback a' (Spec.map (CommRingCat.ofHom χ)) (Proj.map ψ hψ) a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sqk : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶
      C') [Flat k']
    (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a')
    (ek : k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
    (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj) (hN : IsConormalBaseChange sqi.w N)
    (ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
      (SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj)
    (hν : ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj ≫
      (SheafOfModules.exteriorPower C'.sheaf c).map N.hom)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (lam : (pullback g').obj DualizingLine[f] ≅ DualizingLine[f'])
    (hlam : lam = ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose ‹PrestableFamily f› sq))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    (hD' : ((SheafOfModules.exteriorPower C'.sheaf (c + 1)).obj ((pullback i').obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R' M')).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R' M').base).homEquiv
          (Spec (CommRingCat.of R')).sheaf (Proj (homogeneousSubmodule R' M')).sheaf).symm
            ⟨(projToSpec R' M').c⟩).hom)) : (Proj (homogeneousSubmodule R' M')).Modules))).IsQuasicoherent) :
    nodalKoszulFrame c b' f' i' hi' hr' hs' rank' (CommRingCat.of A') (χ ∘ r) a' k' sq'
        (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict _ k eE)
        (pullbackSquareTransport sqa.w (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) ≪≫
          targetFrameRestrict _ a t) hD' =
      pullbackSquareTransport ek lam ≪≫
        lineFrameRestrict _ k
          (nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A) r a k sqk eE t hD) := by
  let θT := @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)
  let χSpec := Spec.map (CommRingCat.ofHom χ)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
  let q' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))
  let qhat := Spec.map (CommRingCat.ofHom (Ideal.quotientMap
    (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI))
  let t' := pullbackSquareTransport sqa.w θT ≪≫ targetFrameRestrict χSpec a t
  have hqa : qhat ≫ q = q' ≫ χSpec := by
    dsimp only [qhat, q, q', χSpec]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have ht'_tilde : t' ≪≫ tildeSelf =
      pullbackSquareTransport sqa.w θT ≪≫ pullbackFrameRestrict χSpec a (t ≪≫ tildeSelf) :=
    (Iso.trans_assoc (pullbackSquareTransport sqa.w θT) (targetFrameRestrict χSpec a t) tildeSelf).trans
      (congrArg (pullbackSquareTransport sqa.w θT ≪≫ ·) (targetFrameRestrict_trans_tildeSelf χSpec a t))
  let _ := hD
  let _ := hD'
  exact nodalKoszulFrame_baseChange_core
    (Spec.map (CommRingCat.ofHom φ)) (projToSpec R M) (projToSpec R' M') (Proj.map ψ hψ) sqP
    f i hi f' i' hi' g' sq sqi c hr hs rank hr' hs' rank'
    (omegaBaseChangeIso φ ψ hψ sqP) (omegaBaseChangeIso_pull_sections φ ψ hψ sqP)
    a a' χSpec sqa.w k q sqk.w k' q' sq'.w qhat ek hqa
    N hN ν hν eE lam hlam θT
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b)).choose
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b')).choose
    (detDiff_baseChange_eΩ c b b' φ ψ hψ hψb sqP hθ i i' g' sqi.w)
    (t ≪≫ tildeSelf) (t' ≪≫ tildeSelf) ht'_tilde
    (nodalFrameD c b f i hi hr hs rank (CommRingCat.of A) r a k sqk t hD)
    (nodalFrameD c b' f' i' hi' hr' hs' rank' (CommRingCat.of A') (χ ∘ r) a' k' sq' t' hD')
    (nodalFrameD_eq c b' f' i' hi' hr' hs' rank' (CommRingCat.of A') (χ ∘ r) a' k' sq' t' hD')
    (nodalFrameD_eq c b f i hi hr hs rank (CommRingCat.of A) r a k sqk t hD)
    (nodalChartLineIso c f i hi hr hs rank)
    (nodalChartLineIso c f' i' hi' hr' hs' rank')
    (schemeNodalDualizingLine_chartComparison_full_eq c f i hi hr hs rank f' i' hi' hr' hs' rank' g' lam)
    (nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A) r a k sqk eE t hD)
    (nodalKoszulFrame c b' f' i' hi' hr' hs' rank' (CommRingCat.of A') (χ ∘ r) a' k' sq'
      (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict qhat k eE) t' hD')
    (nodalKoszulFrame_eq c b' f' i' hi' hr' hs' rank' (CommRingCat.of A') (χ ∘ r) a' k' sq'
      (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict qhat k eE) t' hD')
    (nodalKoszulFrame_eq c b f i hi hr hs rank (CommRingCat.of A) r a k sqk eE t hD)

end HodgeAtoms
