module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every étale surjective scheme atlas of a projective bundle base change has the expected pure relative dimension. -/
@[blueprint "stack_projective_bundle_etale_atlas_pure_dimension"]
theorem stackProjectiveBundle_etaleAtlas_hasPureRelativeDimension
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hr : 1 ≤ r) (hF : EtaleModuleHasRank F r) :
    ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (U : AlgebraicGeometry.Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (stackProjectiveBundleProj Y hY F hF).left t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      PureRelativeDimension (r - 1)
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (stackProjectiveBundleProj Y hY F hF).left t)))) := by
  intro T t U p hEtale hSurj
  obtain ⟨R, e, hR⟩ := stackProjectiveBundle_chart Y hY F hF t
  let M := (projectiveBundleTestModule hY F hF t).dual
  let D : SheafOfModules T.ringCatSheaf := M.obj
  haveI : D.IsLocallyFree := M.property.1
  letI : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  obtain ⟨q, hqEtale, hqComp⟩ :=
    etale_factor_of_spaceRep_scheme
      (f := (stackProjectiveBundleProj Y hY F hF).left) R e M.obj.projectiveBundleπ hR p hEtale
  classical
  let E := projectiveBundleTestModule hY F hF t
  have hErank : ∀ z : T, E.rank z = r := by
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff E r).mp
      (projectiveBundleTestModule_isConstantRank hY F hF t)
  have hRankE : ∀ z : T, ∃ V : T.Opens, z ∈ V ∧
      Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj E.obj ≅
        SheafOfModules.free (ULift.{u} (Fin r))) := by
    intro z
    obtain ⟨V, hz, σ, hσ, hfinite⟩ := E.exists_generatingSections z
    letI : IsIso σ.π := hσ
    letI : Finite σ.I := hfinite
    letI : Fintype σ.I := Fintype.ofFinite σ.I
    have hcard : Nat.card σ.I = r := by
      calc
        Nat.card σ.I = E.rank z := (E.rank_apply_eq_natCard hz σ).symm
        _ = r := hErank z
    let eI : σ.I ≃ ULift.{u} (Fin r) := Fintype.equivOfCardEq (by simpa using hcard)
    refine ⟨V, hz, ?_⟩
    let T' : SheafOfModules (T.ringCatSheaf.over V) ⥤
        SheafOfModules (V : AlgebraicGeometry.Scheme.{u}).ringCatSheaf :=
      (Scheme.Modules.overEquiv V).functor
    have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u} (Fin r))) T' :=
      inferInstanceAs (CategoryTheory.Limits.PreservesColimitsOfShape (Discrete (ULift.{u} (Fin r)))
        (Scheme.Modules.overEquiv V).functor)
    let η : SheafOfModules.unit (V : AlgebraicGeometry.Scheme.{u}).ringCatSheaf ≅
        T'.obj (SheafOfModules.unit (T.ringCatSheaf.over V)) :=
      (Scheme.Modules.restrictUnitIso V.ι).symm ≪≫
        (Scheme.Modules.overFunctorEquiv V).symm.app (SheafOfModules.unit T.ringCatSheaf)
    exact ⟨((Scheme.Modules.overFunctorEquiv V).symm.app E.obj) ≪≫
      T'.mapIso (asIso σ.π).symm ≪≫
      T'.mapIso ((SheafOfModules.freeFunctor (R := T.ringCatSheaf.over V)).mapIso
        (Equiv.toIso eI)) ≪≫
      (SheafOfModules.mapFreeIso (R := T.ringCatSheaf.over V)
        (S := (V : AlgebraicGeometry.Scheme.{u}).ringCatSheaf) T'
        (ULift.{u} (Fin r)) η).symm⟩
  have dualLocalRank {Z : AlgebraicGeometry.Scheme.{u}} (N : Z.Modules)
      (hN : Scheme.Modules.isFiniteLocallyFree Z N)
      (hRank : ∀ z : Z, ∃ V : Z.Opens, z ∈ V ∧
        Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj N ≅
          SheafOfModules.free (ULift.{u} (Fin r)))) :
      ∀ z : Z, ∃ V : Z.Opens, z ∈ V ∧
        Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual
              (⟨N, hN⟩ : FiniteLocallyFreeSheaf Z)).obj ≅
          SheafOfModules.free (ULift.{u} (Fin r))) := by
    intro z
    obtain ⟨V, hz, hIso⟩ := hRank z
    obtain ⟨hIso⟩ := hIso
    refine ⟨V, hz, ⟨?_⟩⟩
    let Efl : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨N, hN⟩
    let alphaE := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app Efl.obj
    let alphaF := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app Efl.dual.obj
    let Epull := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback V.ι).obj Efl
    let Efree := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free V (ULift.{u} (Fin r))
    let hPullObj : Epull.obj ≅ Efree.obj :=
      eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj V.ι Efl) ≪≫
        alphaE.symm ≪≫ hIso
    let hPull : Epull ≅ Efree := ObjectProperty.isoMk _ hPullObj
    exact alphaF ≪≫
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          V.ι Efl.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso V.ι Efl)) ≪≫
      (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dualIsoOfIso hPull).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeIsoDual
          (X := V) (ULift.{u} (Fin r))).symm
  have hRankM : ∀ z : T, ∃ V : T.Opens, z ∈ V ∧
      Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj M.obj ≅
        SheafOfModules.free (ULift.{u} (Fin r))) := by
    simpa [M, E] using
      dualLocalRank E.obj E.property hRankE
  have hBundle : SmoothOfRelativeDimension (r - 1) M.obj.projectiveBundleπ :=
    HodgeAtoms.projectiveBundle_smoothOfRelativeDimension M.obj r hr hRankM
  have hqSmooth : SmoothOfRelativeDimension 0 q :=
    (AlgebraicGeometry.Etale.iff_smoothOfRelativeDimension_zero q).mp hqEtale
  letI : SmoothOfRelativeDimension 0 q := hqSmooth
  letI : SmoothOfRelativeDimension (r - 1) M.obj.projectiveBundleπ := hBundle
  have hcomp : SmoothOfRelativeDimension (0 + (r - 1))
      (q ≫ M.obj.projectiveBundleπ) := by
    infer_instance
  have hcomp' : SmoothOfRelativeDimension (r - 1)
      (q ≫ M.obj.projectiveBundleπ) := by
    simpa using hcomp
  have hPure : PureRelativeDimension (r - 1) (q ≫ M.obj.projectiveBundleπ) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      (q ≫ M.obj.projectiveBundleπ)).mp hcomp' |>.2
  rw [hqComp]
  exact hPure

end HodgeAtoms.Stack
