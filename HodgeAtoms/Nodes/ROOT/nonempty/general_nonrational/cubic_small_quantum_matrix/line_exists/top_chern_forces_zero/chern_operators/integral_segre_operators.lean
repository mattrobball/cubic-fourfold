module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow

universe u

/-- The degree-`j` integral Segre operator of a positive constant rank vector bundle.
It pulls back to the projective bundle of lines, caps with the `(e - 1 + j)`-fold
power of the hyperplane first Chern operator, and pushes forward. Negative degrees
give zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.integral_segre_operators"]
def integralSegreOperator (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (E : Y.Modules) (hE : Scheme.Modules.isFiniteLocallyFree _ E)
    (e : ℕ) (he : 1 ≤ e)
    (hrank : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅
        SheafOfModules.free (ULift.{u} (Fin e))))
    (k j : ℤ) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
    ChowGroup Y k →+ ChowGroup Y (k - j) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  by_cases hj : 0 ≤ j
  · let B : FiniteLocallyFreeSheaf Y := ⟨E, hE⟩
    let D := Stack.dualQuasicoherent B
    let F : Y.Modules := D.obj
    letI : F.IsQuasicoherent := D.property
    let P := F.projectiveBundle
    let bundle := projectiveBundleOfLines Y E hE e he hrank
    let p : P ⟶ Y := bundle.1.hom
    let O1 : InvertibleSheaf P := bundle.2
    letI : SheafOfModules.isInvertible P O1.obj := O1.property
    letI : P.Over (Spec (.of K)) := ⟨p ≫ (Y ↘ Spec (.of K))⟩
    letI : p.IsOver (Spec (.of K)) := ⟨rfl⟩
    haveI : F.IsFiniteType := FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        B.dual
    haveI : IsProper p := F.isProper_projectiveBundleπ
    have hDualRank (x : Y) : ∃ U : Y.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj F ≅
          SheafOfModules.free (ULift.{u} (Fin e))) := by
      obtain ⟨U, hx, ⟨triv⟩⟩ := hrank x
      refine ⟨U, hx, ⟨?_⟩⟩
      let free := FiniteLocallyFreeSheaf.free (U : Scheme.{u}) (ULift.{u} (Fin e))
      let pullTriv : (FiniteLocallyFreeSheaf.pullback U.ι).obj B ≅ free :=
        ObjectProperty.isoMk _
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι B) ≪≫
            ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E).symm ≪≫ triv)
      let dualTriv :=
        FiniteLocallyFreeSheaf.pullbackDualIso U.ι B ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso pullTriv.symm.op ≪≫
          (FiniteLocallyFreeSheaf.freeIsoDual (U : Scheme.{u}) (ULift.{u} (Fin e))).symm
      exact (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι B.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree (U : Scheme.{u})).ι.mapIso dualTriv
    have hs : SmoothOfRelativeDimension (e - 1) p :=
      projectiveBundle_smoothOfRelativeDimension F e he hDualRank
    have facts := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension p).mp hs
    haveI : Smooth p := facts.1
    haveI : Flat p := by infer_instance
    haveI : PureRelativeDimension (e - 1) p := facts.2
    haveI : LocallyOfFiniteType (P ↘ Spec (.of K)) :=
      locallyOfFiniteType_comp p (Y ↘ Spec (.of K))
    haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of K))
    let pull := ChowGroup.flatPullback K p (e - 1) (n := k)
    let cap := ChernOperators.chernCapPow K O1.obj (e - 1 + j.toNat) (k - j)
    have hdeg : k + ((e - 1 : ℕ) : ℤ) = (k - j) + ((e - 1 + j.toNat : ℕ) : ℤ) := by
      omega
    exact (ChowGroup.map K p).comp (cap.comp (hdeg ▸ pull))
  · exact 0

end HodgeAtoms.Chow
