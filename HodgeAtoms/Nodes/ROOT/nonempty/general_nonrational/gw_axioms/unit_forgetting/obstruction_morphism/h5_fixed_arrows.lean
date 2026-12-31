module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite

public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_cotangent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_trace_duality_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_universal_trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_monoidal_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_trace_of_affine_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.exact_pairing_single
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)


local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ret[X])

/-- An invertible change of the trace target preserves trace duality. -/
theorem forgettingTracePostIso
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.OplaxMonoidal] {X T E : A} {U U' : B}
    (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U) (i : U ≅ U')
    (ht : IsIso (traceDualityMorphism adj ev tr)) :
    IsIso (traceDualityMorphism adj ev (tr ≫ i.hom)) := by
  have he : traceDualityMorphism adj ev (tr ≫ i.hom) =
      traceDualityMorphism adj ev tr ≫ (ihom (R.obj X)).map i.hom := by
    apply ((ihom.adjunction (R.obj X)).homEquiv (R.obj T) U').symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm,
      traceDualityMorphism_uncurry, traceDualityMorphism_uncurry]
    simp only [Category.assoc]
  rw [he]
  infer_instance

/-- On two fixed curves, normalized differentials related by contraction give
isomorphic obstruction arrows via the affine trace and the unit on bundles. -/
theorem forgettingFixedArrows
    {P Q M : StackInGroupoids.{0}}
    (p : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (q : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (ρ : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) (e : ρ ≫ q ≅ p)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hM : IsDeligneMumford M)
    (base : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hproper : IsProperStack p)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) p)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) p)
    (hc : hasAffineNodalSchemeCharts p)
    {tr trQ : SchemeNodalTraceFamily.{0}} (ht : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (D : NodalTraceData q hQ hM trQ)
    (V : Mod[Q]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[Q]) V)
    (A : D[Q]) (A' : D[P]) (B : D[M]) :
    let D' := (system.descent p hP hM hc).data
    let H := (DerivedCategory.singleFunctor (Mod[Q]) (-1)).obj D.line
    let K := (DerivedCategory.singleFunctor (Mod[P]) (-1)).obj D'.line
    let X := (DerivedCategory.singleFunctor (Mod[Q]) 0).obj V
    let F := dmStackDerivedPullback ρ hQ hP
    let Lq := dmStackDerivedPullback q hM hQ
    let Lp := dmStackDerivedPullback p hM hP
    let Rp := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)
    let Rq := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism ρ hQ hP)
    let adj : dmStackDerivedPullback ρ hQ hP ⊣ R :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ret[Q]) (Ret[P])
        (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj
    let ap : dmStackDerivedPullback p hM hP ⊣ Rp :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[P])
        (inducedEtaleRingedToposMorphism p hM hP)).derivedAdj
    let aq : dmStackDerivedPullback q hM hQ ⊣ Rq :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[Q])
        (inducedEtaleRingedToposMorphism q hM hQ)).derivedAdj
    let m := (dmDerivedPullbackCompIso q ρ hM hQ hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP e
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[Q])
    letI := derivedSheafMonoidalClosedData (Ret[P])
    letI : Lq.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hM hQ)
    letI : Lp.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
    ∀ (d : A ⟶ Lq.obj B) (d' : A' ⟶ Lp.obj B)
      [_hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[Q])
        (inducedEtaleRingedToposMorphism q hM hQ)).1 H B)]
      [_hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[P])
        (inducedEtaleRingedToposMorphism p hM hP)).1 K B)]
      (i : A' ≅ F.obj A), i.hom ≫ F.map d ≫ m.hom.app B = d' →
    (∀ W : Mod[Q], SheafOfModules.isFiniteLocallyFree (Oet[Q]) W →
      ∀ j : ℤ, IsIso (adj.unit.app ((DerivedCategory.singleFunctor (Mod[Q]) j).obj W))) →
    IsIso (traceDualityMorphism aq (traceEvalPair X H) D.trace) →
    IsIso (traceDualityMorphism ap (traceEvalPair (F.obj X) K) D'.trace) →
    (A ≅ (ihom X).obj (𝟙_ D[Q])) →
    ∃ j : Rq.obj (A ⊗ H) ≅ Rp.obj (A' ⊗ K),
      j.hom ≫ universalCotangentMorphismComposite p hP hM A' K (Lp.obj B) B d' (𝟙 _)
        (D'.trace ≫ (etaleDerivedTensorUnitIso M).inv) =
      universalCotangentMorphismComposite q hQ hM A H (Lq.obj B) B d (𝟙 _)
        (D.trace ≫ (etaleDerivedTensorUnitIso M).inv) := by
  intro D' H K X F Lq Lp Rp Rq R adj ap aq m
  let := derivedSheafMonoidalClosedData (Ret[M])
  let := derivedSheafMonoidalClosedData (Ret[Q])
  let := derivedSheafMonoidalClosedData (Ret[P])
  let : F.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism ρ hQ hP)
  let : Lq.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hM hQ)
  let : Lp.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
  intro d d' hγ hγ' i hd hu hq hp hA
  have := D.invertible
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[Q]) D.line :=
    ⟨inferInstance, inferInstance⟩
  have : IsIso (adj.unit.app H) := hu D.line hW (-1)
  obtain ⟨b, hb, _⟩ := forgettingTraceOfAffineCharts p q ρ e hP hQ hM base hproper hflat hfp
    hc ht system D (by infer_instance)
  have : IsIso (adj.unit.app X) := hu V hV 0
  let := HodgeAtoms.exactPairingSingleFiniteLocallyFree (X := Q) V hV
  have : IsIso (F.ihomComparison X) := F.ihomComparison_isIso_of_exactPairing
    ((ihom X).obj (𝟙_ D[Q])) X
  refine universalCotangentMorphismComposite_of_traceDuality p q ρ hP hQ hM A H (Lq.obj B)
    X A' K (Lp.obj B) B d d' (𝟙 _) (𝟙 _) _ _ m
    (forgettingCotangentTriangle_isMonoidal q ρ p e hQ hM hP)
    i (m.hom.app B) hd (by simp) b ?_ (by infer_instance) (by infer_instance)
    (forgettingTracePostIso aq _ _ (etaleDerivedTensorUnitIso M).symm hq)
    (forgettingTracePostIso ap _ _ (etaleDerivedTensorUnitIso M).symm hp) hA
  simpa only [Category.assoc] using congrArg (fun z => z ≫ (etaleDerivedTensorUnitIso M).inv) hb

end HodgeAtoms.Stack
