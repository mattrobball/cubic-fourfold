module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalTraceDualityBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodalBetaPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceDualityForms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.singleTensorPairingBaseChange

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "single[" X "," n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

local notation "D[" g "," n "," M "]" =>
  derivedSingleCochainComparison (Scheme.Modules.pullback g) L[g] α[g] n M

local notation "σ[" g "]" => totalLeftDerivedShiftIso
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)

local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "τ[" f "]" => @Functor.commShiftIso _ _ _ _ (Stacks.Duality.derivedPushforward f) ℤ
  _ _ _ (Scheme.Modules.rightDerivedPushforward_commShift f) (1 : ℤ)

local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- Pass a coefficient square through a natural base-change map and change the
identification of the target coefficient. -/
theorem pushCoefficientSquare
    {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
    (R : A ⥤ B) (R' : A' ⥤ B') (K : A ⥤ A') (G : B ⥤ B') (b : R ⋙ G ⟶ K ⋙ R')
    {T X : A} {T' T'' X' X'' : A'} {W : B} {W' W'' : B'}
    (s : T ⟶ X) (s' : T' ⟶ X') (s'' : T'' ⟶ X'')
    (u : W ⟶ R.obj T) (u' : W' ⟶ R'.obj T') (u'' : W'' ⟶ R'.obj T'')
    (t : K.obj T ⟶ T') (x : K.obj X ⟶ X') (w : G.obj W ⟶ W')
    (p : T' ⟶ T'') (r : X' ⟶ X'') (v : W' ⟶ W'')
    (ht : K.map s ≫ x = t ≫ s')
    (hw : w ≫ u' = G.map u ≫ b.app T ≫ R'.map t)
    (hp : p ≫ s'' = s' ≫ r) (hv : v ≫ u'' = u' ≫ R'.map p) :
    G.map (u ≫ R.map s) ≫ b.app X ≫ R'.map (x ≫ r) =
      (w ≫ v) ≫ u'' ≫ R'.map s'' := by
  have hb : G.map (R.map s) ≫ b.app X = b.app T ≫ R'.map (K.map s) := b.naturality s
  rw [G.map_comp, Category.assoc, reassoc_of% hb, ← R'.map_comp,
    ← Category.assoc (K.map s), ht, Category.assoc w, reassoc_of% hv,
    ← R'.map_comp, hp, reassoc_of% hw,
    ← R'.map_comp, Category.assoc]

attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

/-- The dual-tensor square on the curve, before applying the direct image. -/
theorem schemeTraceCoefficientComparison_pullback {C C' : Scheme.{0}} (k : C' ⟶ C)
    (V W : C.Modules) [V.IsQuasicoherent] (W' : C'.Modules)
    (l : (Scheme.Modules.pullback k).obj W ⟶ W')
    (hV : Scheme.Modules.isFiniteLocallyFree C V) (hW : Scheme.Modules.isFiniteLocallyFree C W)
    (hV' : Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback k).obj V))
    (hW' : Scheme.Modules.isFiniteLocallyFree C' W')
    (ha : IsIso (schemeDegreeZeroPullbackComparison k V)) (hk : schemeDerivedPullbackIsStrong k) :
    letI := ha
    letI : (L[k]).OplaxMonoidal := schemeDerivedPullbackOplax k
    letI : IsIso (Functor.OplaxMonoidal.η L[k]) := hk.2
    letI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ L[k] X Y) := hk.1
    letI : (L[k]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[k]
    L[k].map (schemeTraceCoefficientComparison V W hV hW) ≫
      dualTensorTransport L[k] (asIso (schemeDegreeZeroPullbackComparison k V))
        (D[k, -1, W] ≫ (single[C', -1]).map l) =
      ((σ[k]).hom.app ((single[C, 0]).obj (SheafOfModules.dual V ⊗ W)) ≫
        (D[k, 0, SheafOfModules.dual V ⊗ W] ≫ (single[C', 0]).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k) (SheafOfModules.dual V) W ≫
            (schemePullbackDualComparison k V ⊗ₘ l)))⟦(1 : ℤ)⟧') ≫
      schemeTraceCoefficientComparison ((Scheme.Modules.pullback k).obj V) W' hV' hW' := by
  letI := ha
  letI : (L[k]).OplaxMonoidal := schemeDerivedPullbackOplax k
  letI : IsIso (Functor.OplaxMonoidal.η L[k]) := hk.2
  letI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ L[k] X Y) := hk.1
  letI : (L[k]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[k]
  have hD := schemeDual_isFiniteLocallyFree hV
  have hd := schemeFiniteLocallyFree_flat C _ hD
  have hd' := schemeFiniteLocallyFree_flat C' _ (schemeDual_isFiniteLocallyFree hV')
  have hfd := schemeFiniteLocallyFree_flat C' _ (schemePullback_isFiniteLocallyFree k hD)
  have hs := singleTensorShift_baseChange k (schemePullbackDualComparison k V) l hd
    (schemeFiniteLocallyFree_flat C W hW) hfd
    (schemeFiniteLocallyFree_flat C' _ (schemePullback_isFiniteLocallyFree k hW))
    hd' (schemeFiniteLocallyFree_flat C' W' hW')
  have hq := singleTensorPairing_baseChange k (schemePullbackDualComparison k V)
    ((ihom.ev V).app (𝟙_ C.Modules))
    ((ihom.ev ((Scheme.Modules.pullback k).obj V)).app (𝟙_ C'.Modules))
    (schemePullbackDualComparison_evaluation k V) (schemeFiniteLocallyFree_flat C V hV) hd
    (schemeFiniteLocallyFree_flat C' _ hV') hfd hd'
  rw [schemeTraceCoefficientComparison_eq_curry V W hV hW hd,
    schemeTraceCoefficientComparison_eq_curry _ W' hV' hW' hd']
  exact dualTensorTransport_pairing L[k] _ _ _ _ _
    (D[k, 0, SheafOfModules.dual V] ≫ (single[C', 0]).map (schemePullbackDualComparison k V))
    _ (asIso (schemeDegreeZeroPullbackComparison k V)) hs hq

/-- Base change for the comparison from the shifted pushforward to the trace source,
including the dual of an arbitrary identification of the pulled-back bundle. -/
theorem nodalBeta {C T C' T' : Scheme.{0}} {q : C ⟶ T} {q' : C' ⟶ T'}
    {g : T' ⟶ T} {k : C' ⟶ C} (sq : IsPullback k q' q g) [hq : PrestableFamily q]
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (V' : C'.Modules) (hV' : Scheme.Modules.isFiniteLocallyFree C' V')
    (φ : (Scheme.Modules.pullback k).obj V ≅ V')
    (hW : Scheme.Modules.isFiniteLocallyFree C ω[q])
    (hW' : letI := PrestableFamily.of_isPullback sq
      Scheme.Modules.isFiniteLocallyFree C' ω[q'])
    (ha : IsIso (schemeDegreeZeroPullbackComparison k V)) (hk : schemeDerivedPullbackIsStrong k) :
    letI := PrestableFamily.of_isPullback sq
    letI := ha
    letI : (L[k]).OplaxMonoidal := schemeDerivedPullbackOplax k
    letI : IsIso (Functor.OplaxMonoidal.η L[k]) := hk.2
    letI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ L[k] X Y) := hk.1
    letI : (L[k]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[k]
    let ψ := (SheafOfModules.dualIso φ).hom ⊗ₘ 𝟙 ω[q']
    L[g].map ((τ[q]).inv.app ((single[C, 0]).obj (SheafOfModules.dual V ⊗ ω[q])) ≫
      R[q].map (schemeTraceCoefficientComparison V ω[q] hV hW)) ≫
      (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨sq.w⟩).app (schemeTraceSource V ω[q]) ≫
      R[q'].map (dualTensorTransport L[k]
        (asIso (schemeDegreeZeroPullbackComparison k V) ≪≫ (single[C', 0]).mapIso φ)
        (schemeShiftedLinePullback q q' g k sq hq)) =
      (schemeNodalCoefficientBaseChangeShifted sq V hV ≫
        (R[q'].map ((single[C', 0]).map ψ))⟦(1 : ℤ)⟧') ≫
      (τ[q']).inv.app ((single[C', 0]).obj (SheafOfModules.dual V' ⊗ ω[q'])) ≫
      R[q'].map (schemeTraceCoefficientComparison V' ω[q'] hV' hW') := by
  letI := PrestableFamily.of_isPullback sq
  letI := ha
  letI : (L[k]).OplaxMonoidal := schemeDerivedPullbackOplax k
  letI : IsIso (Functor.OplaxMonoidal.η L[k]) := hk.2
  letI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ L[k] X Y) := hk.1
  letI : (L[k]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[k]
  intro ψ
  letI : V.IsFinitePresentation := hV.2
  let l := (schemeNodalDualizingLineBaseChangeIso hq sq).hom
  have hl : schemeShiftedLinePullback q q' g k sq hq =
      D[k, -1, ω[q]] ≫ (single[C', -1]).map l := by
    rw [schemeShiftedLinePullback_def, derivedSingleCochainComparison_eq_public,
      Functor.map_comp, Category.assoc]
    rfl
  have hF := schemePullback_isFiniteLocallyFree k hV
  have ht := schemeTraceCoefficientComparison_pullback k V ω[q] ω[q'] l hV hW hF hW' ha hk
  have hw := schemeDualCoefficientShift_baseChange q q' g k sq V ω[q] ω[q'] l
  have hp := schemeTraceCoefficientComparison_naturality ω[q'] hV' hF hW' φ.inv
  have hv := (τ[q']).inv.naturality ((single[C', 0]).map ψ)
  rw [hl, dualTensorTransport_trans_iso]
  exact pushCoefficientSquare R[q] R[q'] L[k] L[g]
    (Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨sq.w⟩)
    (schemeTraceCoefficientComparison V ω[q] hV hW)
    (schemeTraceCoefficientComparison _ ω[q'] hF hW')
    (schemeTraceCoefficientComparison V' ω[q'] hV' hW')
    ((τ[q]).inv.app _) ((τ[q']).inv.app _) ((τ[q']).inv.app _)
    _ _ (schemeNodalCoefficientBaseChangeShifted sq V hV)
    (((single[C', 0]).map ψ)⟦(1 : ℤ)⟧') _ ((R[q'].map ((single[C', 0]).map ψ))⟦(1 : ℤ)⟧')
    ht hw (by
      dsimp only [ψ]
      rw [SheafOfModules.dualIso_hom φ, Functor.mapIso_inv]
      exact hp) hv

end HodgeAtoms
