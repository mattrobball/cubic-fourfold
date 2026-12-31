module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent

/-!
# The absolute localization term from the cohomology of the weight-zero obstruction morphism

Suppose the weight-zero part of the restricted obstruction morphism is an isomorphism on `H⁰` and
an epimorphism on `H⁻¹`. Then it is a two-term obstruction theory of constant ranks on the
connected fixed component, it has a cone, and the absolute localization term exists.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- A cochain complex vanishing outside degrees `-1` and `0` is the two-term complex of its
differential. -/
theorem nonempty_double_iso {A : Type*} [Category* A] [Preadditive A] [Limits.HasZeroObject A]
    (K : CochainComplex A ℤ) (hK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (K.X i)) :
    Nonempty (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (K.d (-1) 0) (by decide) ≅ K) := by
  classical
  let d := K.d (-1) 0
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let distinct : (-1 : ℤ) ≠ 0 := by decide
  let E := HomologicalComplex.double d step
  let atDegree (i : ℤ) : E.X i ≅ K.X i := by
    by_cases hi : i = -1
    · subst i
      exact HomologicalComplex.doubleXIso₀ d step
    by_cases hz : i = 0
    · subst i
      exact HomologicalComplex.doubleXIso₁ d step distinct
    exact (HomologicalComplex.isZero_double_X d step i hi hz).iso (hK i hi hz)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (C₁ := E) (C₂ := K) atDegree ?_⟩
  intro i j hij
  change i + 1 = j at hij
  by_cases hi : i = -1
  · subst i
    have hj : j = 0 := by omega
    subst j
    simp [atDegree, E, HomologicalComplex.double_d d step distinct, d]
  by_cases hz : i = 0
  · exact (hK j (by omega) (by omega)).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_double_X d step i hi hz).eq_of_src _ _

section Presentation

variable {k : Type} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsDeligneMumford (OnBase F).X)
  {E : DerivedCategory (DifferentialStackModules (OnBase F).X)} {desc : _}
  (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF
    (trivialDmStackGroupAction G(k,r) F)
    (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF)
    (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF) E desc)

/-- The weight subbundles of a two-term equivariant presentation present the weight summand. -/
theorem nonempty_weightSummand_presentation
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    Nonempty (GlobalTwoTermPresentation (OnBase F).X hF
      ((mkSplitTorusWeightSummandsObjData r F hF E desc).summand χ)) := by
  obtain ⟨hfree, e, -⟩ := (mkSplitTorusWeightSummandsCompat r F hF E desc).bundle_presentation V χ
  have hz : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero ((V.weightSubbundleComplex χ).X i) := by
    intro i h₁ h₀
    have : Mono ((V.weightSubbundleInclusion χ).f i) := by
      change Mono (Limits.image.ι _)
      infer_instance
    exact Limits.IsZero.of_mono ((V.weightSubbundleInclusion χ).f i) (hV i h₁ h₀)
  obtain ⟨g⟩ := nonempty_double_iso (V.weightSubbundleComplex χ) hz
  exact ⟨{
    neg := (V.weightSubbundleComplex χ).X (-1)
    zero := (V.weightSubbundleComplex χ).X 0
    differential := (V.weightSubbundleComplex χ).d (-1) 0
    neg_locallyFree := hfree (-1)
    zero_locallyFree := hfree 0
    iso := DerivedCategory.Q.mapIso g ≪≫ e }⟩

end Presentation

/-- If the weight-zero part of the restricted obstruction morphism is an isomorphism on `H⁰` and an
epimorphism on `H⁻¹`, then the absolute localization term exists. -/
theorem exists_absoluteTerm_of_cohomology {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (i : StackOver.Hom (OnBase F) X) (A : RelativeDmCotangentPresentation X.toBase)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hS)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X
      hF.1 (trivialDmStackGroupAction G(k,r) F) ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction G(k,r) F)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    (C : RelativeDmCotangentPresentation (OnBase F).toBase) :
    let S := Spec (CommRingCat.of k)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q : StackOver.Hom (OnBase F) base := StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)
    let hB := fieldBase_smoothAlgebraicStackOfDimension k
    let cell : (i.left ≫ X.toBase : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
        (OnBase F).toBase ≫ 𝟙 _ :=
      eqToIso (Over.w i) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor (OnBase F).toBase).symm
    let j : StackOver.Hom base base := 𝟙 base.toOver
    let φ₀ := fixedFullObstructionWeightZeroMorphism (f := X.toBase) (g := q.left)
      (hX := hX) (hF := hF.1) (hS := hS) (hB := hB.1) i.left j.left cell A C φ
      (mkSplitTorusWeightSummandsObjData r F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀) →
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀) →
      ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS i A φ desc
        (trivialEquivariantDMStack F hF r) x := by
  intro S base q hB cell j φ₀ h₀ h₁
  let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let p : StackOver.Hom X base := StackOver.Hom.mk' X.toBase (fun _ _ => rfl)
  let W := mkSplitTorusWeightSummandsObjData r F hF.1
    ((dmStackDerivedPullback i.left hX hF.1).obj K) desc
  obtain ⟨P⟩ := nonempty_weightSummand_presentation hF.1 V hV 1
  have : ConnectedSpace (StackPoints (OnBase F).toOver.left) :=
    inferInstanceAs (ConnectedSpace (StackPoints (OnBase F).X))
  obtain ⟨r₁, r₀, hr⟩ := exists_hasRanks_of_connected (f := q.left) hF.1 hB.1 C P φ₀ h₀ h₁
  obtain ⟨H⟩ := relativeBehrendFantechiConePresentation hF hB q _
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hF hB q _ hr)
  obtain ⟨d, hd⟩ := torsorQuotientCoconeDescent (𝟙 T) F F
    (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _)
  obtain ⟨y, hy⟩ := restrictedWeightZeroCycle_of_cone F hF hX hS hB i j p q cell A C φ W P
    r₁ r₀ hd h₀ h₁ H
  exact absoluteRestrictedVirtualLocalizationTerm_of_fixed r F hF hX hS i A φ desc V hV r₁ r₀ y hy

end HodgeAtoms
