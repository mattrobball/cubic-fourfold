module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.underlying_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))
set_option quotPrecheck false in
local notation "rel" => (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

section Representatives
universe w w' v v' u u'
variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- A representative for a two-term complex restricts along a map of two-term complexes. -/
theorem RepresentsInDegree.double_restrict {F : A ⥤ B} [F.Additive] {L : DerivedCategory A ⥤ DerivedCategory B}
    {α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {U V Y Z : A} {d : U ⟶ V} {f : Y ⟶ Z} (i : U ⟶ Y) (k : V ⟶ Z) (hi : i ≫ f = d ≫ k)
    {K : DerivedCategory A} {M : B} {φ : DerivedCategory.Q.obj (double f rel) ⟶ K}
    {ψ : DerivedCategory.Q.obj (double d rel) ⟶ K}
    (hψ : DerivedCategory.Q.map (doubleMap rel (by decide) i k hi) ≫ φ = ψ)
    {t : L.obj K ⟶ (DerivedCategory.singleFunctor B (-1)).obj M} {c : F.obj Y ⟶ M}
    (h : RepresentsInDegree F L α (-1) (double f rel) M (L.map φ ≫ t) (F.map (doubleXIso₀ f rel).hom ≫ c)) :
    RepresentsInDegree F L α (-1) (double d rel) M (L.map ψ ≫ t)
      (F.map (doubleXIso₀ d rel).hom ≫ F.map i ≫ c) := by
  subst hψ
  have h' := h.map_comp (doubleMap rel (by decide) i k hi)
  have e : F.map ((doubleMap rel (by decide) i k hi).f (-1)) ≫ F.map (doubleXIso₀ f rel).hom ≫ c =
      F.map (doubleXIso₀ d rel).hom ≫ F.map i ≫ c := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, doubleMap_f₀]
    simp
  rw [e] at h'
  rwa [L.map_comp, Category.assoc]

/-- The zero map represents the zero map. -/
theorem representsInDegree_zero (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    [L.Additive]
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (n : ℤ) (K : CochainComplex A ℤ) {K' : DerivedCategory A} (M : B)
    (t : L.obj K' ⟶ (DerivedCategory.singleFunctor B n).obj M) {Y : B} (g : F.obj (K.X n) ⟶ Y) :
    RepresentsInDegree F L α n K M (L.map (0 : DerivedCategory.Q.obj K ⟶ K') ≫ t) (g ≫ 0) := by
  refine (representsInDegree_iff _ _ _ _ _ _ _ _).mpr ⟨0, ?_, ?_⟩
  · rw [Functor.map_zero, Functor.map_zero, zero_comp, zero_comp, comp_zero]
  · rw [comp_zero]; exact zero_comp.symm

end Representatives

set_option backward.isDefEq.respectTransparency false in
/-- The data of a conormal frame contain a representative of the arrow and a splitting. -/
theorem IsConormalFrame.hasConormalRepresentative (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) (h : IsConormalFrame hX hS A d ψ N dualIso c w s) :
    HasConormalRepresentative hX hS A d ψ c := by
  rw [isConormalFrame_iff] at h
  obtain ⟨M, m, I, a, γ, y, pt, ι, π, t, he, hr, hp, hv, hs, -⟩ := h
  exact (hasConormalRepresentative_iff hX hS A d ψ c).mpr ⟨M, m, I, a, γ, n, ι, π, he, hr, hs⟩

set_option backward.isDefEq.respectTransparency false in
/-- A conormal representative on a chart restricts to a direct summand of the presentation whose arrow
is the restriction of the given one. -/
theorem HasConormalRepresentative.restrict_summand (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) {Y Y₀ L L₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀) (f : L ⟶ L₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (φ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) f (by decide)) ⟶
      A.cotangentObject hX hS)
    (i : Y ⟶ L) (k : Y₀ ⟶ L₀) (hi : i ≫ f = d ≫ k) (r : L ⟶ Y) (hr : i ≫ r = 𝟙 Y)
    (hψ : DerivedCategory.Q.map (doubleMap rel (by decide) i k hi) ≫ φ = ψ)
    (c : RelativeConeEmbeddingChart p) (h : HasConormalRepresentative hX hS A f φ c) :
    HasConormalRepresentative hX hS A d ψ c := by
  rw [hasConormalRepresentative_iff] at h
  obtain ⟨M, m, I, a, γ, n, ι, π, he, hrep, hs⟩ := h
  let pull := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism c.toSource hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)))
  have : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism c.toSource hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)))).choose
  let over := SheafOfModules.overFunctor.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    (normalSheafChartEtaleObject c).object
  refine (hasConormalRepresentative_iff hX hS A d ψ c).mpr ⟨M, m, I, a, pull.map i ≫ γ, n,
    fun k => ι k ≫ over.map r, fun k => over.map i ≫ π k, he, hrep.double_restrict i k hi hψ, ?_⟩
  have e : ∀ k, (over.map i ≫ π k) ≫ ι k ≫ over.map r = over.map i ≫ (π k ≫ ι k) ≫ over.map r :=
    fun k => by simp only [Category.assoc]
  refine (Finset.sum_congr rfl fun k _ => e k).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp, ← Functor.map_comp, hr,
    CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- The zero section of the conormal module has value zero in every chart model of that module. -/
theorem conormalChart_value_zero {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i]
    (M : Mod((schemeStack U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M) :
  let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U trivialChart.v trivialChart.isEtale
  let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  (0 : M.val.obj (op (opensSite.obj ⊤))) =
    (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤)
      (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ 0))) := by
  intro trivialChart opensSite opens eps uD
  have h0 : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ 0 = 0 := map_zero _
  have h1 : modelM.hom.app (op ⊤) (ULift.up 0) = 0 := map_zero (modelM.hom.app (op ⊤)).hom
  rw [h0, h1]
  exact (moduleDirectImage_comp_underlying_apply eps M (op (opens.functor.obj ⊤)) 0).symm

set_option backward.isDefEq.respectTransparency false in
/-- A frame of a bundle for one arrow is a frame with zero conormal values for a zero arrow. -/
theorem IsConormalFrame.zero_arrow (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) {Y Y₀ Y₁ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) (h : IsConormalFrame hX hS A d ψ N dualIso c w s)
    (d' : Y ⟶ Y₁) :
    letI := c.isClosedImmersion
    IsConormalFrame hX hS A d' 0 N dualIso c (fun _ => (0 : Γ(c.i.conormal.obj, ⊤))) s := by
  have := c.isClosedImmersion
  rw [isConormalFrame_iff] at h ⊢
  obtain ⟨M, m, I, a, γ, y, pt, ι, π, t, he, hr, hp, hv, hrest⟩ := h
  have := dmStackDerivedPullback_additive c.toSource hX
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U))
  have : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism c.toSource hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)))).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism c.toSource hX
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)))).choose
  refine ⟨M, m, I, a, 0, y, pt, ι, π, t, he, representsInDegree_zero _ _ _ _ _ _ _ _, hp, fun k => ?_, hrest⟩
  exact conormalChart_value_zero c.i M m

end HodgeAtoms.Stack
