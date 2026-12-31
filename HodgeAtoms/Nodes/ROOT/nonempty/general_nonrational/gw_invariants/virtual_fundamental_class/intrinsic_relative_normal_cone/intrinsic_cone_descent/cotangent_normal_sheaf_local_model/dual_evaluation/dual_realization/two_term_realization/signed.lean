module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.two_term_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.unit_dual_comparison

/-!
# The realization of the derived dual of a presented object

An object of the derived category which is presented by a map of finite locally free modules has as derived
dual of its pullback the complex of the pulled back dual map. The sign is chosen such that the term in degree
one is included without a sign.
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- An isomorphism of a dual with a complex, composed with the map of duals given by an isomorphism, seen
through a natural comparison of the duals. -/
private theorem neg_realization_comp {A : Type*} [Category* A] [Preadditive A] {X K D₁ D₂ E₁ E₂ : A}
    {r : X ⟶ D₁} {u : D₁ ⟶ D₂} {c₂ : D₂ ⟶ E₂} {v : E₂ ⟶ E₁} {c₁ : D₁ ⟶ E₁} {ε : X ⟶ K} {ρ : K ⟶ E₁}
    (h : u ≫ c₂ ≫ v = c₁) (hr : r ≫ c₁ = ε ≫ ρ) : ((-r) ≫ u) ≫ c₂ ≫ v = (-ε) ≫ ρ := by
  rw [Category.assoc, h, Preadditive.neg_comp, Preadditive.neg_comp, hr]

/-- The negative of an isomorphism. -/
private theorem exists_iso_hom_eq_neg {A : Type*} [Category* A] [Preadditive A] {X Y : A} (r : X ≅ Y) :
    ∃ s : X ≅ Y, s.hom = -r.hom :=
  ⟨⟨-r.hom, -r.inv, by simp, by simp⟩, rfl⟩

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- Let `A` be presented by a map `d` of finite locally free modules whose pullbacks are finite locally free.
The complex of the pullback of the dual of `d`, in degrees zero and one, is isomorphic to the derived dual of
the pullback of `A`, and the isomorphism is, after comparing with the dual of the presentation, given by a map
of complexes which in degree one is the inclusion, followed by the realization of the derived dual. The
inclusion in degree one consists of cycles. -/
theorem exists_presentedRealization [(modulePullback R S g).Additive]
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ N)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N)
    (hM' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) ((modulePullback R S g).obj M))
    (hN' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) ((modulePullback R S g).obj N))
    {A : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    (e : DerivedCategory.Q.obj
      ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)) ≅ A) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)
    let s₁ : ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let a := Arrow.mk ((modulePullback R S g).map (dualR.map d.op))
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)) :=
      (ringedToposTotalLeftPullback R S g).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dchosen : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)) :=
      (ringedToposTotalLeftPullback R S g).op ⋙
        (@MonoidalClosed.internalHom _ _ _ (derivedSheafMonoidalClosedData S)).flip.obj (𝟙_ _)
    let pulledA := (ringedToposTotalLeftPullback R S g).obj A
    let dualComparisonA : Dchosen.obj (op A) ≅ Dglobal.obj (op A) := by
      exact ((@ihom.adjunction _ _ _ pulledA
        ((derivedSheafMonoidalClosedData S).closed pulledA)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledA
            ((derivedSheafMonoidalClosed S).some.closed pulledA))).app (𝟙_ _)
    ∃ (ε : (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a ⟶
        ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P)))
      (r : DerivedCategory.Q.obj
        ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a) ≅
          Dchosen.obj (op (DerivedCategory.Q.obj P))),
      (modulePullback R S g).map (dualR.map (HomologicalComplex.doubleXIso₀ d
              (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom.op) ≫
          (modulePullback R S g).map s₁.inv = doubleInclusion a ≫ ε.f 1 ∧
      (modulePullback R S g).map s₁.inv ≫ (((modulePullback R S g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((sheafCochainDual R).obj (op P))).d 1 2 = 0 ∧
      (r ≪≫ Dchosen.mapIso e.symm.op).hom ≫ dualComparisonA.hom ≫ Dglobal.map e.hom.op =
        DerivedCategory.Q.map ε ≫ pullbackDualRealization R S g P := by
  let _ := derived_monoidal_structure S
  intro dualR P s₁ a Dglobal Dchosen pulledA dualComparisonA
  obtain ⟨ε, r, hε, hr⟩ := exists_twoTermRealization R S g d hM hN hM' hN'
  obtain ⟨s, hs⟩ := exists_iso_hom_eq_neg r
  refine ⟨-ε.hom, s, ?_, ?_, ?_⟩
  · refine ((modulePullback R S g).map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (Preadditive.comp_neg (doubleInclusion a) (ε.hom.f 1)).symm
    rw [hε, Functor.map_neg, neg_neg]
  · have hz : IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a).X 2) :=
      HomologicalComplex.isZero_double_X a.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) 2 (by decide) (by decide)
    exact (hz.of_iso ((HomologicalComplex.eval _ (ComplexShape.up ℤ) 2).mapIso ε).symm).eq_of_tgt _ _
  · have hn := unitDualComparison_natural (derivedSheafMonoidalClosedData S)
      (derivedSheafMonoidalClosed S).some (ringedToposTotalLeftPullback R S g) e.hom e.inv
    rw [e.hom_inv_id] at hn
    have hn' := hn.trans ((congrArg (fun t => _ ≫ t) (Dglobal.map_id _)).trans (Category.comp_id _))
    have h := neg_realization_comp hn' hr
    rw [Functor.map_neg]
    refine Eq.trans ?_ h
    exact congrArg (fun t => (t ≫ Dchosen.map e.inv.op) ≫ dualComparisonA.hom ≫ Dglobal.map e.hom.op) hs

end HodgeAtoms.Stack
