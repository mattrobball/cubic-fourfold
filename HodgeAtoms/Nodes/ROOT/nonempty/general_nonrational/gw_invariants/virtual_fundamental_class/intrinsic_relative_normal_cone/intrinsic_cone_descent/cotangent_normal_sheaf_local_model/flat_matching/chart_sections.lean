module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.augmentation_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
public noncomputable section
open scoped AlgebraicGeometry

open HomologicalComplex
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- The ordinary derivation induced by the smooth augmentation
agrees with the chart differential on Zariski sections of the ideal. -/
def ChartConormalSectionTest {U P : Scheme.{u}} (i : U ⟶ P)
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A₀ A' B' : Sheaf K CommRingCat.{u+1}} (α : A₀ ⟶ A') (φ' : A' ⟶ B')
    (g : RingedToposMorphism (EtaleRing U) B')
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf A'))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B'))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage η.geometric).obj (EtaleRing P)
    let B := EtaleRing U
    ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
      {M N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (d : M ⟶ N),
    let G := (modulePullback B B' g).obj N
    let L := cotangentCochainComplexOfSheafMap α
    let _Ω := (sheafDifferentialPair α).1
    let _aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let gβ := ringedToposMorphismOfRingMap φ'
    let Fβ := Sheaf.modulePullback A' B' gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
    let R := Sheaf.moduleDirectImage gβ
    let _adj := Sheaf.modulePullbackDirectImageAdjunction A' B' gβ
    let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    let flatB := SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let _u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    let _Dg := Sheaf.ringedToposTotalLeftPullback A' B' gβ
    let _κ := Sheaf.ringedToposPullbackCochainComparison A' B' gβ
    (DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj G) → Prop := by
  intro hP hU η A B a M N rU d G L Ω aug gβ Fβ
  let : Fβ.Additive := (modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
  intro R adj X flatB flatC u₀ Dg κ e
  exact ∀ t : Ω ⟶ R.obj G,
      Dg.map (DerivedCategory.Q.map aug) ≫ derivedSingleCochainComparison Fβ Dg κ 0 Ω ≫
          (DerivedCategory.singleFunctor _ 0).map ((adj.homEquiv Ω G).symm t) =
        κ.app L ≫ e.hom ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app G →
    let w (Z : D) (x : A'.obj.obj (op Z)) : G.val.obj (op Z) :=
      (u₀.hom.app G).hom.app (op Z) (t.val.app (op Z) ((sheafDifferentialPair α).2.d x))
    (∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let p := (exists_chartPullbackPoint i W).choose
      ∀ (Z : D)
      (q : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj Y))).obj.obj (op Z)),
      w Z (cotangentPulledBackRingSections g.geometric a q
        (cotangentPulledBackRingSections η.geometric (𝟙 A) p
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))))) =
        modulePullbackPointValue g N q ((d.val.app (op Y)).hom
          (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
            (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))))
/-- Construct both normalized endpoints on the new site from
the closed chart comparison and the ordinary section calculation. -/
theorem chartConormalComparison_of_sections {U P : Scheme.{u}} (i : U ⟶ P)
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A₀ A' B' : Sheaf K CommRingCat.{u+1}} (α : A₀ ⟶ A') (φ' : A' ⟶ B')
    (g : RingedToposMorphism (EtaleRing U) B')
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf A'))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B'))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage η.geometric).obj (EtaleRing P)
    let B := EtaleRing U
    let EU := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := EU)
    let φ := η.structureMap
    ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
      {M N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (d : M ⟶ N)
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso (ringedToposCotangentMap φ φ' g a comm)]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (closed : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor EU 0).obj M)⟦(1 : ℤ)⟧),
    isChartConormalEnd i I M rU closed → Sheaf.IsLocallySurjective φ' →
    let cU := (τ.truncGE (-1)).mapIso
      (@schemeCotangentPresentationIso U P i I loc) ≪≫ closed
    let G := (modulePullback B B' g).obj N
    let L := cotangentCochainComplexOfSheafMap α
    let gβ := ringedToposMorphismOfRingMap φ'
    let Fβ := Sheaf.modulePullback A' B' gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
    let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    ∀ e : DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj G,
    ChartConormalSectionTest i α φ' g a rU d e →
    ∃ (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (k : cotangentKernelInQuotientRing φ' ≅ (modulePullback B B' g).obj M)
      (b : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
        ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧),
      DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app G = e.hom ∧
      isCotangentConormalTruncation φ' b ∧
      ringedToposCotangentMap φ φ' g a comm ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ b.hom ≫
        ((DerivedCategory.singleFunctor _ 0).map k.hom)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
          ((modulePullback B B' g).obj M) =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap cU) ≫
        ringedToposSinglePullbackComparison g (-1) M ∧
      ∃ c, isRingedConormalCochainComparison α φ' ((modulePullback B B' g).map d) k p c := by
  intro hP hU η A B EU τ φ a M N rU d comm hi I closed hc hs cU G L gβ Fβ
  let : Fβ.Additive := (modulePullback_preserves_kflat_and_quasi_iso A' B' gβ).choose
  intro X e test
  obtain ⟨rP, b, l, m, z, hr, hb, hl, hm, hz, hcl⟩ :=
    (isChartConormalEnd_iff i I M rU closed).mp hc
  obtain ⟨l', hl'⟩ := exists_chartConormalModuleIso i b
  have eq := isChartConormalModuleMap.unique i b l l'.hom hl hl'
  subst l
  have hU' : cU.hom = z.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m.hom)⟦(1 : ℤ)⟧' := by
    change (τ.truncGE (-1)).map (@schemeCotangentPresentationIso U P i I loc).hom ≫ closed.hom = _
    rw [hcl, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  obtain ⟨b', k, hb', hk, hbc⟩ := exists_normalizedClosedEndpoint φ φ' g a comm hz hs m cU hU'
  with_reducible have h := exists_conormalComparison_of_augmentation α φ' (G := G) e
  obtain ⟨p, t, f, hp, ht, hf, hcmp⟩ := h
  with_reducible refine ⟨p, k, b', hp, hb', ?_, hcmp ((modulePullback B B' g).map d) k hb' ?_⟩
  · exact hbc
  unfold ChartConormalSectionTest at test
  let R := moduleDirectImage gβ
  let flatB := SheafOfModules.toSheaf (ringCatSheaf A') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
  let flatC := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
  let v : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
  let w (Z : D) (x : A'.obj.obj (op Z)) : G.val.obj (op Z) :=
    (v.hom.app G).hom.app (op Z) (t.val.app (op Z) ((sheafDifferentialPair α).2.d x))
  with_reducible have htest := test t ht
  with_reducible refine chartConormalProjection_ext i φ' g rP b hr hb l' hl' a comm m k hk f w hf rU hm d ?_
  with_reducible exact htest
end HodgeAtoms.Stack
