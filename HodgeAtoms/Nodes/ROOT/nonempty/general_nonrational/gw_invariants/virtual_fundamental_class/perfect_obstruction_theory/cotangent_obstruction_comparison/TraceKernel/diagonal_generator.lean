module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.diagonal_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  {P : Sheaf J CommRingCat.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- On a polynomial differential generator the derived difference is evaluated
by subtracting the two lifted sections in the square-zero extension. -/
theorem traceKernel_diagonal_generator
    (φ : A ⟶ B) (l r : B ⟶ P) (μ : P ⟶ B)
    (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    (i : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj P ⟶ A')
    (comm : (ringedInverseImage g.geometric).map μ ≫ g.structureMap = a ≫ i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (e : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅
      (cotangentCochainComplexOfSheafMap μ).homology (-1))
    (he : IsCotangentDiagonalHomologyComparison φ l r μ e)
    (hφ : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE 0)
    (hμ : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} μ)).IsLE (-1))
    (hs : Sheaf.IsLocallySurjective i) (hq : cotangentStructureKernelSquareZero i)
    (hi : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} i)).IsLE (-1))
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    let L := cotangentCochainComplexOfSheafMap.{u + 1} φ
    let N := cotangentCochainComplexOfSheafMap.{u + 1} μ
    let T := cotangentCochainComplexOfSheafMap.{u + 1} i
    let Q := cotangentKernelInQuotientRing.{u + 1} i
    let m := (cotangentSquareZeroKernel_existsUnique i hs hq).exists.choose
    let F := (DerivedCategory.homologyFunctorFactors _ 0).app L
    let G := (DerivedCategory.homologyFunctorFactors _ (-1)).app N
    let P₀ := derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj L) 0 hφ
    let P₁ := derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj N) (-1) hμ
    let h₀ := (derivedPullbackTopHomology_isIso g (DerivedCategory.Q.obj L) 0 hφ).choose
    let h₁ := (derivedPullbackTopHomology_isIso g (DerivedCategory.Q.obj N) (-1) hμ).choose
    let E := P₀ ≪≫ (modulePullback _ _ g).mapIso (F ≪≫ e ≪≫ G.symm) ≪≫ P₁.symm
    let δ := derivedCotangentDifferenceTransport _ _ h₀ h₁ E Q
      (ringedToposCotangentMap μ i g a comm ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj T) ≫
        (cotangentSquareZeroQuotientTruncation i hs hq).hom)
    let v := P₀.inv ≫ homologyToSingleAddEquiv _ 0 h₀ Q δ
    ∃ z : (L.cycles 0).val.obj (op V),
      (L.iCycles 0).val.app (op V) z =
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)) ∧
      (m.val.app (op U)).hom ((v.val.app (op U)).hom (modulePullbackPointValue g _ p
        ((F.inv.val.app (op V)).hom (((L.homologyπ 0).val.app (op V)).hom z)))) =
        cotangentPulledBackRingSections g.geometric a p (r.hom.app (op V) b) -
          cotangentPulledBackRingSections g.geometric a p (l.hom.app (op V) b) := by
  intro L N T Q m F G P₀ P₁ h₀ h₁ E δ v
  obtain ⟨z, hz, hv⟩ := affineObstruction_diagonal_value φ l r μ hl hr i g a comm e he hμ hs hq hi p b
  refine ⟨z, hz, ?_⟩
  let H := (DerivedCategory.homologyFunctorFactors _ (-1)).app T
  let θ := homologyToSingleAddEquiv (DerivedCategory.Q.obj T) (-1) hi Q
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj T) ≫
      (cotangentSquareZeroQuotientTruncation i hs hq).hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app Q)
  let c := P₁.inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap μ i g a comm) ≫ H.hom
  have hx : v = (modulePullback _ _ g).map (F ≪≫ e ≪≫ G.symm).hom ≫ c ≫ H.inv ≫ θ := by
    dsimp only [v, δ, E, c, θ]
    rw [derivedCotangentDifferenceTransport_def, AddEquiv.apply_symm_apply]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [homologyToSingleAddEquiv_comp hi]
  rw [hx]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  erw [modulePullbackPointValue_naturality g (F ≪≫ e ≪≫ G.symm).hom p]
  have heq : F.inv ≫ (F ≪≫ e ≪≫ G.symm).hom = e.hom ≫ G.inv := by simp
  have hval := congrArg (fun w => (w.val.app (op V)).hom (((L.homologyπ 0).val.app (op V)).hom z)) heq
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at hval
  erw [hval]
  exact hv

end HodgeAtoms.Stack
