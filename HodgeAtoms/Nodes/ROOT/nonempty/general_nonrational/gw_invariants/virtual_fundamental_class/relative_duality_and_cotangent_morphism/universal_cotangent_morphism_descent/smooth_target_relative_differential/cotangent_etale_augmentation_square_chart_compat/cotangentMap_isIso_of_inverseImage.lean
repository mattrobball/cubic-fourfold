module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackModulesOfIsoStructureMap
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposInverseImageExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.CategoryTheory.Adjunction.UniversalArrowTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image of both rings carries the cotangent complex to that
of the inverse-image algebra via the canonical cotangent map. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.0.HodgeAtoms.Stack.cotangentMap_isIso_of_inverseImage"]
theorem cotangentMap_isIso_of_inverseImage
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (t : A' ⟶ B') (g : RingedToposMorphism B B')
    (b : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map s ≫ g.structureMap = b ≫ t)
    [IsIso g.structureMap] [IsIso b]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    IsIso (ringedToposCotangentMap s t g b comm) := by
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B B' g
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let k := (ringedToposCotangentSimplicialMap_exists s t g b comm).choose
  let P := cotangentSimplicialModuleOfSheafMap.{w} s
  let Q := cotangentSimplicialModuleOfSheafMap.{w} t
  let l : P ⋙ F ⟶ Q := (adj.whiskerRight _).homEquiv P Q |>.symm k
  have hlim : CategoryTheory.Limits.PreservesFiniteLimits F := by
    obtain ⟨f, _, _, hf, ⟨e⟩⟩ := modulePullback_iso_stacksPullback B B' g
    let hFSharp : IsIso f.fSharpInverseImage := hf inferInstance
    let hRestrict : CategoryTheory.Limits.PreservesFiniteLimits
        (SheafOfModules.restrictScalars (asIso f.fSharpInverseImage).inv) := by
      change CategoryTheory.Limits.PreservesFiniteLimits
        (Stacks.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
          (asIso f.fSharpInverseImage)).functor
      infer_instance
    let hExt : CategoryTheory.Limits.PreservesFiniteLimits
        (Stacks.Sheaves.RingedToposModules.extendScalarsFSharp f) :=
      CategoryTheory.Limits.preservesFiniteLimits_of_natIso
        (f.extendScalarsFSharpIsoRestrictScalarsOfIsIso).symm
    let hInv : CategoryTheory.Limits.PreservesFiniteLimits
        (Stacks.Sheaves.RingedToposModules.inverseImageModules f.toToposHom (ringCatSheaf B)) :=
      Stacks.Sheaves.RingedToposModules.inverseImageModules_preservesFiniteLimits
        f.toToposHom (ringCatSheaf B)
    have h : CategoryTheory.Limits.PreservesFiniteLimits f.pullbackModules := by
      change CategoryTheory.Limits.PreservesFiniteLimits
        (Stacks.Sheaves.RingedToposModules.inverseImageModules f.toToposHom (ringCatSheaf B) ⋙
          Stacks.Sheaves.RingedToposModules.extendScalarsFSharp f)
      exact @CategoryTheory.Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hInv hExt
    let hPull : CategoryTheory.Limits.PreservesFiniteLimits f.pullbackModules := h
    exact @CategoryTheory.Limits.preservesFiniteLimits_of_natIso _ _ _ _ _ _ e.symm hPull
  have hcolim : CategoryTheory.Limits.PreservesFiniteColimits F := by
    let hLeftAdj : F.IsLeftAdjoint := adj.isLeftAdjoint
    infer_instance
  have hl : IsIso l := by
    -- Test the transpose against every target module, degree by degree.
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ l ?_
    intro Δ
    obtain ⟨⟨n⟩⟩ := Δ
    let i := op (SimplexCategory.mk n)
    let R := moduleDirectImage g
    let u : P.obj i ⟶ R.obj (Q.obj i) := k.app i
    change IsIso ((adj.homEquiv (P.obj i) (Q.obj i)).symm u)
    apply Stacks.CategoryTheory.Adjunction.isIso_homEquiv_symm_of_bijective adj u
    intro M
    let H := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    obtain ⟨v, e, he, hv⟩ := cotangentVariableTransport g.geometric s t b g.structureMap n (H.obj M)
    obtain ⟨c, hc⟩ := cotangentVariableDifferentials s n (R.obj M)
    obtain ⟨d, hd⟩ := cotangentVariableDifferentials t n M
    let E : (Q.obj i ⟶ M) ≃ (P.obj i ⟶ R.obj M) := (d.trans e).trans c.symm
    have hu : (fun f : Q.obj i ⟶ M => u ≫ R.map f) = E := by
      funext f
      apply c.injective
      refine Eq.trans ?_ (c.apply_symm_apply (e (d f))).symm
      apply NatTrans.ext
      funext W
      obtain ⟨V⟩ := W
      apply ConcreteCategory.hom_ext
      intro x
      refine (hc (u ≫ R.map f) V x).trans ?_
      apply evaluateDirectImageSection_ext g.geometric (F := H.obj M) (V := V)
      intro U p
      let z := cotangentSheafGenerator s n V (MvPolynomial.X x)
      refine (evaluateDirectImageSection_map g.geometric (H.map f) p
        (u.val.app (op V) z)).trans ?_
      refine Eq.trans ?_ (he (d f) V U p x).symm
      refine Eq.trans ?_ (hd f U (v V U p x)).symm
      have hk := (ringedToposCotangentSimplicialMap_exists s t g b comm).choose_spec.1
        n V U p (MvPolynomial.X x)
      exact congrArg (fun y => f.val.app (op U) y) (hk.trans
        (congrArg (cotangentSheafGenerator t n U) (hv V U p x)))
    rw [hu]
    exact E.bijective
  have hc : IsIso ((ringedToposPullbackCochainComparison B B' g).app
      (cotangentCochainComplexOfSheafMap.{w} s)) :=
    relativeCechPullbackSingleComparisonIso B B' g hlim hcolim _
  let K₀ := cotangentCochainComplexOfSheafMap.{w} s
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B))
    (ComplexShape.up ℤ)
  let hDerived : G.HasLeftDerivedFunctor W :=
    (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose_spec.2
  let x := (ringedToposTotalLeftPullback B B' g).map
    ((DerivedCategory.quotientCompQhIso _).inv.app K₀)
  let y := (G.totalLeftDerivedCounit DerivedCategory.Qh W).app
    ((HomotopyCategory.quotient _ _).obj K₀)
  let z := DerivedCategory.Qh.map
    ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₀) ≫
      (DerivedCategory.quotientCompQhIso _).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀)
  have hxyz : IsIso (x ≫ y ≫ z) := by
    change IsIso ((ringedToposPullbackCochainComparison B B' g).app K₀) at hc
    rw [ringedToposPullbackCochainComparison_app] at hc
    exact hc
  have hx : IsIso x := by dsimp [x]; infer_instance
  have hz : IsIso z := by dsimp [z]; infer_instance
  have hyz : IsIso (y ≫ z) := IsIso.of_isIso_comp_left x _
  have hy : IsIso y := IsIso.of_isIso_comp_right y z
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj P
  let m := (E.app P).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  let em := (E.app P) ≪≫ (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (asIso l)
  let en := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat) ≪≫
    (ComplexShape.embeddingDownNat.extendFunctor _).mapIso em
  have hn : IsIso n := by
    change IsIso en.hom
    exact en.isIso_hom
  rw [ringedToposCotangentMap_def]
  dsimp only
  infer_instance

end HodgeAtoms.Stack
