module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_id_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.cell_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe u
attribute [local instance] _root_.Child1
local notation "Ringed" a:arg => SimplicialSpaceEtaleSite.ringedToposMorphism a
  (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- A lift over the identity on the source transports the absolute comparison
to the mate of a square on the new presentation. -/
theorem chartAbsolute_mate {X Z S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hS : IsAlgebraicStack S)
    {k : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (B : RelativeDmCotangentPresentation k) (A : RelativeDmCotangentPresentation f)
    (h : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (e : 𝟙 X.toSchPseudofunctor ≫ k ≅ f ≫ h)
    (Q : RelativeDmCotangentPresentationMap B A (𝟙 X.toSchPseudofunctor) h e)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    let idX := 𝟙 X.toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism k hZ hX
    let φ := Ringed (presentationCechMap hX hS A)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX (stackIdentity_isRepresentable X) A.source hX
    letI := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack A.source)
    ∃ (r : RingedToposMorphism (structureSheafCommRing Z.toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS A.base)))
      (δ : RingedToposMorphism.Iso (g.comp ε) (r.comp φ)),
      (dmCotangentPresentationIso hX hZ k B).hom ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app _ ≫
        (RelativeDmCotangentDescent hX hX hZ.isAlgebraicStack hS k f idX h e B A).val =
      ringedToposCotangentAugmentationMate.{u+1} g φ r ε δ := by
  intro idX g φ ε
  let := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack A.source)
  let := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack B.source)
  let idS := 𝟙 S.toSchPseudofunctor
  let idZ := 𝟙 Z.toSchPseudofunctor
  let hx := stackIdentity_isRepresentable X
  let hz := stackIdentity_isRepresentable Z
  let E := relativeCotangentAugmentation hX.isAlgebraicStack idX hx B.source hX
  let R := relativeCotangentAugmentation hZ.isAlgebraicStack idZ hz B.base hZ
  let F := Ringed (presentationCechMap hX hZ.isAlgebraicStack B)
  let p := Ringed (relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
    idX idX hx hx idX idX ((ρ_ idX) ≪≫ (λ_ idX).symm) B.source A.source Q.sourceMap Q.sourceComm)
  let q := Ringed (relativeCechSquareSourceMap hZ.isAlgebraicStack hS idZ idS hz
    (stackIdentity_isRepresentable S) h h ((ρ_ h) ≪≫ (λ_ h).symm) B.base A.base Q.baseMap Q.baseComm)
  let η := inducedEtaleRingedToposMorphism idX hX hX
  let σ := etaleRingedToposIdentityIso X hX
  let H := Q.totalSquares hX hX hZ.isAlgebraicStack hS
  let d : RingedToposMorphism.Iso (F.comp p) (q.comp φ) := H.1.choose_spec.choose
  let t : RingedToposMorphism.Iso (E.comp p) (η.comp ε) := H.2.choose_spec.choose_spec.choose
  obtain ⟨_, _, _, τ, _, _, hm⟩ :=
    (dmCotangentPresentationComparison_exists hX hZ k B).choose_spec
  let s := RingedToposMorphism.Iso.refl (R.comp q)
  obtain ⟨δ, hδ⟩ := ringedToposChartCellPastes_exists τ d
    (ringedToposIsoSymm (t.trans ((ringedToposCompWhiskerFirstIso σ ε).trans
      (RingedToposMorphism.leftUnitor ε)))) s
  refine ⟨R.comp q, δ, ?_⟩
  have he := ringedToposCotangentAugmentationMate_comp_idRefinement g F φ R E τ
    (R.comp q) ε δ η σ q p d t s hδ
  have hQ := (relativeDmCotangent_pasting hX hX hX hZ.isAlgebraicStack hS hS
    idX h idX idS e ((λ_ f) ≪≫ (ρ_ f).symm) B A A).2.2 Q
  have hc : (dmCotangentPresentationIso hX hZ k B).hom =
      ringedToposCotangentAugmentationMate.{u+1} g F R E τ := hm
  rw [hc, hQ, RelativeDmCotangentPresentationMap.cotangentMap_def, dmDerivedPullbackIdentityIso_eq (X := X) hX]
  dsimp only [RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, CategoryTheory.Functor.id_obj] at he ⊢
  exact he

end HodgeAtoms.Stack
