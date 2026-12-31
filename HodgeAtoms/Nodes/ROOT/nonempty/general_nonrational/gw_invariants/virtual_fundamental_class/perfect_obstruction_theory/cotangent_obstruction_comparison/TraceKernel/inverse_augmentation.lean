module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.invertible_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_map_homology_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image differential isomorphism is compatible with both
cotangent augmentation and the differential of every pulled section. -/
theorem traceKernel_inverse_augmentation
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} {A' B' : Sheaf K CommRingCat.{u+1}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso a] [IsIso g.structureMap]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B'))] :
    let Ω := (sheafDifferentialPair φ).1
    let N := (sheafDifferentialPair φ').1
    ∃ η : (modulePullback B B' g).obj Ω ≅ N,
      (ringedToposTotalLeftPullback B B' g).map
          (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
        ringedToposSinglePullbackComparison g 0 Ω ≫
        (DerivedCategory.singleFunctor _ 0).map η.hom =
      ringedToposCotangentMap φ φ' g a comm ≫
        DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ').choose ∧
      ∀ (V : C) (U : D)
        (t : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
        (x : B.obj.obj (op V)),
        (η.hom.val.app (op U)).hom
            (modulePullbackPointValue g Ω t ((sheafDifferentialPair φ).2.d x)) =
          (sheafDifferentialPair φ').2.d (cotangentPulledBackRingSections g.geometric g.structureMap t x) := by
  intro Ω N
  let adj := modulePullbackDirectImageAdjunction B B' g
  let d := (exists_ringedToposCotangentDifferential φ φ' g a comm).choose
  have hd := (exists_ringedToposCotangentDifferential φ φ' g a comm).choose_spec
  let k := (adj.homEquiv Ω N).symm d
  haveI : IsIso k := traceKernel_differential_iso_of_invertible_square φ φ' g a comm
  refine ⟨asIso k, ringedToposCotangentMap_augmentation_of_differential φ φ' g a comm d hd.1, ?_⟩
  intro V U t x
  have he : adj.homEquiv Ω N k = d := (adj.homEquiv Ω N).apply_symm_apply _
  dsimp only [adj] at he
  have hk := evaluateDirectImageSection_homEquiv g Ω N k t ((sheafDifferentialPair φ).2.d x)
  rw [he] at hk
  exact hk.symm.trans (hd.2 V U t x)

end HodgeAtoms.Stack
