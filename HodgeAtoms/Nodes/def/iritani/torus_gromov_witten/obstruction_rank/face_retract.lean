module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  
  {A B : Sheaf J CommRingCat.{u + 1}} {R : Sheaf K CommRingCat.{u + 1}}

/-- Pulling back a differential along a retraction evaluates the augmented
derivation on the corresponding ring section. The differential itself
need not be invertible. -/
theorem ringedRetraction_differential_on_section
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ⟶
      (sheafDifferentialPair p₂.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.val.app (op U)).hom (modulePullbackPointValue p (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₂.structureMap).2.d
          (cotangentPulledBackRingSections p.geometric p.structureMap x b))
    (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj N).val) r.hom)
    (j : (modulePullback R B d).obj (sheafDifferentialPair p₂.structureMap).1 ⟶ N)
    (hj : ∀ {V : D} {U : C}
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (j.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p₂.structureMap).2.d z)) =
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z)) :
    let Ω := (sheafDifferentialPair φ).1
    ∃ i : Ω ≅ (modulePullback R B d).obj ((modulePullback B R p).obj Ω),
      ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
        ((i.hom ≫ (modulePullback R B d).map E ≫ j).val.app X).hom
          ((sheafDifferentialPair φ).2.d b) =
          Der.d ((structureSheafSectionOfRingedRetraction p d e).1.hom.app X b) := by
  intro Ω
  let ρ := (modulePullbackCompIso p d).symm.app Ω ≪≫
    (modulePullbackTwoIso e).app Ω ≪≫ (modulePullbackIdIso B).app Ω
  refine ⟨ρ.symm, fun X b => ?_⟩
  let G := (modulePullback R B d).map E ≫ j
  let s := (structureSheafSectionOfRingedRetraction p d e).1
  let f₁ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom
      (fun X x => ((ρ.inv ≫ G).val.app X).hom ((sheafDifferentialPair φ).2.d x))
      (fun g x => ((PresheafOfModules.naturality_apply (ρ.inv ≫ G).val g _).symm.trans
        (congrArg _ ((sheafDifferentialPair φ).2.d_map g x).symm)))
  let f₂ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => Der.d (s.hom.app X x))
      (fun g x => (Der.d_map g (s.hom.app _ x)).symm.trans
        (congrArg _ (s.hom.naturality_apply g x).symm))
  have hf : f₁ = f₂ := by
    refine ringedRetraction_hom_ext_nestedPoints p d e f₁ f₂ fun V U X a a' b => ?_
    let z := cotangentPulledBackRingSections p.geometric p.structureMap a b
    let y := modulePullbackPointValue p Ω a ((sheafDifferentialPair φ).2.d b)
    let m := modulePullbackPointValue d ((modulePullback B R p).obj Ω) a' y
    let n : ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op X) :=
      (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm a))).hom.app (op X) a'
    let w := (e.toGeometricIso.alpha.hom.app
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X) n
    let dΩ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
        (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω :=
      Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => (sheafDifferentialPair φ).2.d x)
        (fun g x => ((sheafDifferentialPair φ).2.d_map g x).symm)
    have h1 := (ringedRetraction_modulePullback_pointValue p d e Ω a a'
      ((sheafDifferentialPair φ).2.d b)).trans
        (evaluateDirectImageSection_map (RingedToposMorphism.id B).geometric dΩ w b)
    have h2 : (ρ.inv.val.app (op X)).hom ((ρ.hom.val.app (op X)).hom m) = m :=
      congrArg (fun t : (modulePullback R B d).obj ((modulePullback B R p).obj Ω) ⟶
        (modulePullback R B d).obj ((modulePullback B R p).obj Ω) =>
          (t.val.app (op X)).hom m) ρ.hom_inv_id
    have h3 : (G.val.app (op X)).hom m =
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) a' z) := by
      refine (congrArg (j.val.app (op X)).hom (modulePullbackPointValue_naturality d E a' y)).trans ?_
      refine Eq.trans ?_ (hj a' z)
      exact congrArg (fun t => (j.val.app (op X)).hom (modulePullbackPointValue d _ a' t))
        (hE V U a b)
    have h4 := congrArg (fun t => Der.d t) (ringedRetraction_ringSection_pointValue p d e a a' b)
    refine (congrArg (fun t => (G.val.app (op X)).hom ((ρ.inv.val.app (op X)).hom t))
      h1.symm).trans ?_
    exact (congrArg (G.val.app (op X)).hom h2).trans (h3.trans h4.symm)
  exact congrArg (fun f => f.hom.app X b) hf

end HodgeAtoms.Stack
