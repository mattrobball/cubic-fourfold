module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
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
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

/-- Evaluate a conormal projection on any one generator of an earlier
module, transported along the normalized change of site. -/
theorem conormalProjection_on_generator
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {M N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (m : cotangentKernelInQuotientRing φ ≅ M)
    (k : cotangentKernelInQuotientRing φ' ≅ (modulePullback B B' g).obj M)
    (hk : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (s : (cotangentKernelInSourceRing φ).val.obj (op V))
      (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      cotangentKernelSectionValue φ' s' =
          cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
        (k.hom.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
          modulePullbackPointValue g _ p ((m.hom.val.app (op V)).hom (cotangentKernelSectionClass φ s)))
    (f : cotangentKernelInQuotientRing φ' ⟶ (modulePullback B B' g).obj N)
    (w : ∀ U : D, A'.obj.obj (op U) → ((modulePullback B B' g).obj N).val.obj (op U))
    (hf : ∀ (U : D) (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      (f.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
        w U (cotangentKernelSectionValue φ' s'))
    {I : SheafOfModules.{u+1} (ringCatSheaf B)}
    (l : I ⟶ cotangentKernelInQuotientRing φ)
    {V : C} {U : D} (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
    (x : I.val.obj (op V))
    (s : (cotangentKernelInSourceRing φ).val.obj (op V))
    (hx : (l.val.app (op V)).hom x = cotangentKernelSectionClass φ s) :
    (((modulePullback B B' g).map (l ≫ m.hom) ≫ k.inv ≫ f).val.app (op U)).hom
        (modulePullbackPointValue g I p x) =
      w U (cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s)) := by
  have hz := congrArg (fun r => r (cotangentKernelSectionValue φ s))
    (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p)
  obtain ⟨s', hs⟩ := exists_kernelSection_of_eq_zero φ' _ (hz.trans
    ((congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p)
      (map_cotangentKernelSectionValue φ s)).trans (map_zero _)))
  have h₁ := (modulePullbackPointValue_naturality g (l ≫ m.hom) p x).trans
    ((congrArg (fun z => modulePullbackPointValue g M p ((m.hom.val.app (op V)).hom z)) hx).trans
      (hk V U p s s' hs).symm)
  have h₂ := congrArg (fun z => (z.val.app (op U)).hom (cotangentKernelSectionClass φ' s'))
    k.hom_inv_id
  exact (congrArg (f.val.app (op U)).hom
    ((congrArg (k.inv.val.app (op U)).hom h₁).trans h₂)).trans
      ((hf U s').trans (congrArg (w U) hs))

end HodgeAtoms.Stack
