module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.derived_square_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api

public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- A composite around a square, followed by the composite back, is the identity. -/
theorem square_around_and_back {𝒞 : Type*} [Category* 𝒞] {X₁ X₂ X₃ X₄ X₅ : 𝒞} (p : X₂ ≅ X₁)
    (t : X₃ ≅ X₂) (q : X₃ ≅ X₄) {m : X₄ ⟶ X₅} {m' : X₅ ⟶ X₄} (hm : m ≫ m' = 𝟙 _) :
    ((p.inv ≫ t.inv ≫ q.hom) ≫ m) ≫ m' ≫ q.inv ≫ t.hom ≫ p.hom = 𝟙 _ := by
  simp only [Category.assoc]
  rw [reassoc_of% hm, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The restriction isomorphism of a two-term complex, followed by the inverse of the comparison of
the derived pullback with an exact restriction functor and by the comparison with the termwise
pullback, is a map of complexes. -/
theorem derivedTwoTermRestriction_exactIso_cochain
    [(modulePullback R S f).Additive]
    (sE : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [sE.Additive] [PreservesFiniteLimits sE] [PreservesFiniteColimits sE]
    (bE : modulePullback R S f ≅ sE) (n : ℤ) {a : Arrow (SheafOfModules.{w} (ringCatSheaf R))}
    {a' : Arrow (SheafOfModules.{w} (ringCatSheaf S))} (β : a' ≅ sE.mapArrow.obj a) :
    ((derivedTwoTermRestrictionIso sE n β).hom ≫
        (totalLeftPullback_exactIso R S f sE bE).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
      (ringedToposPullbackCochainComparison R S f).app ((cochainDoubleFunctor _ n).obj a) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex bE (ComplexShape.up ℤ)).app
            ((cochainDoubleFunctor _ n).obj a)).hom =
      DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β.hom ≫
        (cochainDoubleFunctorMapComplexIso sE n).hom.app a) := by
  have h := totalLeftPullback_exactIso_app_Q R S f sE bE ((cochainDoubleFunctor _ n).obj a)
  rw [derivedTwoTermRestrictionIso_hom_eq]
  refine (congrArg (fun q => _ ≫ q) h.symm).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  first
    | exact (congrArg (CategoryStruct.comp (DerivedCategory.Q.map _))
        (Iso.inv_hom_id_app _ _)).trans (Category.comp_id _)
    | (rw [Iso.inv_hom_id_app]; exact Category.comp_id _)
    | (erw [Iso.inv_hom_id_app]; exact Category.comp_id _)

/-- The derived pullback of a two-term complex commutes with restriction. Around a square of ringed
topoi, with arrows of modules at the four corners and maps between them which commute with the
comparison of the two composite pullbacks, the comparison of the derived pullback of the two-term
complex at one corner with the two-term complex at the next is compatible with restriction. -/
theorem ringedSquare_twoTerm_derivedPullback
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (sE : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [sE.Additive] [PreservesFiniteLimits sE] [PreservesFiniteColimits sE]
    (bE : modulePullback R S f ≅ sE) (n : ℤ) {a : Arrow (SheafOfModules.{w} (ringCatSheaf R))}
    {a' : Arrow (SheafOfModules.{w} (ringCatSheaf S))}
    {b : Arrow (SheafOfModules.{w} (ringCatSheaf R'))}
    {b' : Arrow (SheafOfModules.{w} (ringCatSheaf S'))} (β : a' ≅ sE.mapArrow.obj a)
    (c : (modulePullback R R' h).mapArrow.obj a ⟶ b)
    (c' : (modulePullback S S' g).mapArrow.obj a' ⟶ b')
    (βF : b' ⟶ (modulePullback R' S' f').mapArrow.obj b)
    (hl : (modulePullback S S' g).map β.hom.left ≫
        ((modulePullback S S' g).map (bE.inv.app a.left) ≫
          (modulePullbackCompIso f g).inv.app a.left ≫ (modulePullbackTwoIso e).hom.app a.left ≫
            (modulePullbackCompIso h f').hom.app a.left) ≫
        (modulePullback R' S' f').map c.left = c'.left ≫ βF.left)
    (hr : (modulePullback S S' g).map β.hom.right ≫
        ((modulePullback S S' g).map (bE.inv.app a.right) ≫
          (modulePullbackCompIso f g).inv.app a.right ≫ (modulePullbackTwoIso e).hom.app a.right ≫
            (modulePullbackCompIso h f').hom.app a.right) ≫
        (modulePullback R' S' f').map c.right = c'.right ≫ βF.right) :
    (ringedToposTotalLeftPullback S S' g).map ((derivedTwoTermRestrictionIso sE n β).hom ≫
          (totalLeftPullback_exactIso R S f sE bE).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
          (ringedToposTotalLeftPullback R' S' f').map
              ((ringedToposPullbackCochainComparison R R' h).app ((cochainDoubleFunctor _ n).obj a) ≫
                DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso _ n).inv.app a ≫
                  (cochainDoubleFunctor _ n).map c)) ≫
            (ringedToposPullbackCochainComparison R' S' f').app ((cochainDoubleFunctor _ n).obj b) =
      (ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
        DerivedCategory.Q.map (((cochainDoubleFunctorMapComplexIso _ n).inv.app a' ≫
            (cochainDoubleFunctor _ n).map c') ≫ (cochainDoubleFunctor _ n).map βF ≫
              (cochainDoubleFunctorMapComplexIso _ n).hom.app b) := by
  let τ : sE ⋙ modulePullback S S' g ⟶ modulePullback R R' h ⋙ modulePullback R' S' f' :=
    Functor.whiskerRight bE.inv _ ≫ (modulePullbackCompIso f g).inv ≫
      (modulePullbackTwoIso e).hom ≫ (modulePullbackCompIso h f').hom
  refine (ringedToposDerivedPullbackSquareIso_inv_cochain f f' h g e _ _ _ _
    ((NatIso.mapHomologicalComplex bE (ComplexShape.up ℤ)).app ((cochainDoubleFunctor _ n).obj a))
    _ _ (derivedTwoTermRestriction_exactIso_cochain f sE bE n β) _
    ((mapCochainSquare τ).app ((cochainDoubleFunctor _ n).obj a) ≫
      ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso _ n).inv.app a ≫ (cochainDoubleFunctor _ n).map c))
    ?_).trans ?_
  · have key : ((mapCochainSquare ((modulePullbackCompIso h f').symm ≪≫
        (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
          modulePullbackCompIso f g).hom).app ((cochainDoubleFunctor _ n).obj a) ≫
        ((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatIso.mapHomologicalComplex bE (ComplexShape.up ℤ)).app
            ((cochainDoubleFunctor _ n).obj a)).hom) ≫
        (mapCochainSquare τ).app ((cochainDoubleFunctor _ n).obj a) = 𝟙 _ := by
      refine HomologicalComplex.hom_ext _ _ fun i => ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, mapCochainSquare_app_f,
        mapCochainSquare_app_f]
      exact square_around_and_back ((modulePullbackCompIso h f').app _)
        ((modulePullbackTwoIso e).app _) ((modulePullbackCompIso f g).app _)
        (((modulePullback S S' g).map_comp _ _).symm.trans
          ((congrArg (modulePullback S S' g).map (bE.hom_inv_id_app _)).trans
            ((modulePullback S S' g).map_id _)))
    exact (Category.id_comp _).symm.trans ((congrArg (fun q => q ≫ _) key.symm).trans
      (Category.assoc _ _ _))
  · exact congrArg (fun q => _ ≫ DerivedCategory.Q.map q)
      (cochainDouble_square τ n β.hom c c' βF hl hr)

end HodgeAtoms.Stack
