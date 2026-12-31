module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.cochain
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The derived exchange agrees with the single isomorphism of composite termwise functors. -/
theorem coneSpecialization_squareCochain
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S S' g).map ((ringedToposPullbackCochainComparison R S f).app X) ≫
        (ringedToposPullbackCochainComparison S S' g).app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      ((ringedToposTotalLeftPullback R' S' f').map
          ((ringedToposPullbackCochainComparison R R' h).app X) ≫
        (ringedToposPullbackCochainComparison R' S' f').app
          (((modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso σ (ComplexShape.up ℤ)).hom.app X) := by
  intro σ
  have eq := ringedToposDerivedPullbackSquareIso_cochain f f' h g e X
  refine eq.trans ?_
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 2
end HodgeAtoms.Stack
