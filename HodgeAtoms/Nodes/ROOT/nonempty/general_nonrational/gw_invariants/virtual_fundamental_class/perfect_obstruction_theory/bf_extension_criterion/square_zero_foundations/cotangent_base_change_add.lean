module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_homology_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingle_bijective

/-!
# Additivity of cotangent maps into a shifted sheaf

Squares of ringed topoi whose base ring maps are given, on the images of two sections, by `(S₁, S₂)`,
`(S₂, S₃)` and `(S₁, S₃)` have cotangent maps which add up after every map to a sheaf placed in degree `-1`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Let `K` have cohomology in degrees at most `-1`. If three maps out of `K` add up on cohomology in
degree `-1`, then they add up after every map to a sheaf placed in degree `-1`. -/
private theorem comp_add_comp_of_homology {M : Type (u + 2)} [Category.{u + 1} M] [Abelian M]
    [HasDerivedCategory.{u + 1} M] {K L : DerivedCategory M} (hK : K.IsLE (-1)) (N : M)
    (m₁ m₂ m₃ : K ⟶ L)
    (h : (DerivedCategory.homologyFunctor M (-1)).map m₁ +
        (DerivedCategory.homologyFunctor M (-1)).map m₂ =
      (DerivedCategory.homologyFunctor M (-1)).map m₃)
    (π : L ⟶ ((DerivedCategory.singleFunctor M 0).obj N)⟦(1 : ℤ)⟧) :
    m₁ ≫ π + m₂ ≫ π = m₃ ≫ π := by
  let eY : ((DerivedCategory.singleFunctor M 0).obj N)⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor M (-1)).obj N :=
    ((DerivedCategory.singleFunctors M).shiftIso 1 (-1) 0 (by simp)).app N
  refine (cancel_mono eY.hom).mp ((homologyToSingle_bijective K (-1) hK N).injective ?_)
  rw [← Preadditive.add_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_add, h]

variable {C D C' D' : Type (u + 1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K'.HasSheafCompose (forget CommRingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K' AddCommGrpCat.{u + 1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {R' : Sheaf J' CommRingCat.{u + 1}} {S' : Sheaf K' CommRingCat.{u + 1}}
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S'))]

/-- Let the structure map of `f` have sections `σ₁`, `σ₂` such that derivations along `σ₂` are determined
by their values on the image of `σ₁`. Consider three squares from `f'` to `f` over the same map `g`. If the
base ring maps agree, as maps of sheaves of sets, on the two sections as for the differences of three
points, then the cotangent maps add up after every map to a sheaf placed in degree `-1`. -/
@[blueprint "cotangent_base_change_add_of_sections"]
theorem ringedToposCotangentBaseChange_comp_add
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S') (g : RingedToposMorphism S S')
    (hK : (ringedToposCotangentComplex.{u + 1} f).IsLE (-1))
    (hf : Sheaf.IsLocallySurjective f.structureMap) (hf' : Sheaf.IsLocallySurjective f'.structureMap)
    (σ₁ σ₂ : S ⟶ (ringedInverseImage f.geometric).obj R)
    (hσ₁ : σ₁ ≫ f.structureMap = 𝟙 S) (hσ₂ : σ₂ ≫ f.structureMap = 𝟙 S)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf S))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose K (forget₂ CommRingCat RingCat)).map f.structureMap)).obj N).val) σ₂.hom),
        (∀ (X : Dᵒᵖ) (b : S.obj.obj X), D₁.d (σ₁.hom.app X b) = D₂.d (σ₁.hom.app X b)) →
          ∀ (X : Dᵒᵖ) (x : ((ringedInverseImage f.geometric).obj R).obj.obj X), D₁.d x = D₂.d x)
    (h₁₂ h₂₃ h₁₃ : RingedToposMorphism R R')
    (e₁₂ : RingedToposMorphism.Iso (f.comp g) (h₁₂.comp f'))
    (e₂₃ : RingedToposMorphism.Iso (f.comp g) (h₂₃.comp f'))
    (e₁₃ : RingedToposMorphism.Iso (f.comp g) (h₁₃.comp f'))
    (H₁ : (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₁ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₁₂ g e₁₂).1) =
        (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₁ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₁₃ g e₁₃).1))
    (H₂ : (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₂ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₁₂ g e₁₂).1) =
        (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₁ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₂₃ g e₂₃).1))
    (H₃ : (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₂ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₂₃ g e₂₃).1) =
        (sheafCompose K' (forget CommRingCat.{u + 1})).map
          ((ringedInverseImage g.geometric).map σ₂ ≫ (RingedToposMorphism.squareBaseRingMap f f' h₁₃ g e₁₃).1))
    (N : SheafOfModules.{u + 1} (ringCatSheaf S'))
    (π : ringedToposCotangentComplex.{u + 1} f' ⟶
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf S')) 0).obj N)⟦(1 : ℤ)⟧) :
    ringedToposCotangentBaseChange f f' h₁₂ g e₁₂ ≫ π +
        ringedToposCotangentBaseChange f f' h₂₃ g e₂₃ ≫ π =
      ringedToposCotangentBaseChange f f' h₁₃ g e₁₃ ≫ π := by
  obtain ⟨hF, -⟩ := derivedPullbackTopHomology_isIso g (ringedToposCotangentComplex.{u + 1} f) (-1) hK
  refine comp_add_comp_of_homology hF N _ _ _ ?_ π
  rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def,
    ringedToposCotangentBaseChange_def]
  have hff : (sheafCompose K' (forget CommRingCat.{u + 1})).Faithful := inferInstance
  exact ringedToposCotangentMap_homology_add f.structureMap f'.structureMap g hK σ₁ σ₂ hσ₁ hσ₂ hdet
    _ _ _ _ _ _ (RingedToposMorphism.squareBaseRingMap f f' h₁₂ g e₁₂).2
    (RingedToposMorphism.squareBaseRingMap f f' h₂₃ g e₂₃).2
    (RingedToposMorphism.squareBaseRingMap f f' h₁₃ g e₁₃).2
    (hff.map_injective H₁) (hff.map_injective H₂) rfl (hff.map_injective H₃) rfl rfl

end HodgeAtoms.Stack
