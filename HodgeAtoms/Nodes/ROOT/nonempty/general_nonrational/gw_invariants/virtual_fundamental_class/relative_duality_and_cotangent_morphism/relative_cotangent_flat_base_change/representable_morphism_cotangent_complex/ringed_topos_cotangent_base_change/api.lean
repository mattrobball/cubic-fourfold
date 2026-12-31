module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- Unfolding equation for `ringedToposCotangentMap`. -/
theorem ringedToposCotangentMap_def
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    ringedToposCotangentMap φ φ' g a comm = by
      let F := modulePullback B B' g
      let adj : F ⊣ moduleDirectImage g :=
        CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
      let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
      letI : F.Additive := H.choose
      let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
      let s := cotangentSimplicialModuleOfSheafMap.{w} φ
      let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
      let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
      let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
      let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
      let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
      let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map m
      let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
      let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B))
        (ComplexShape.up ℤ)
      letI : G.HasLeftDerivedFunctor W := H.choose_spec.2
      let K := cotangentCochainComplexOfSheafMap.{w} φ
      let K₀ := (HomotopyCategory.quotient _ _).obj K
      let K₁ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
      exact (ringedToposTotalLeftPullback B B' g).map
          ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
        (G.totalLeftDerivedCounit DerivedCategory.Qh W).app K₀ ≫
        (DerivedCategory.quotientCompQhIso _).hom.app K₁ ≫ DerivedCategory.Q.map n := by
  rfl

/-- Unfolding equation for `ringedToposCotangentBaseChange`. -/
theorem ringedToposCotangentBaseChange_def
    {C D C' D' : Type w}
    [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))] :
    ringedToposCotangentBaseChange f f' h g e =
      let base := RingedToposMorphism.squareBaseRingMap f f' h g e
      ringedToposCotangentMap f.structureMap f'.structureMap g base.1 base.2 := by
  rfl

end HodgeAtoms.Stack
