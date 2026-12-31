module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.derived
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

/-- Naturality in the source of an adjoint map built from two natural isomorphisms. -/
private theorem homEquiv_precomp_of_isos {𝒟 𝒟' 𝒜 ℬ : Type*} [Category 𝒟] [Category 𝒟'] [Category 𝒜]
    [Category ℬ] {H : 𝒟 ⥤ 𝒜} {H' : 𝒟' ⥤ ℬ} {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} (adj : F ⊣ G)
    {E LF : 𝒟 ⥤ 𝒟'} (κ : E ⋙ H' ≅ H ⋙ F) (ℓ : E ≅ LF) {K K' : 𝒟} {L : 𝒟'} (ν : K ⟶ K')
    (μ : LF.obj K' ⟶ L) (i : H'.obj (LF.obj K) ≅ F.obj (H.obj K))
    (i' : H'.obj (LF.obj K') ≅ F.obj (H.obj K'))
    (hi : i.inv = κ.inv.app K ≫ H'.map (ℓ.hom.app K))
    (hi' : i'.inv = κ.inv.app K' ≫ H'.map (ℓ.hom.app K')) :
    adj.homEquiv _ _ (i.inv ≫ H'.map (LF.map ν ≫ μ)) =
      H.map ν ≫ adj.homEquiv _ _ (i'.inv ≫ H'.map μ) := by
  rw [← Adjunction.homEquiv_naturality_left, hi, hi']
  congr 1
  have h1 : F.map (H.map ν) ≫ κ.inv.app K' = κ.inv.app K ≫ H'.map (E.map ν) := κ.inv.naturality ν
  have h2 : E.map ν ≫ ℓ.hom.app K' = ℓ.hom.app K ≫ LF.map ν := ℓ.hom.naturality ν
  rw [Category.assoc, Category.assoc, ← Category.assoc (F.map _), h1, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc (E.map ν), h2,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem leftPullbackMate_precomp
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R₁ : Sheaf J1 CommRingCat.{u + 1}) (R₂ : Sheaf J2 CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R₁ R₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    [hL : PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ φ)]
    [hC : PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ φ)]
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₂))}
    (ν : K ⟶ K') (μ : (Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).obj K' ⟶ L) :
    leftPullbackMate R₁ R₂ φ K L ((Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).map ν ≫ μ) =
      (H₀).map ν ≫ leftPullbackMate R₁ R₂ φ K' L μ := by
  haveI hadd : (Sheaf.modulePullback R₁ R₂ φ).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ φ)
  haveI hder := (Classical.choose_spec (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₁ R₂ φ)).2
  obtain ⟨κ, hκ⟩ := homology_mapDerivedCategory (Sheaf.modulePullback R₁ R₂ φ) (0 : ℤ)
  obtain ⟨ℓ, hℓ, hθ⟩ := derivedPullback_homologyIso_inv R₁ R₂ φ κ hκ
  have e₁ : (leftPullbackHomologyIso R₁ R₂ φ K).inv = κ.inv.app K ≫ (H₀).map (ℓ.hom.app K) := by
    unfold leftPullbackHomologyIso
    exact hθ K
  have e₂ : (leftPullbackHomologyIso R₁ R₂ φ K').inv = κ.inv.app K' ≫ (H₀).map (ℓ.hom.app K') := by
    unfold leftPullbackHomologyIso
    exact hθ K'
  unfold leftPullbackMate
  with_reducible exact homEquiv_precomp_of_isos _ κ ℓ ν μ _ _ e₁ e₂

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem leftPullbackMate_postcomp
    {C1 : Type (u + 1)} [Category.{u + 1} C1] {J1 : GrothendieckTopology C1}
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {C2 : Type (u + 1)} [Category.{u + 1} C2] {J2 : GrothendieckTopology C2}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R₁ : Sheaf J1 CommRingCat.{u + 1}) (R₂ : Sheaf J2 CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R₁ R₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₁))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R₂))]
    [hL : PreservesFiniteLimits (Sheaf.modulePullback R₁ R₂ φ)]
    [hC : PreservesFiniteColimits (Sheaf.modulePullback R₁ R₂ φ)]
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₁))}
    {L L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R₂))}
    (μ : (Sheaf.ringedToposTotalLeftPullback R₁ R₂ φ).obj K ⟶ L) (ν' : L ⟶ L') :
    leftPullbackMate R₁ R₂ φ K L' (μ ≫ ν') =
      leftPullbackMate R₁ R₂ φ K L μ ≫ (Sheaf.moduleDirectImage φ).map ((H₀).map ν') := by
  unfold leftPullbackMate
  rw [Functor.map_comp, ← Category.assoc, Adjunction.homEquiv_naturality_right]


section Sections

variable {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The derived pullback along the induced morphism, on maps, is the total left derived pullback. -/
private theorem dmPullback_map_comp
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    (ν : K ⟶ K') (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K' ⟶ L) :
    ((dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).map ν ≫ μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L) = ((Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ν ≫ μ : (Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj K ⟶ L) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The mate of a precomposition, at the induced morphism. -/
private theorem inducedMate_precomp
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    (ν : K ⟶ K') (μ : (Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj K' ⟶ L) :
    leftPullbackMate (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L ((Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ν ≫ μ) = (H₀).map ν ≫ leftPullbackMate (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K' L μ :=
  leftPullbackMate_precomp (SmallRing X) (SmallRing Y) _ ν μ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem degreeZeroMate_precomp
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    (ν : K ⟶ K') (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K' ⟶ L) :
    degreeZeroMate r K L ((dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).map ν ≫ μ) = (H₀).map ν ≫ degreeZeroMate r K' L μ := by
  exact (degreeZeroMate_def r K L _).trans
    ((congrArg (fun m => leftPullbackMate (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L m) (dmPullback_map_comp r ν μ)).trans
      ((inducedMate_precomp r ν μ).trans
        (congrArg (fun m => (H₀).map ν ≫ m) (degreeZeroMate_def r K' L μ).symm)))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The mate of a postcomposition, at the induced morphism. -/
private theorem inducedMate_postcomp
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    (μ : (Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj K ⟶ L) (ν' : L ⟶ L') :
    leftPullbackMate (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L' (μ ≫ ν') = leftPullbackMate (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L μ ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ((H₀).map ν') :=
  leftPullbackMate_postcomp (SmallRing X) (SmallRing Y) _ μ ν'

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem degreeZeroMate_postcomp
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L) (ν' : L ⟶ L') :
    degreeZeroMate r K L' (μ ≫ ν') = degreeZeroMate r K L μ ≫
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ((H₀).map ν') := by
  exact (degreeZeroMate_def r K L' _).trans
    ((inducedMate_postcomp r μ ν').trans
      (congrArg (fun m => m ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ((H₀).map ν'))
        (degreeZeroMate_def r K L μ).symm))

end Sections

section Sections

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

variable {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem mateSection_precomp
    {P P' : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))} {Q : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))} (f : P ⟶ P')
    (m : P' ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj Q) (U : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op U)) :
    mateSection r (f ≫ m) U x =
      mateSection r m U (((Sheaf.moduleDirectImage (ε X)).map f).val.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) x) := by
  rw [mateSection_def, mateSection_def, Functor.map_comp, Functor.map_comp]
  rfl


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
private theorem mateSection_postcomp
    {P : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))} {Q Q' : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj Q) (g : Q ⟶ Q') (U : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op U)) :
    mateSection r (m ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map g) U x =
      ((Sheaf.moduleDirectImage (ε Y)).map g).val.app (op ((AsSmall.equiv : Y.Opens ≌ AsSmall.{u + 1} Y.Opens).functor.obj ((Opens.map r.base).obj U))) (mateSection r m U x) := by
  rw [mateSection_def, mateSection_def, Functor.map_comp, Functor.map_comp]
  exact congrArg (fun f => f.hom.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) (((ε X).geometric.R.map
      ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) x))
    ((schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.inv.naturality
      ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map g))


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The degree-zero comparison maps of a flat morphism of schemes are natural in the derived map. -/
theorem naturality_of_sections
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    {K K' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))} {L L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))} {A A' : X.Modules} {B B' : Y.Modules}
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (a' : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A'.val ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K'))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (b' : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B'.val ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L'))
    (ν : K ⟶ K') (ν' : L ⟶ L') (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K' ⟶ L') (μ₀ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (hsq : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).map ν ≫ μ = μ₀ ≫ ν')
    (t : A ⟶ A') (t' : B ⟶ B')
    (ht : ∀ (W : X.Opens) (y : Γ(A, W)), a'.hom.app (op W) (ULift.up (t.app W y)) =
      ((Sheaf.moduleDirectImage (ε X)).map ((H₀).map ν)).val.app
        (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj W)) (a.hom.app (op W) (ULift.up y)))
    (ht' : ∀ (W : Y.Opens) (y : Γ(B, W)), b'.hom.app (op W) (ULift.up (t'.app W y)) =
      ((Sheaf.moduleDirectImage (ε Y)).map ((H₀).map ν')).val.app
        (op ((AsSmall.equiv : Y.Opens ≌ AsSmall.{u + 1} Y.Opens).functor.obj W)) (b.hom.app (op W) (ULift.up y)))
    (e : (Scheme.Modules.pullback r).obj A' ⟶ B') (e₀ : (Scheme.Modules.pullback r).obj A ⟶ B)
    (he : ∀ (U : X.Opens) (x : A'.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        b'.inv.app (op ((Opens.map r.base).obj U)) (mateSection r (degreeZeroMate r K' L' μ) U (a'.hom.app (op U) (ULift.up x))))
    (he₀ : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e₀).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U)) (mateSection r (degreeZeroMate r K L μ₀) U (a.hom.app (op U) (ULift.up x)))) :
    (Scheme.Modules.pullback r).map t ≫ e = e₀ ≫ t' := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv A B').injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨U⟩ := U
  have hm : (H₀).map ν ≫ degreeZeroMate r K' L' μ = degreeZeroMate r K L μ₀ ≫
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).map ((H₀).map ν') :=
    (degreeZeroMate_precomp r ν μ).symm.trans
      ((congrArg (fun m => degreeZeroMate r K L' m) hsq).trans (degreeZeroMate_postcomp r μ₀ ν'))
  have h1 := (he U (t.app U x)).trans (congrArg (b'.inv.app (op ((Opens.map r.base).obj U)))
    ((congrArg (mateSection r (degreeZeroMate r K' L' μ) U) (ht U x)).trans
      ((mateSection_precomp r ((H₀).map ν) (degreeZeroMate r K' L' μ) U
          (a.hom.app (op U) (ULift.up x))).symm.trans
        ((congrArg (fun m => mateSection r m U (a.hom.app (op U) (ULift.up x))) hm).trans
          (mateSection_postcomp r (degreeZeroMate r K L μ₀) ((H₀).map ν') U
            (a.hom.app (op U) (ULift.up x)))))))
  have h2 := he₀ U x
  have hb : ∀ z, b.hom.app (op ((Opens.map r.base).obj U)) (b.inv.app (op ((Opens.map r.base).obj U)) z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, b.inv_hom_id,
      PresheafOfModules.id_app, ConcreteCategory.id_apply]
  have hb' : ∀ z, b'.inv.app (op ((Opens.map r.base).obj U)) (b'.hom.app (op ((Opens.map r.base).obj U)) z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, b'.hom_inv_id,
      PresheafOfModules.id_app, ConcreteCategory.id_apply]
  have h3 := (hb' _).symm.trans (congrArg (b'.inv.app (op ((Opens.map r.base).obj U)))
    ((ht' _ _).trans (congrArg _ ((congrArg (b.hom.app (op ((Opens.map r.base).obj U))) h2).trans (hb _)))))
  exact ULift.up_inj.mp (h1.trans h3.symm)

end Sections

end HodgeAtoms.Stack
