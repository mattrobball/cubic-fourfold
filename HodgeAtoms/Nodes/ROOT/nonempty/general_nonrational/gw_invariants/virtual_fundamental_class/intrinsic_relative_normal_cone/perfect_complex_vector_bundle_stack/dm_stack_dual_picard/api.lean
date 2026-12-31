module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex.api
public section

universe w v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

namespace HodgeAtoms

/-- The big fppf derived-dual Picard stack is a stack for the big flat topology. -/
theorem dmStackDualPicard_isStack
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    (dmStackDualPicard F hF hStk site hDM v E).IsStack (FlatTopology(F, site)) := by
  unfold dmStackDualPicard
  exact Stack.picardStackOfDerivedComplex_isStack _ _


/-- The cochain representative of the big fppf derived dual of `E` used in
`dmStackDualPicard`, before forgetting to abelian sheaves. -/
noncomputable def dmStackDualPicardRep {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ :=
  let dual := (DmStackDualComplex F hF hStk site hDM v
    (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)
  let forgetModules := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
  cast (by congr 1)
    ((DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).objPreimage
      (forgetModules.mapDerivedCategory.obj dual))

/-- The degree-zero sheaf `C⁰` of the derived-dual representative. -/
noncomputable abbrev dmStackDualPicardA {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1} :=
  ((goodTruncationArrow _).obj (dmStackDualPicardRep F hF hStk site hDM v E)).left

/-- The degree-one sheaf `Z¹` of the derived-dual representative. -/
noncomputable abbrev dmStackDualPicardB {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1} :=
  ((goodTruncationArrow _).obj (dmStackDualPicardRep F hF hStk site hDM v E)).right

/-- The differential `δ : C⁰ ⟶ Z¹` of the derived-dual representative. -/
noncomputable abbrev dmStackDualPicardδ {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    dmStackDualPicardA F hF hStk site hDM v E ⟶
      dmStackDualPicardB F hF hStk site hDM v E :=
  ((goodTruncationArrow _).obj (dmStackDualPicardRep F hF hStk site hDM v E)).hom

/-- `dmStackDualPicard` is the Picard stack of its displayed representative. -/
theorem dmStackDualPicard_eq_picardStackOfComplex {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    dmStackDualPicard F hF hStk site hDM v E =
      picardStackOfComplex (FlatTopology(F, site))
        (dmStackDualPicardRep F hF hStk site hDM v E) := by
  unfold dmStackDualPicard Stack.picardStackOfDerivedComplex
  rfl

/-- The localization of the derived-dual representative is the derived
forgetful image of the derived dual. -/
theorem dmStackDualPicardRep_Q_obj_iso {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    Nonempty ((DerivedCategory.Q
        (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj
        (dmStackDualPicardRep F hF hStk site hDM v E) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))) := by
  unfold dmStackDualPicardRep
  exact ⟨CategoryTheory.Functor.objObjPreimageIso _ _⟩

/-- The kernel of the good-truncation arrow's differential is the degree-zero
homology sheaf. -/
theorem kernel_goodTruncationArrow_hom_iso_homology {A : Type*} [Category* A] [Abelian A]
    (K : CochainComplex A ℤ) :
    Nonempty (Limits.kernel (((goodTruncationArrow A).obj K).hom) ≅ K.homology 0) := by
  have hδ : ((goodTruncationArrow A).obj K).hom ≫ Limits.kernel.ι (K.d 1 2) =
      Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1) := by
    apply (cancel_epi (Limits.cokernel.π (K.d (-1) 0))).1
    simp [goodTruncationArrow]
  have hi0 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hk0 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  let e_hom : Limits.kernel (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1)
        (K.d_comp_d (-1) 0 1)) ⟶ Limits.kernel (((goodTruncationArrow A).obj K).hom) :=
    Limits.kernel.lift _ (Limits.kernel.ι
      (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1))) (by
      apply (cancel_mono (Limits.kernel.ι (K.d 1 2))).1
      erw [Category.assoc, hδ, Limits.kernel.condition, Limits.zero_comp]
      rfl)
  let e_inv : Limits.kernel (((goodTruncationArrow A).obj K).hom) ⟶
      Limits.kernel (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) :=
    Limits.kernel.lift _ (Limits.kernel.ι (((goodTruncationArrow A).obj K).hom)) (by
      erw [← hδ, ← Category.assoc]
      exact (congrArg (· ≫ Limits.kernel.ι (K.d 1 2))
        (Limits.kernel.condition _)).trans (Limits.zero_comp))
  have e_hom_inv : e_hom ≫ e_inv = 𝟙 _ := by
    apply (cancel_mono (Limits.kernel.ι
      (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)))).1
    simp only [e_hom, e_inv]
    erw [Category.assoc, Limits.kernel.lift_ι, Limits.kernel.lift_ι, Category.id_comp]
  have e_inv_hom : e_inv ≫ e_hom = 𝟙 _ := by
    apply (cancel_mono (Limits.kernel.ι (((goodTruncationArrow A).obj K).hom))).1
    simp only [e_hom, e_inv]
    erw [Category.assoc, Limits.kernel.lift_ι, Limits.kernel.lift_ι, Category.id_comp]
  exact ⟨⟨e_inv, e_hom, e_inv_hom, e_hom_inv⟩ ≪≫
    (CategoryTheory.ShortComplex.homologyIsoKernelDesc (K.sc' (-1) 0 1)).symm.trans
      (K.homologyIsoSc' (-1) 0 1 hi0 hk0).symm⟩

/-- Every fibre of the derived-dual Picard stack is a groupoid. -/
theorem dmStackDualPicard_isGroupoid
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (U : AsSmall.{1} F.CoGrothendieck) :
    IsGroupoid ((dmStackDualPicard F hF hStk site hDM v E).obj ⟨op U⟩) := by
  unfold dmStackDualPicard
  exact Stack.picardStackOfDerivedComplex_isGroupoid _ _ U

end HodgeAtoms
