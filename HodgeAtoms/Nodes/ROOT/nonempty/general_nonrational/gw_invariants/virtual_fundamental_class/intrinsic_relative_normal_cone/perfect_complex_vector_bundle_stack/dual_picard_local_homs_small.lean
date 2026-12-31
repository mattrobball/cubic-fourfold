module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import StacksFrontier.CategoryTheory.Sites.AbelianSheavesAbelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension_scalar_part
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleLiftOverPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_weak_sheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_locally_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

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


/-- The kernel of the sliced good-truncation differential is the kernel of the
differential of the sliced representative, for an exact functor. -/
private theorem kernel_map_goodTruncationArrowMapIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (G : A ⥤ B) [G.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G] (K : CochainComplex A ℤ) :
    Nonempty (Limits.kernel (G.map (((goodTruncationArrow A).obj K).hom)) ≅
      Limits.kernel (((goodTruncationArrow B).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom)) :=
  ⟨(CategoryTheory.Limits.ker (C := B)).mapIso (goodTruncationArrowMapIso G K)⟩


/-- The kernel of the descent of the first differential from the cokernel of the
previous differential is the kernel of the differential, when the previous term
vanishes. -/
private theorem kernel_desc_iso_of_isZero {A : Type*} [Category* A] [Abelian A]
    (K : CochainComplex A ℤ) (hz : Limits.IsZero (K.X (-1))) :
    Nonempty (Limits.kernel
        (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) ≅
        Limits.kernel (K.d 0 1)) := by
  have hd0 : K.d (-1) 0 = 0 := hz.eq_zero_of_src _
  have hπ : IsIso (Limits.cokernel.π (K.d (-1) 0)) := by rw [hd0]; infer_instance
  have hπinv : (asIso (Limits.cokernel.π (K.d (-1) 0))).inv ≫ K.d 0 1 =
      Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1) := by
    apply (cancel_epi (Limits.cokernel.π (K.d (-1) 0))).1
    erw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Limits.cokernel.π_desc]
  let φ2 : Limits.kernel
      (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) ⟶
      Limits.kernel (K.d 0 1) :=
    Limits.kernel.lift _ (Limits.kernel.ι _ ≫
      (asIso (Limits.cokernel.π (K.d (-1) 0))).inv) (by
      rw [Category.assoc, hπinv, Limits.kernel.condition])
  let ψ2 : Limits.kernel (K.d 0 1) ⟶ Limits.kernel
      (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)) :=
    Limits.kernel.lift _ (Limits.kernel.ι (K.d 0 1) ≫
      Limits.cokernel.π (K.d (-1) 0)) (by
      rw [Category.assoc, Limits.cokernel.π_desc, Limits.kernel.condition])
  refine ⟨⟨φ2, ψ2, ?_, ?_⟩⟩
  · apply (cancel_mono (Limits.kernel.ι
      (Limits.cokernel.desc (K.d (-1) 0) (K.d 0 1) (K.d_comp_d (-1) 0 1)))).1
    simp [φ2, ψ2]
  · apply (cancel_mono (Limits.kernel.ι (K.d 0 1))).1
    simp [φ2, ψ2]


/-- Every topology on a category in universe `1` has cofinal `1`-small covers,
given by all arrows. -/
private theorem hasCofinalSmallCovers_one {C : Type 1} [Category.{1} C]
    (J : GrothendieckTopology C) : J.HasCofinalSmallCovers.{1} :=
  ⟨fun X => ⟨Σ Y : C, (Y ⟶ X), fun i => i.1, fun i => i.2, fun R hR => by
    convert hR using 2
    ext Z g
    simp only [Sieve.mem_ofArrows_iff]
    constructor
    · rintro ⟨⟨⟨Y, f⟩, hRf⟩, k, rfl⟩
      exact R.downward_closed hRf k
    · intro hg
      exact ⟨⟨⟨Z, g⟩, hg⟩, 𝟙 Z, by simp⟩⟩⟩


/-- Homology commutes with an exact functor after forgetting a two-term model
vanishing below degree zero. -/
private theorem homology_forget_twoTerm {A' B : Type*} [Category* A'] [Category* B]
    [Abelian A'] [Abelian B] (F' : A' ⥤ B) [F'.Additive]
    [Limits.PreservesFiniteLimits F'] [Limits.PreservesFiniteColimits F']
    (C : CochainComplex A' ℤ) (hz : Limits.IsZero (C.X (-1))) :
    Nonempty ((((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology 0) ≅
      F'.obj (Limits.kernel (C.d 0 1))) := by
  have hi0 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hk0 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hkerC := kernel_desc_iso_of_isZero C hz
  have hsc : (C.sc' (-1) 0 1).map F' =
      ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).sc' (-1) 0 1 := rfl
  have h2 : (((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).sc' (-1) 0 1).homology ≅
      F'.obj (C.homology 0) := by
    rw [← hsc]
    exact (ShortComplex.mapHomologyIso (C.sc' (-1) 0 1) F').trans
      (F'.mapIso (C.homologyIsoSc' (-1) 0 1 hi0 hk0).symm)
  exact ⟨(((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homologyIsoSc'
      (-1) 0 1 hi0 hk0) ≪≫ h2 ≪≫
    F'.mapIso ((C.homologyIsoSc' (-1) 0 1 hi0 hk0) ≪≫
      (CategoryTheory.ShortComplex.homologyIsoKernelDesc (C.sc' (-1) 0 1)) ≪≫
      (Classical.choice hkerC))⟩

/-- Homology of mapped complexes agrees along an isomorphism of derived objects
induced by exact functors and a natural isomorphism between their composites. -/
private theorem homology_map_of_derived_iso {A B A' B' : Type*} [Category* A] [Category* B]
    [Category* A'] [Category* B'] [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
    [HasDerivedCategory B']
    (G : A ⥤ B) (F : A' ⥤ A) (G' : A' ⥤ B') (F' : B' ⥤ B)
    [G.Additive] [F.Additive] [G'.Additive] [F'.Additive]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G'] [Limits.PreservesFiniteColimits G']
    [Limits.PreservesFiniteLimits F'] [Limits.PreservesFiniteColimits F']
    (hτ : F ⋙ G ≅ G' ⋙ F') (K : CochainComplex A ℤ) (C : CochainComplex B' ℤ)
    (Dmod : DerivedCategory A')
    (hK : Nonempty ((DerivedCategory.Q (C := A)).obj K ≅ F.mapDerivedCategory.obj Dmod))
    (hiso : Nonempty (G'.mapDerivedCategory.obj Dmod ≅
      (DerivedCategory.Q (C := B')).obj C)) :
    Nonempty ((((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology 0) ≅
      (((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology 0)) := by
  obtain ⟨hK⟩ := hK
  obtain ⟨hiso⟩ := hiso
  have hτapp : ∀ X, IsIso (hτ.hom.mapDerivedCategory.app X) := by
    intro X
    rw [← CategoryTheory.NatIso.mapDerivedCategory_hom hτ]
    infer_instance
  have eD : (DerivedCategory.Q (C := B)).obj ((G.mapHomologicalComplex _).obj K) ≅
      (DerivedCategory.Q (C := B)).obj ((F'.mapHomologicalComplex _).obj C) :=
    calc (DerivedCategory.Q (C := B)).obj ((G.mapHomologicalComplex _).obj K) ≅
        G.mapDerivedCategory.obj ((DerivedCategory.Q (C := A)).obj K) :=
      ((Functor.mapDerivedCategoryFactors G).app K).symm
      _ ≅ G.mapDerivedCategory.obj (F.mapDerivedCategory.obj Dmod) :=
        G.mapDerivedCategory.mapIso hK
      _ ≅ (F ⋙ G).mapDerivedCategory.obj Dmod :=
        (Functor.mapDerivedCategoryCompIso F G).app Dmod
      _ ≅ (G' ⋙ F').mapDerivedCategory.obj Dmod :=
        asIso (hτ.hom.mapDerivedCategory.app Dmod)
      _ ≅ F'.mapDerivedCategory.obj (G'.mapDerivedCategory.obj Dmod) :=
        ((Functor.mapDerivedCategoryCompIso G' F').app Dmod).symm
      _ ≅ F'.mapDerivedCategory.obj ((DerivedCategory.Q (C := B')).obj C) :=
        F'.mapDerivedCategory.mapIso hiso
      _ ≅ (DerivedCategory.Q (C := B)).obj ((F'.mapHomologicalComplex _).obj C) :=
        (Functor.mapDerivedCategoryFactors F').app C
  exact ⟨((DerivedCategory.homologyFunctorFactors B 0).app _).symm ≪≫
    (DerivedCategory.homologyFunctor B 0).mapIso eD ≪≫
    (DerivedCategory.homologyFunctorFactors B 0).app _⟩

/-- Sections of a kernel sheaf of abelian groups are the subtype of killed sections. -/
private noncomputable def kernel_sections_equiv_ab {D : Type 1} [Category.{1} D]
    {KD : GrothendieckTopology D} (P Q : Sheaf KD AddCommGrpCat.{1}) (θ : P ⟶ Q) (Z : D) :
    (Limits.kernel θ).obj.obj (op Z) ≃
      {a : P.obj.obj (op Z) // θ.hom.app (op Z) a = 0} := by
  let e1 := (Stacks.AbelianSheaves.kernelObjIso θ).hom.app (op Z)
  let e2 := (Limits.PreservesKernel.iso ((CategoryTheory.evaluation _ _).obj (op Z)) θ.hom).hom
  let e3 := (AddCommGrpCat.kernelIsoKer (θ.hom.app (op Z))).hom
  haveI : IsIso (e1 ≫ e2 ≫ e3) := by infer_instance
  refine (Equiv.ofBijective ⇑(ConcreteCategory.hom (e1 ≫ e2 ≫ e3))
    (ConcreteCategory.bijective_of_isIso _)).trans ?_
  exact Equiv.subtypeEquivRight (p := fun a : P.obj.obj (op Z) =>
    a ∈ (θ.hom.app (op Z)).hom.ker) (q := fun a => θ.hom.app (op Z) a = 0)
    (fun a => Iff.rfl)


/-- Sections of a kernel of modules are the subtype of killed sections. -/
private noncomputable def kernel_sections_equiv_mod {D : Type 1} [Category.{1} D]
    {KD : GrothendieckTopology D} {R : Sheaf KD RingCat.{1}}
    (M N : SheafOfModules.{1} R) (θ : M ⟶ N) (Z : D) :
    (Limits.kernel θ).val.obj (op Z) ≃
      {s : M.val.obj (op Z) // θ.val.app (op Z) s = 0} := by
  let e1 := (Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).hom.app (op Z)
  let e2 := (Limits.PreservesKernel.iso (PresheafOfModules.evaluation R.obj (op Z)) θ.val).hom
  let e3 := (ModuleCat.kernelIsoKer (θ.val.app (op Z))).hom
  haveI : IsIso e1 := ⟨(Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).inv.app
    (op Z), by
      show (((Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).hom ≫
        (Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).inv).app (op Z)) =
        𝟙 (((SheafOfModules.forget R).obj (Limits.kernel θ)).obj (op Z))
      rw [Iso.hom_inv_id]
      rfl, by
      show (((Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).inv ≫
        (Limits.PreservesKernel.iso (SheafOfModules.forget R) θ).hom).app (op Z)) =
        𝟙 ((Limits.kernel ((SheafOfModules.forget R).map θ)).obj (op Z))
      rw [Iso.inv_hom_id]
      rfl⟩
  haveI : IsIso e2 := by infer_instance
  haveI : IsIso e3 := by infer_instance
  refine (Equiv.ofBijective ⇑(ConcreteCategory.hom (e1 ≫ e2 ≫ e3)) ?_).trans ?_
  · have h1 := ConcreteCategory.bijective_of_isIso e1
    have h2 := ConcreteCategory.bijective_of_isIso e2
    have h3 := ConcreteCategory.bijective_of_isIso e3
    refine ⟨fun a b h => h1.injective (h2.injective (h3.injective h)), fun b => ?_⟩
    obtain ⟨c, hc⟩ := h3.surjective b
    obtain ⟨d, hd⟩ := h2.surjective c
    obtain ⟨a, ha⟩ := h1.surjective d
    exact ⟨a, by
      show (ConcreteCategory.hom e3) ((ConcreteCategory.hom e2) ((ConcreteCategory.hom e1) a)) = b
      rw [ha, hd, hc]⟩
  exact Equiv.subtypeEquivRight (p := fun s : M.val.obj (op Z) =>
    s ∈ (θ.val.app (op Z)).hom.ker) (q := fun s => θ.val.app (op Z) s = 0)
    (fun s => Iff.rfl)


/-- Sections transport along an isomorphism of sheaves of abelian groups. -/
private noncomputable def sections_equiv_of_iso {D : Type 1} [Category.{1} D]
    {KD : GrothendieckTopology D} {P Q : Sheaf KD AddCommGrpCat.{1}} (e : P ≅ Q) (Z : D) :
    P.obj.obj (op Z) ≃ Q.obj.obj (op Z) :=
  Equiv.ofBijective ⇑(ConcreteCategory.hom (e.hom.hom.app (op Z)))
    (ConcreteCategory.bijective_of_isIso _)


/-- Sections of a realized quasi-coherent sheaf at the identity of the slice are
small in universe `0`. -/
private theorem small_sections_realization
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck)
    (M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left) :
    Small.{0} (((flatSlice_vectorModuleRealizationBundle F site Y).functor.obj M).val.obj
      (op (Over.mk (𝟙 Y)))) := by
  let GB := flatSlice_vectorModuleRealizationBundle F site Y
  let hcomp := (GB.comparison.hom.app M).app (op (Over.mk (𝟙 Y)))
  haveI : IsIso hcomp := ⟨(GB.comparison.inv.app M).app (op (Over.mk (𝟙 Y))), by
    have hM : GB.comparison.hom.app M ≫ GB.comparison.inv.app M = 𝟙 _ := by
      rw [← NatTrans.comp_app, Iso.hom_inv_id]
      rfl
    show (((GB.comparison.hom.app M) ≫ (GB.comparison.inv.app M)).app (op (Over.mk (𝟙 Y)))) = _
    rw [hM]
    rfl, by
    have hM : GB.comparison.inv.app M ≫ GB.comparison.hom.app M = 𝟙 _ := by
      rw [← NatTrans.comp_app, Iso.inv_hom_id]
      rfl
    show (((GB.comparison.inv.app M) ≫ (GB.comparison.hom.app M)).app (op (Over.mk (𝟙 Y)))) = _
    rw [hM]
    rfl⟩
  have eΓ : ((GB.functor.obj M).val).obj (op (Over.mk (𝟙 Y))) ≃
      ULift (↥(((Scheme.Modules.bigPresheaf M.obj).obj
        ((Over.post (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ⋙
          ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).iteratedSliceForward).op.obj
          (op (Over.mk (𝟙 Y))))))) :=
    Equiv.ofBijective ⇑(ConcreteCategory.hom hcomp)
      (ConcreteCategory.bijective_of_isIso _)
  exact small_of_surjective (f := (eΓ.trans Equiv.ulift).symm)
    (eΓ.trans Equiv.ulift).symm.surjective


/-- On a big-flat piece whose slice derived dual is represented by a two-term
complex of realizations of quasi-coherent sheaves, the degree-zero kernel
sections of the derived-dual representative are small in universe `0`. -/
@[blueprint "dual_picard_local_homs_small"]
theorem dualPicardLocalHoms_small
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (C : CochainComplex
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ)
    (hCz : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n))
    (hCreal : ∀ n : ℤ, n = 0 ∨ n = 1 →
      ∃ M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left,
        Nonempty (C.X n ≅
          ((flatSlice_vectorModuleRealizationBundle F site Y).functor).obj M)) :
    letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI : PreservesFiniteLimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
    letI : PreservesFiniteColimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
      { map_add := by intros; rfl }
    Nonempty ((SheafOfModules.overFunctor
        (ringCatSheaf (FlatRing(site))) Y).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      (DerivedCategory.Q
        (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))).obj C) →
    Small.{0} {a : (dmStackDualPicardA F hF hStk site hDM v E).obj.obj (op Y) //
      (dmStackDualPicardδ F hF hStk site hDM v E).hom.app (op Y) a = 0} := by
  intro hiso
  obtain ⟨hiso⟩ := hiso
  classical
  haveI := AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits.{1}
  -- Abbreviations for the slice restriction and the complexes involved.
  set K := dmStackDualPicardRep F hF hStk site hDM v E with hKdef
  set Dmod := (DmStackDualComplex F hF hStk site hDM v
    (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E) with hDdef
  set G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y with hGdef
  set resK := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) with hresKdef
  set forgetSlice := SheafOfModules.toSheaf
    ((ringCatSheaf (FlatRing(site))).over Y) with hfSdef
  set forgetC := ((forgetSlice.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) with hfCdef
  set A := dmStackDualPicardA F hF hStk site hDM v E with hAdef
  set δ := dmStackDualPicardδ F hF hStk site hDM v E with hδdef
  haveI : (FlatTopology(F, site)).HasCofinalSmallCovers.{1} :=
    hasCofinalSmallCovers_one _
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => inferInstance
  letI : ∀ V : Over Y, HasWeakSheafify (((FlatTopology(F, site)).over Y).over V) (Type 1) :=
    derivedPicard_sliceSite_iteratedWeakSheafify (A := Type 1) (FlatTopology(F, site)) Y
  letI : ∀ V : Over Y,
      (((FlatTopology(F, site)).over Y).over V).WEqualsLocallyBijective (Type 1) :=
    derivedPicard_sliceSite_iteratedLocallyBijective.{1, 1, 1} (FlatTopology(F, site)) Y
  letI : HasSheafify ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1} :=
    (abelianSheafification_of_slices.{1, 1, 1}
      (C := Over Y) (J := (FlatTopology(F, site)).over Y)).1
  -- The slice derived category of abelian sheaves, standardly.
  letI : HasDerivedCategory.{2}
      (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) :=
    HasDerivedCategory.standard _
  haveI : G.Additive := by rw [hGdef]; infer_instance
  haveI : resK.HasHomology 0 := by
    show ((((FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).HasHomology 0
    infer_instance
  haveI : forgetC.HasHomology 0 := by
    show (((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C).HasHomology 0
    infer_instance
  haveI : forgetSlice.Additive := by rw [hfSdef]; infer_instance
  haveI : Limits.PreservesFiniteLimits forgetSlice := by rw [hfSdef]; infer_instance
  haveI : Limits.PreservesFiniteColimits forgetSlice := by rw [hfSdef]; infer_instance
  -- Kernel of the sliced differential is the kernel of the differential of the
  -- sliced representative, via the good truncation comparison.
  have hkerRes := kernel_map_goodTruncationArrowMapIso
    ((FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y) K
  -- Homology of the sliced representative is the homology of the forgotten model.
  have hhomForget : Nonempty (resK.homology 0 ≅ forgetC.homology 0) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI : Limits.PreservesFiniteLimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
    letI : Limits.PreservesFiniteColimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
      { map_add := by intros; rfl }
    have hτ : (SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site))) ⋙
          (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y) ≅
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y ⋙
          SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)) := by
      exact NatIso.ofComponents (fun M => Iso.refl _) (fun f => rfl)
    exact homology_map_of_derived_iso
      ((FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y)
      (SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site))))
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y)
      (SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y))
      hτ K C Dmod
      (dmStackDualPicardRep_Q_obj_iso F hF hStk site hDM v E) ⟨hiso⟩
  -- Homology of the forgotten model is the kernel of its degree-zero differential.
  have hhomC : Nonempty (forgetC.homology 0 ≅
      forgetSlice.obj (Limits.kernel (C.d 0 1))) := by
    have hz : Limits.IsZero (C.X (-1)) := hCz (-1) (by norm_num) (by norm_num)
    exact homology_forget_twoTerm
      (SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)) C hz
  -- Sections of the degree-zero term of the model are small.
  have hsec0 : Small.{0} (((C.X 0).val).obj (op (Over.mk (𝟙 Y)))) := by
    obtain ⟨M, ⟨eM⟩⟩ := hCreal 0 (Or.inl rfl)
    haveI : IsIso (eM.hom.val.app (op (Over.mk (𝟙 Y)))) := by
      have hM : eM.hom.val ≫ eM.inv.val = 𝟙 _ :=
        congrArg SheafOfModules.Hom.val eM.hom_inv_id
      have hM' : eM.inv.val ≫ eM.hom.val = 𝟙 _ :=
        congrArg SheafOfModules.Hom.val eM.inv_hom_id
      exact ⟨eM.inv.val.app (op (Over.mk (𝟙 Y))),
        congrArg (fun α => α.app (op (Over.mk (𝟙 Y)))) hM,
        congrArg (fun α => α.app (op (Over.mk (𝟙 Y)))) hM'⟩
    have eFin : ((C.X 0).val).obj (op (Over.mk (𝟙 Y))) ≃
        (((flatSlice_vectorModuleRealizationBundle F site Y).functor.obj M).val).obj
          (op (Over.mk (𝟙 Y))) :=
      Equiv.ofBijective ⇑(ConcreteCategory.hom (eM.hom.val.app (op (Over.mk (𝟙 Y)))))
        (ConcreteCategory.bijective_of_isIso _)
    haveI := small_sections_realization F hF site Y M
    exact small_of_surjective (f := eFin.symm) eFin.symm.surjective
  have hsubC : Small.{0} {s : ((C.X 0).val).obj (op (Over.mk (𝟙 Y))) //
      (C.d 0 1).val.app (op (Over.mk (𝟙 Y))) s = 0} :=
    small_of_injective (f := Subtype.val) Subtype.val_injective
  -- Assemble the equiv from kernel sections to the model subtype.
  have eFinal : {a : A.obj.obj (op Y) // δ.hom.app (op Y) a = 0} ≃
      {s : ((C.X 0).val).obj (op (Over.mk (𝟙 Y))) //
        (C.d 0 1).val.app (op (Over.mk (𝟙 Y))) s = 0} :=
    (kernel_sections_equiv_ab A (dmStackDualPicardB F hF hStk site hDM v E) δ Y).symm.trans
      ((sections_equiv_of_iso (Limits.PreservesKernel.iso G δ) (Over.mk (𝟙 Y))).trans
        ((sections_equiv_of_iso (Classical.choice hkerRes) (Over.mk (𝟙 Y))).trans
          ((sections_equiv_of_iso (Classical.choice
            (kernel_goodTruncationArrow_hom_iso_homology resK)) (Over.mk (𝟙 Y))).trans
            ((sections_equiv_of_iso (Classical.choice hhomForget) (Over.mk (𝟙 Y))).trans
              ((sections_equiv_of_iso (Classical.choice hhomC) (Over.mk (𝟙 Y))).trans
                (kernel_sections_equiv_mod (C.X 0) (C.X 1) (C.d 0 1) (Over.mk (𝟙 Y))))))))
  haveI := hsubC
  exact small_of_surjective (f := eFinal.symm) eFinal.symm.surjective

end HodgeAtoms
