module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConePresentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.def.chow.vector_bundle_homotopy
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_sheaf
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of flatness of a stack morphism along an equality of its source
stack over the base: flatness reads only on the transported morphism. -/
theorem isFlatMorphismDMStacks_hom_left_bundleEq {S : Scheme.{u}} {X : StackOver S}
    {bundle bundle' : StackOver S} (h : bundle = bundle') (π : StackOver.Hom bundle X) :
    IsFlatMorphismDMStacks (h ▸ π).left ↔ IsFlatMorphismDMStacks π.left := by
  subst h
  exact Iff.rfl

/-- Transport of pure relative dimension along an equality of the source stack
over the base. -/
theorem isPureRelativeDimensionDMStacks_hom_left_bundleEq {S : Scheme.{u}}
    {X : StackOver S} {bundle bundle' : StackOver S} (h : bundle = bundle')
    (π : StackOver.Hom bundle X) (r : ℕ) :
    IsPureRelativeDimensionDMStacks (h ▸ π).left r ↔
      IsPureRelativeDimensionDMStacks π.left r := by
  subst h
  exact Iff.rfl

/-- Transport of bijectivity of rational Chow flat pullback along an equality
of the source stack and the induced equality of the morphism. -/
theorem bijective_rationalChowFlatPullback_bundleEq {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    {bundle bundle' : StackOver (Spec (CommRingCat.of K))}
    (h : bundle = bundle') (π : StackOver.Hom bundle X) (π' : StackOver.Hom bundle' X)
    (hπ : (h ▸ π) = π') (r : ℕ) (d : ℤ)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hDM : IsDeligneMumford bundle.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack bundle ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack bundle)
    (hDM' : IsDeligneMumford bundle'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack bundle' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack bundle')
    (hf : IsFlatMorphismDMStacks π.left) (hf' : IsFlatMorphismDMStacks π'.left)
    (hr : IsPureRelativeDimensionDMStacks π.left r)
    (hr' : IsPureRelativeDimensionDMStacks π'.left r) :
    Function.Bijective (rationalChowFlatPullback hDM' hX π' hf' r hr' d) ↔
      Function.Bijective (rationalChowFlatPullback hDM hX π hf r hr d) := by
  subst h
  subst hπ
  exact Iff.rfl

/-- Transport of an isomorphism between composites along an equality of the
first morphism, from an equality of source stacks. -/
theorem nonempty_iso_comp_left_bundleEq {S : Scheme.{u}} {Y Z : StackOver S}
    {bundle bundle' : StackOver S} (h : bundle = bundle')
    (π : StackOver.Hom bundle Y) (g : Y.X ⟶ Z.X)
    (φ : bundle'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) :
    Nonempty (((h ▸ π).left ≫ g :
      bundle'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ φ) ↔
    Nonempty ((π.left ≫ g : bundle.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅
      (congrArg (fun B : StackOver S =>
        B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) h.symm ▸ φ)) := by
  subst h
  exact Iff.rfl

/-- Transport of a morphism to a stack along an equality of source stacks:
transporting the transported morphism back along the symmetric equality
recovers the original morphism. -/
theorem bundleEq_symm_transported_left {S : Scheme.{u}} {X : StackOver S}
    {bundle bundle' : StackOver S} (h : bundle = bundle')
    (π : StackOver.Hom bundle X)
    (φ : bundle'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hφ : (h ▸ π).left = φ) :
    (congrArg (fun B : StackOver S =>
      B.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) h.symm ▸ φ) = π.left := by
  subst h
  subst hφ
  rfl

/-- Components of a transported isomorphism of functors agree, up to
heterogeneous equality, with the components of the original isomorphism. -/
theorem transport_iso_hom_app_heq {C D : Type*} [Category C] [Category D]
    {F F' G : C ⥤ D} (h : F = F') (a : F ≅ G) (x : C) :
    HEq ((congrArg (fun F => F ≅ G) h ▸ a).hom.app x) (a.hom.app x) := by
  subst h
  exact HEq.rfl

/-- Components of a transported total-modification isomorphism agree, up to
heterogeneous equality, with the original components. -/
theorem transport_totalModificationComponent_heq {T : Type*} [Category T]
    {F G : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat} {α α' β : F ⟶ G}
    (h : α = α') (σ : α ≅ β) (a : F.CoGrothendieck) :
    HEq (totalModificationComponent (congrArg (fun α => α ≅ β) h ▸ σ) a)
      (totalModificationComponent σ a) := by
  subst h
  exact HEq.rfl



/-- The bundle stack of a quotient part is Deligne--Mumford, separated and of
finite type over the base, being the total space of the bundle. -/
theorem quotientPart_bundleDM {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁) :
    IsDeligneMumford Q.bundle.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Q.bundle ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Q.bundle :=
  Q.bundleEq.symm ▸ bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r₁ M₁ V₁

/-- The projection of a quotient part is flat, being the bundle projection. -/
theorem quotientPart_projectionFlat {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁) :
    IsFlatMorphismDMStacks Q.projection.left := by
  have hf : IsFlatMorphismDMStacks (Q.bundleEq ▸ Q.projection).left := by
    rw [Q.projectionEq]
    exact (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).1
  exact (isFlatMorphismDMStacks_hom_left_bundleEq Q.bundleEq Q.projection).mp hf

/-- The projection of a quotient part has pure relative dimension `r₁`. -/
theorem quotientPart_projectionDim {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁) :
    IsPureRelativeDimensionDMStacks Q.projection.left r₁ := by
  have hf : IsPureRelativeDimensionDMStacks (Q.bundleEq ▸ Q.projection).left r₁ := by
    rw [Q.projectionEq]
    exact (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).2
  exact (isPureRelativeDimensionDMStacks_hom_left_bundleEq Q.bundleEq Q.projection r₁).mp hf

/-- Flat pullback of rational Chow groups along the projection of a quotient
part is bijective in every degree, by vector-bundle homotopy invariance. -/
theorem quotientPart_homotopy {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁) (d : ℤ) :
    Function.Bijective (rationalChowFlatPullback (quotientPart_bundleDM hX V₁ Q) hX
      Q.projection (quotientPart_projectionFlat hX V₁ Q) r₁
      (quotientPart_projectionDim hX V₁ Q) d) := by
  have hπ := rationalChowVectorBundleHomotopy X hX r₁ M₁ V₁
    (bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r₁ M₁ V₁)
    (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).1
    (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).2 d
  exact (bijective_rationalChowFlatPullback_bundleEq Q.bundleEq Q.projection
    (Over.homMk V₁.proj rfl) Q.projectionEq r₁ d hX
    (quotientPart_bundleDM hX V₁ Q)
    (bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r₁ M₁ V₁)
    (quotientPart_projectionFlat hX V₁ Q) (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).1
    (quotientPart_projectionDim hX V₁ Q) (bundleProjection_flatPureRelativeDimension_overBase X hX r₁ M₁ V₁).2).mp hπ


/-- The quotient followed by the cone projection agrees with the bundle
projection, for a quotient part and a cone over its ambient with the same
projection. -/
theorem quotientPart_coneProjectionAgreement {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hconeP : cone.p = Q.ambientProj) :
    Nonempty ((Q.quotient.left ≫ cone.p :
      Q.bundle.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ Q.projection.left) := by
  rw [hconeP]
  obtain ⟨i⟩ := (nonempty_iso_comp_left_bundleEq Q.bundleEq Q.quotient
    Q.ambientProj V₁.proj).mp ⟨Q.quotientTriangle⟩
  exact ⟨i.trans (eqToIso (bundleEq_symm_transported_left Q.bundleEq Q.projection
    V₁.proj (congrArg (fun π => π.left) Q.projectionEq)))⟩

/-- The chart equivalence of a quotient part lies over the cone projection:
the transport of the quotient part's chart-over isomorphism along the equality
of cone and ambient projections. -/
def quotientPart_quotientHeQ_iso {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hconeP : cone.p = Q.ambientProj) :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Qab := abelianQuotientStack J A₀ A₁ dAb
    Q.quotientChartEquiv.functor ⋙ Pseudofunctor.CoGrothendieck.forget Qab ≅
      Pseudofunctor.CoGrothendieck.map cone.p :=
  congrArg (fun p => Q.quotientChartEquiv.functor ⋙
    Pseudofunctor.CoGrothendieck.forget
      (abelianQuotientStack
        ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
          Scheme.fppfTopology)
        ((SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₀.carrier)
        ((SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₁.carrier)
        ((SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).map δ)) ≅
      Pseudofunctor.CoGrothendieck.map p) hconeP.symm ▸ Q.quotientHeQ

/-- The bundle projection is the triangle of the quotient with the cone: the
transport of the quotient part's triangle along the equality of projections. -/
def quotientPart_quotientTriangle_iso {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hconeP : cone.p = Q.ambientProj) :
    ((Q.bundleEq ▸ Q.quotient).left ≫ cone.p :
      V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj :=
  congrArg (fun p => ((Q.bundleEq ▸ Q.quotient).left ≫ p :
    V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj) hconeP.symm ▸
    Q.quotientTriangle

/-- The chart identities at the universal section for a quotient part and a
cone over its ambient with the same projection, transported from the quotient
part's commutation law. -/
theorem quotientPart_quotientCommutationLaw {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier} {r₁ : ℕ}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hconeP : cone.p = Q.ambientProj) :
    ∀ y, (Pseudofunctor.CoGrothendieck.forget
        (abelianQuotientStack
          ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
            Scheme.fppfTopology)
          ((SheafOfModules.toSheaf
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
            M₀.carrier)
          ((SheafOfModules.toSheaf
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
            M₁.carrier)
          ((SheafOfModules.toSheaf
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).map δ))).map
        (Q.quotientCommutation.hom.app y) ≫
        eqToHom (Functor.congr_obj Q.quotientSectionProjection y) =
      (quotientPart_quotientHeQ_iso hX V₁ Q cone hconeP).hom.app
          ((Pseudofunctor.CoGrothendieck.map (Q.bundleEq ▸ Q.quotient).left).obj y) ≫
        (totalModificationComponent (quotientPart_quotientTriangle_iso hX V₁ Q cone hconeP)
          y).hom := by
  intro y
  have key : ∀ {p : Q.ambient.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
      (hp : p = Q.ambientProj),
      (Pseudofunctor.CoGrothendieck.forget
          (abelianQuotientStack
            ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
              Scheme.fppfTopology)
            ((SheafOfModules.toSheaf
              (TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
              M₀.carrier)
            ((SheafOfModules.toSheaf
              (TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
              M₁.carrier)
            ((SheafOfModules.toSheaf
              (TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).map δ))).map
          (Q.quotientCommutation.hom.app y) ≫
          eqToHom (Functor.congr_obj Q.quotientSectionProjection y) =
        ((congrArg (fun p => _ ≅ Pseudofunctor.CoGrothendieck.map p) hp.symm ▸
            Q.quotientHeQ).hom.app
            ((Pseudofunctor.CoGrothendieck.map (Q.bundleEq ▸ Q.quotient).left).obj y) ≫
          (totalModificationComponent
            (congrArg (fun p => ((Q.bundleEq ▸ Q.quotient).left ≫ p :
              V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj) hp.symm ▸
              Q.quotientTriangle) y).hom) := by
    intro p hp
    subst hp
    exact Q.quotientCommutationLaw y
  exact key hconeP

end HodgeAtoms.Stack
