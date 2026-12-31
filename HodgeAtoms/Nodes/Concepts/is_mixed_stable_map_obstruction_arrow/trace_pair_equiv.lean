module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.transport_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_two_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Equivalence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- A fibrewise equivalence `θ : U₁ → U₂` between two Deligne–Mumford stacks admits an inverse
`θinv : U₂ → U₁`, and derived pullback along the two morphisms are inverse equivalences of
their derived categories. -/
theorem nonempty_dmStackDerivedPullback_inverse_hom
    {U₁ U₂ : StackInGroupoids.{u}}
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (θ : StackInGroupoids.Hom U₁ U₂)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence) :
    ∃ θinv : StackInGroupoids.Hom U₂ U₁,
      Nonempty ((dmStackDerivedPullback θ hU₂ hU₁) ⋙
        (dmStackDerivedPullback θinv hU₁ hU₂) ≅ 𝟭 D[U₂]) ∧
      Nonempty ((dmStackDerivedPullback θinv hU₁ hU₂) ⋙
        (dmStackDerivedPullback θ hU₂ hU₁) ≅ 𝟭 D[U₁]) := by
  have _ : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app a).toFunctor.IsEquivalence := hθ
  let E := θ.equivalenceOfIsEquivalence
  let θinv : StackInGroupoids.Hom U₂ U₁ := E.inv
  let h1iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := U₁.toSchPseudofunctor))
      (θ.vcomp θinv) (Pseudofunctor.StrongTrans.id U₁.toSchPseudofunctor) := E.unit.symm
  let h2iso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₂.toSchPseudofunctor) (G := U₂.toSchPseudofunctor))
      (θinv.vcomp θ) (Pseudofunctor.StrongTrans.id U₂.toSchPseudofunctor) := E.counit
  let L : D[U₂] ⥤ D[U₁] := dmStackDerivedPullback θ hU₂ hU₁
  let Linv' : D[U₁] ⥤ D[U₂] := dmStackDerivedPullback θinv hU₁ hU₂
  let eComp1 : dmStackDerivedPullback (θ.vcomp θinv) hU₁ hU₁ ≅ Linv' ⋙ L :=
    dmDerivedPullbackCompIso (f := θinv) (g := θ) hU₁ hU₂ hU₁
  let e1a : dmStackDerivedPullback (θ.vcomp θinv) hU₁ hU₁ ≅
      dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U₁.toSchPseudofunctor) hU₁ hU₁ :=
    dmEtaleDerivedTwoMorphism hU₁ hU₁ h1iso
  let e1b : dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U₁.toSchPseudofunctor) hU₁ hU₁ ≅
      𝟭 D[U₁] :=
    dmDerivedPullbackIdentityIso U₁ hU₁
  let eComp2 : dmStackDerivedPullback (θinv.vcomp θ) hU₂ hU₂ ≅ L ⋙ Linv' :=
    dmDerivedPullbackCompIso (f := θ) (g := θinv) hU₂ hU₁ hU₂
  let e2a : dmStackDerivedPullback (θinv.vcomp θ) hU₂ hU₂ ≅
      dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U₂.toSchPseudofunctor) hU₂ hU₂ :=
    dmEtaleDerivedTwoMorphism hU₂ hU₂ h2iso
  let e2b : dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U₂.toSchPseudofunctor) hU₂ hU₂ ≅
      𝟭 D[U₂] :=
    dmDerivedPullbackIdentityIso U₂ hU₂
  exact ⟨θinv, ⟨eComp2.symm ≪≫ e2a ≪≫ e2b⟩, ⟨eComp1.symm ≪≫ e1a ≪≫ e1b⟩⟩

/-- For a fibrewise equivalence `θ : U₁ → U₂` of Deligne–Mumford stacks with an invertible
2-cell `θ ≫ π₂ ≅ π₁` over a Deligne–Mumford stack `M`, derived pushforward along `π₁` after
derived pullback along `θ` is naturally isomorphic to derived pushforward along `π₂`. -/
def directImage_derivedPullback_of_fiberwiseEquiv_hom
    {U₁ U₂ M : StackInGroupoids.{u}}
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂) (hM : IsDeligneMumford M)
    (π₁ : StackInGroupoids.Hom U₁ M) (π₂ : StackInGroupoids.Hom U₂ M)
    (θ : StackInGroupoids.Hom U₁ U₂)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence)
    (hcell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π₂) π₁)) :
    dmStackDerivedPullback θ hU₂ hU₁ ⋙
      unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM hU₁) ≅
    unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM hU₂) := by
  let L : D[U₂] ⥤ D[U₁] := dmStackDerivedPullback θ hU₂ hU₁
  let Lπ₁ : D[M] ⥤ D[U₁] := dmStackDerivedPullback π₁ hM hU₁
  let Lπ₂ : D[M] ⥤ D[U₂] := dmStackDerivedPullback π₂ hM hU₂
  let φθ := inducedEtaleRingedToposMorphism θ hU₂ hU₁
  let Rθ : D[U₁] ⥤ D[U₂] := unboundedTotalDirectImage φθ
  let φπ₁ := inducedEtaleRingedToposMorphism π₁ hM hU₁
  let Rπ₁ : D[U₁] ⥤ D[M] := unboundedTotalDirectImage φπ₁
  let φπ₂ := inducedEtaleRingedToposMorphism π₂ hM hU₂
  let Rπ₂ : D[U₂] ⥤ D[M] := unboundedTotalDirectImage φπ₂
  have hLeq : L.IsEquivalence := by
    obtain ⟨θinv, ⟨hFG⟩, ⟨hGF⟩⟩ := nonempty_dmStackDerivedPullback_inverse_hom hU₁ hU₂ θ hθ
    exact Functor.IsEquivalence.mk' (dmStackDerivedPullback θinv hU₁ hU₂) hFG.symm hGF
  let adjθ : L ⊣ Rθ :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing U₂.toSchPseudofunctor)
      (structureSheafCommRing U₁.toSchPseudofunctor) φθ).derivedAdj
  let adjπ₁ : Lπ₁ ⊣ Rπ₁ :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U₁.toSchPseudofunctor) φπ₁).derivedAdj
  let adjπ₂ : Lπ₂ ⊣ Rπ₂ :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U₂.toSchPseudofunctor) φπ₂).derivedAdj
  haveI : IsIso adjθ.unit := inferInstance
  let unitIsoθ : (𝟭 D[U₂]) ≅ L ⋙ Rθ := asIso adjθ.unit
  let hcellIso : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π₂) π₁ := Classical.choice hcell
  let eCell : dmStackDerivedPullback (θ.vcomp π₂) hM hU₁ ≅ Lπ₁ :=
    dmEtaleDerivedTwoMorphism hM hU₁ hcellIso
  let eCompπ : dmStackDerivedPullback (θ.vcomp π₂) hM hU₁ ≅ Lπ₂ ⋙ L :=
    dmDerivedPullbackCompIso (f := π₂) (g := θ) hM hU₂ hU₁
  let eL : Lπ₁ ≅ Lπ₂ ⋙ L := eCell.symm ≪≫ eCompπ
  let adjComp : (Lπ₂ ⋙ L) ⊣ (Rθ ⋙ Rπ₂) := adjπ₂.comp adjθ
  let adj2 : Lπ₁ ⊣ (Rθ ⋙ Rπ₂) := adjComp.ofNatIsoLeft eL.symm
  let adjRπ : Rπ₁ ≅ Rθ ⋙ Rπ₂ :=
    CategoryTheory.Adjunction.rightAdjointUniq adjπ₁ adj2
  change L ⋙ Rπ₁ ≅ Rπ₂
  exact (Functor.isoWhiskerLeft L adjRπ) ≪≫
    (Functor.associator L Rθ Rπ₂).symm ≪≫
    (Functor.isoWhiskerRight unitIsoθ Rπ₂).symm ≪≫
    Functor.leftUnitor Rπ₂

/-- Transporting the bijectivity of `f ↦ R₂ f ≫ t₂` along an equivalence `L : C₂ ⥤ C₁` with
`φ : L ⋙ R₁ ≅ R₂` at one source `X` isomorphic to `L.obj Y`. -/
theorem traceProperty_transport_at_hom
    {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (R₁ : C₁ ⥤ D) (R₂ : C₂ ⥤ D) (L : C₂ ⥤ C₁) [L.IsEquivalence]
    {K : D} {H : C₂} (t₂ : R₂.obj H ⟶ K) (φ : L ⋙ R₁ ≅ R₂)
    {X : C₁} {Y : C₂} (e : L.obj Y ≅ X)
    (hY : Function.Bijective (fun f : Y ⟶ H => R₂.map f ≫ t₂)) :
    Function.Bijective
      (fun g : X ⟶ L.obj H => R₁.map g ≫ (φ.hom.app H ≫ t₂)) := by
  let hFF : L.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful L
  let fwd : (X ⟶ L.obj H) → (Y ⟶ H) := fun g => hFF.preimage (e.hom ≫ g)
  let bwd : (Y ⟶ H) → (X ⟶ L.obj H) := fun f => e.inv ≫ L.map f
  have hfwd_bwd : Function.RightInverse bwd fwd := by
    intro f
    dsimp [bwd, fwd]
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp, hFF.preimage_map]
  have hbwd_fwd : Function.LeftInverse bwd fwd := by
    intro g
    dsimp [bwd, fwd]
    rw [hFF.map_preimage, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hfwd : Function.Bijective fwd := by
    constructor
    · intro g₁ g₂ h
      have h' := congrArg bwd h
      rwa [hbwd_fwd g₁, hbwd_fwd g₂] at h'
    · intro f
      exact ⟨bwd f, hfwd_bwd f⟩
  let isoRXRY : R₁.obj X ≅ R₂.obj Y := (R₁.mapIso e.symm) ≪≫ φ.app Y
  let ePost : (R₂.obj Y ⟶ K) ≃ (R₁.obj X ⟶ K) :=
    { toFun := fun z => isoRXRY.hom ≫ z
      invFun := fun z => isoRXRY.inv ≫ z
      left_inv := fun z => by
        dsimp only
        rw [← Category.assoc, isoRXRY.inv_hom_id, Category.id_comp]
      right_inv := fun z => by
        dsimp only
        rw [← Category.assoc, isoRXRY.hom_inv_id, Category.id_comp] }
  have hEq : (fun g : X ⟶ L.obj H => R₁.map g ≫ (φ.hom.app H ≫ t₂)) =
      ePost ∘ (fun f : Y ⟶ H => R₂.map f ≫ t₂) ∘ fwd := by
    funext g
    let f := fwd g
    have hg : g = e.inv ≫ L.map f := (hbwd_fwd g).symm
    calc R₁.map g ≫ (φ.hom.app H ≫ t₂)
        = R₁.map (e.inv ≫ L.map f) ≫ (φ.hom.app H ≫ t₂) := by rw [hg]
      _ = (R₁.map e.inv ≫ R₁.map (L.map f)) ≫ (φ.hom.app H ≫ t₂) := by
            rw [Functor.map_comp]
      _ = R₁.map e.inv ≫ ((R₁.map (L.map f) ≫ φ.hom.app H) ≫ t₂) := by
            simp only [Category.assoc]
      _ = R₁.map e.inv ≫ ((φ.hom.app Y ≫ R₂.map f) ≫ t₂) := by
            rw [show R₁.map (L.map f) ≫ φ.hom.app H = φ.hom.app Y ≫ R₂.map f from by
              simpa only [Functor.comp_map] using φ.hom.naturality f]
      _ = ePost (R₂.map f ≫ t₂) := by
            dsimp [ePost, isoRXRY]
            simp only [Category.assoc]
  rw [hEq]
  exact ePost.bijective.comp (hY.comp hfwd)

/-- Two trace systems on two nodal curve morphisms `π₁ : U₁ → M` and `π₂ : U₂ → M` intertwined
by a fibrewise equivalence `θ : U₁ → U₂` with `θ ≫ π₂ ≅ π₁` have a unique isomorphism between
the first shifted dualizing line and the `θ`-pullback of the second, compatible with the
transported traces. -/
theorem tracePairIso_of_two_traces_equiv
    {U₁ U₂ M : StackInGroupoids.{0}}
    (π₁ : StackInGroupoids.Hom U₁ M) (π₂ : StackInGroupoids.Hom U₂ M)
    (_s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂) (hM : IsDeligneMumford M)
    (hU₁compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₁))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (hU₁diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₁)
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hscheme₁ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M),
      ∃ (R : SpaceRep π₁ t) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M),
      ∃ (R : SpaceRep π₂ t) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    (hfibres₁ : HasPrestableGeometricFibres π₁)
    (hfibres₂ : HasPrestableGeometricFibres π₂)
    (hc₁ : hasAffineNodalSchemeCharts π₁)
    (hc₂ : hasAffineNodalSchemeCharts π₂)
    (θ : StackInGroupoids.Hom U₁ U₂)
    (hθ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence)
    (hcellθ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π₂) π₁))
    {tr₁ : SchemeNodalTraceFamily.{0}} (htr₁ : IsNormalizedSchemeTraceFamily tr₁)
    (system₁ : NodalTraceDescentSystem tr₁)
    {tr₂ : SchemeNodalTraceFamily.{0}} (htr₂ : IsNormalizedSchemeTraceFamily tr₂)
    (system₂ : NodalTraceDescentSystem tr₂) :
    ∀ (hAdd₁ : (CategoryTheory.Sheaf.moduleDirectImage
        (HodgeAtoms.Stack.inducedEtaleRingedToposMorphism π₁ hM hU₁)).Additive)
      (hAdd₂ : (CategoryTheory.Sheaf.moduleDirectImage
        (HodgeAtoms.Stack.inducedEtaleRingedToposMorphism π₂ hM hU₂)).Additive),
    letI := smallEtaleHasDerivedCategory U₁
    letI := smallEtaleHasDerivedCategory U₂
    letI := smallEtaleHasDerivedCategory M
    letI := hAdd₁
    letI := hAdd₂
    let D₁ := (NodalTraceDescentSystem.descent (tr := tr₁) system₁ π₁ hU₁ hM hc₁).data
    let D₂ := (NodalTraceDescentSystem.descent (tr := tr₂) system₂ π₂ hU₂ hM hc₂).data
    ∃! b : (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj D₁.line ≅
          (dmStackDerivedPullback θ hU₂ hU₁).obj
            ((DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj D₂.line),
      (unboundedTotalDirectImage
        (@HodgeAtoms.Stack.inducedEtaleRingedToposMorphism.{0} (X' := U₁) (X := M)
          π₁ hM hU₁)).map b.hom ≫
        ((directImage_derivedPullback_of_fiberwiseEquiv_hom hU₁ hU₂ hM π₁ π₂ θ hθ hcellθ).hom.app
            ((DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj D₂.line) ≫
          (D₂.trace ≫ (etaleDerivedTensorUnitIso M).inv)) =
        (D₁.trace ≫ (etaleDerivedTensorUnitIso M).inv) := by
  intro hAdd₁ hAdd₂
  let _ := smallEtaleHasDerivedCategory U₁
  let _ := smallEtaleHasDerivedCategory U₂
  let _ := smallEtaleHasDerivedCategory M
  let _ := hAdd₁
  let _ := hAdd₂
  let _ := derivedSheafMonoidalClosedData (Ring[U₁])
  let _ := derivedSheafMonoidalClosedData (Ring[U₂])
  let _ := derivedSheafMonoidalClosedData (Ring[M])
  obtain ⟨hproper₁, hflfp₁⟩ := nodalSchemeCharts_proper_flat_fp π₁ hU₁ hM hc₁
  obtain ⟨hproper₂, hflfp₂⟩ := nodalSchemeCharts_proper_flat_fp π₂ hU₂ hM hc₂
  have hflat₁ : IsRepresentableWith (HoldsViaSome @Flat) π₁ :=
    ⟨hflfp₁.1, hflfp₁.2.1, fun T t =>
      let ⟨R, A, hA⟩ := hflfp₁.2.2 T t; ⟨R, A, hA.1⟩⟩
  have hfp₁ : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π₁ :=
    ⟨hflfp₁.1, hflfp₁.2.1, fun T t =>
      let ⟨R, A, hA⟩ := hflfp₁.2.2 T t; ⟨R, A, hA.2⟩⟩
  have hflat₂ : IsRepresentableWith (HoldsViaSome @Flat) π₂ :=
    ⟨hflfp₂.1, hflfp₂.2.1, fun T t =>
      let ⟨R, A, hA⟩ := hflfp₂.2.2 T t; ⟨R, A, hA.1⟩⟩
  have hfp₂ : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π₂ :=
    ⟨hflfp₂.1, hflfp₂.2.1, fun T t =>
      let ⟨R, A, hA⟩ := hflfp₂.2.2 T t; ⟨R, A, hA.2⟩⟩
  let E₁ := inducedEtaleRingedToposMorphism π₁ hM hU₁
  let E₂ := inducedEtaleRingedToposMorphism π₂ hM hU₂
  let R₁ := unboundedTotalDirectImage E₁
  let R₂ := unboundedTotalDirectImage E₂
  let L := dmStackDerivedPullback θ hU₂ hU₁
  let φθ := directImage_derivedPullback_of_fiberwiseEquiv_hom hU₁ hU₂ hM π₁ π₂ θ hθ hcellθ
  let D₁ := (NodalTraceDescentSystem.descent (tr := tr₁) system₁ π₁ hU₁ hM hc₁).data
  let D₂ := (NodalTraceDescentSystem.descent (tr := tr₂) system₂ π₂ hU₂ hM hc₂).data
  let H₁ := (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj D₁.line
  let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj D₂.line
  let UnitM := (DerivedCategory.singleFunctor (Mod[M]) 0).obj
    (SheafOfModules.unit (ringCatSheaf (Ring[M])))
  let τ₁ : R₁.obj H₁ ⟶ 𝟙_ D[M] := D₁.trace ≫ (etaleDerivedTensorUnitIso M).inv
  let τ₂ : R₂.obj H₂ ⟶ 𝟙_ D[M] := D₂.trace ≫ (etaleDerivedTensorUnitIso M).inv
  have hV₁ : SheafOfModules.isFiniteLocallyFree (Oet[U₁]) D₁.line := by
    have _ := D₁.invertible
    exact ⟨inferInstance, inferInstance⟩
  have hV₂ : SheafOfModules.isFiniteLocallyFree (Oet[U₂]) D₂.line := by
    have _ := D₂.invertible
    exact ⟨inferInstance, inferInstance⟩
  have hpost (Z : D[M]) :
      Function.Bijective (fun h : Z ⟶ UnitM => h ≫ (etaleDerivedTensorUnitIso M).inv) := by
    constructor
    · intro a b hab
      have h := congrArg (fun x => x ≫ (etaleDerivedTensorUnitIso M).hom) hab
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
    · intro b
      refine ⟨b ≫ (etaleDerivedTensorUnitIso M).hom, ?_⟩
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hProp₁ : ∀ (V : SheafOfModules.{1} (Oet[U₁])),
      SheafOfModules.isFiniteLocallyFree (Oet[U₁]) V →
      Function.Bijective (fun g :
        (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj V ⟶ H₁ =>
        R₁.map g ≫ τ₁) := by
    intro V hV
    have hcore := HodgeAtoms.representableNodalDualityDescentCore π₁ _s hU₁ hM hU₁compact
      hMcompact hU₁diagonal hMdiagonal hproper₁ hflat₁ hfp₁ hscheme₁ hfibres₁ hc₁ tr₁ htr₁
      system₁ V hV
    rcases hcore with ⟨_, _, _, _, _, _, _, _, hDelta, _⟩
    have hb := traceProperty_shift_of_isIso_delta (X := U₁) (S := M) π₁ hU₁ hM D₁ V hV hDelta hAdd₁
    have hEq : (fun g : (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj V ⟶ H₁ =>
        R₁.map g ≫ τ₁) =
        (fun h : R₁.obj ((DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj V) ⟶ UnitM =>
          h ≫ (etaleDerivedTensorUnitIso M).inv) ∘
        (fun g : (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj V ⟶ H₁ =>
          R₁.map g ≫ D₁.trace) := by
      funext g
      simp only [Function.comp_apply, τ₁, Category.assoc]
    rw [hEq]
    exact (hpost _).comp hb
  have hProp₂ : ∀ (V : SheafOfModules.{1} (Oet[U₂])),
      SheafOfModules.isFiniteLocallyFree (Oet[U₂]) V →
      Function.Bijective (fun g :
        (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj V ⟶ H₂ =>
        R₂.map g ≫ τ₂) := by
    intro V hV
    have hcore := HodgeAtoms.representableNodalDualityDescentCore π₂ _s hU₂ hM hU₂compact
      hMcompact hU₂diagonal hMdiagonal hproper₂ hflat₂ hfp₂ hscheme₂ hfibres₂ hc₂ tr₂ htr₂
      system₂ V hV
    rcases hcore with ⟨_, _, _, _, _, _, _, _, hDelta, _⟩
    have hb := traceProperty_shift_of_isIso_delta (X := U₂) (S := M) π₂ hU₂ hM D₂ V hV hDelta hAdd₂
    have hEq : (fun g : (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj V ⟶ H₂ =>
        R₂.map g ≫ τ₂) =
        (fun h : R₂.obj ((DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj V) ⟶ UnitM =>
          h ≫ (etaleDerivedTensorUnitIso M).inv) ∘
        (fun g : (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj V ⟶ H₂ =>
          R₂.map g ≫ D₂.trace) := by
      funext g
      simp only [Function.comp_apply, τ₂, Category.assoc]
    rw [hEq]
    exact (hpost _).comp hb
  obtain ⟨θinv, ⟨hRight⟩, ⟨hLeft⟩⟩ := nonempty_dmStackDerivedPullback_inverse_hom hU₁ hU₂ θ hθ
  let Linv := dmStackDerivedPullback θinv hU₁ hU₂
  have _ : L.IsEquivalence := Functor.IsEquivalence.mk' Linv hRight.symm hLeft
  let H₂' := L.obj H₂
  let τ₂' : R₁.obj H₂' ⟶ 𝟙_ D[M] := φθ.hom.app H₂ ≫ τ₂
  have h₁H₁ : Function.Bijective (fun g : H₁ ⟶ H₁ => R₁.map g ≫ τ₁) :=
    hProp₁ D₁.line hV₁
  let Vθ := dmModulePullbackObj hU₂ hU₁ θ D₂.line
  have _ := D₂.invertible
  have hVθ : SheafOfModules.isFiniteLocallyFree (Oet[U₁]) Vθ :=
    isFiniteLocallyFree_dmModulePullbackObj_of_isInvertible θ hU₂ hU₁ D₂.line
  obtain ⟨eθH₂⟩ := dmStackDerivedPullback_single_iso θ hU₂ hU₁ D₂.line hV₂ (-1)
  have h₁H₂' : Function.Bijective (fun g : H₂' ⟶ H₁ => R₁.map g ≫ τ₁) :=
    bijective_traceProperty_of_iso_source R₁ τ₁ eθH₂.symm (hProp₁ Vθ hVθ)
  have h₂H₂' : Function.Bijective (fun g : H₂' ⟶ H₂' => R₁.map g ≫ τ₂') := by
    have h := traceProperty_transport_at_hom R₁ R₂ L (H := H₂) τ₂ φθ
      (X := L.obj H₂) (Y := H₂) (e := Iso.refl (L.obj H₂)) (hProp₂ D₂.line hV₂)
    simpa only [H₂', τ₂'] using h
  have h₂H₁ : Function.Bijective (fun g : H₁ ⟶ H₂' => R₁.map g ≫ τ₂') := by
    let Y := Linv.obj H₁
    let Vψ := dmModulePullbackObj hU₁ hU₂ θinv D₁.line
    have _ := D₁.invertible
    have hVψ : SheafOfModules.isFiniteLocallyFree (Oet[U₂]) Vψ :=
      isFiniteLocallyFree_dmModulePullbackObj_of_isInvertible θinv hU₁ hU₂ D₁.line
    obtain ⟨eψH₁⟩ := dmStackDerivedPullback_single_iso θinv hU₁ hU₂ D₁.line hV₁ (-1)
    have hYprop : Function.Bijective (fun g : Y ⟶ H₂ => R₂.map g ≫ τ₂) :=
      bijective_traceProperty_of_iso_source R₂ τ₂ eψH₁.symm (hProp₂ Vψ hVψ)
    have eY : L.obj Y ≅ H₁ := hLeft.app H₁
    have h := traceProperty_transport_at_hom R₁ R₂ L (H := H₂) τ₂ φθ
      (X := H₁) (Y := Y) (e := eY) hYprop
    simpa only [H₂', τ₂'] using h
  have hbij := tracePairIso_of_two R₁ τ₁ τ₂' h₁H₁ h₁H₂' h₂H₁ h₂H₂'
  simpa only [H₁, H₂, H₂', τ₁, τ₂, τ₂', φθ, L, R₁, R₂, E₁, E₂, D₁, D₂, UnitM] using hbij

end HodgeAtoms.Stack
