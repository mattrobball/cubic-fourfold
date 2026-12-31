module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

private theorem geometricIso_eq_of_beta_eq {C D : Type (u + 1)} [Category.{u + 1} C]
    [Category.{u + 1} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f g : GeometricMorphism J K} {t₁ t₂ : GeometricMorphism.Iso f g}
    (hb : t₁.beta = t₂.beta) : t₁ = t₂ := by
    cases t₁ with
    | mk a₁ b₁ u₁ c₁ =>
      cases t₂ with
      | mk a₂ b₂ u₂ c₂ =>
        obtain rfl : b₁ = b₂ := hb
        have e1 := CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate
          (⟨a₁, b₁, u₁, c₁⟩ : GeometricMorphism.Iso f g)
        have e2 := CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate
          (⟨a₂, b₁, u₂, c₂⟩ : GeometricMorphism.Iso f g)
        dsimp only at e1 e2
        have h3 := (CategoryTheory.conjugateIsoEquiv f.adj g.adj).injective
          (e1.symm.trans e2)
        have h4 := congrArg Iso.symm h3
        obtain rfl : a₁ = a₂ := by simpa using h4
        rfl

private theorem cotangentBaseChange_heq_of_beta_eq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))))]
    {p₁ p₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S'.toSchPseudofunctor) A'.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.2))}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    {δ₁ : Sheaf.RingedToposMorphism.Iso
      ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm)).comp (Ringed p₁))
      ((Ringed q₁).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm)))}
    {δ₂ : Sheaf.RingedToposMorphism.Iso
      ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm)).comp (Ringed p₂))
      ((Ringed q₂).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm)))}
    {w₁ : p₁ ≫ (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm) =
        (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm) ≫ q₁}
    {w₂ : p₂ ≫ (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm) =
        (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm) ≫ q₂}
    (hβ₁ : δ₁.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso
          (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm) p₁) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm)).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p₁).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (p₁ ≫ (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm))).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₁) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q₁
          (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm)) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q₁).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm)).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          ((relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm) ≫ q₁)).1).symm)
    (hβ₂ : δ₂.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso
          (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm) p₂) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm)).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p₂).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (p₂ ≫ (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm))).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) w₂) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q₂
          (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm)) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q₂).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm)).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
          ((relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
            (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
            (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
            A'.base A'.source A'.chartMap A'.chartComm) ≫ q₂)).1).symm) :
    HEq (ringedToposCotangentBaseChange
        (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm))
        (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm))
        (Ringed q₁) (Ringed p₁) δ₁)
      (ringedToposCotangentBaseChange
        (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm))
        (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack
          (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
          A'.base A'.source A'.chartMap A'.chartComm))
        (Ringed q₂) (Ringed p₂) δ₂) := by
  subst hp
  subst hq
  apply heq_of_eq
  congr 1
  apply Sheaf.RingedToposMorphism.Iso.ext
  exact geometricIso_eq_of_beta_eq (hβ₁.trans hβ₂.symm)

private theorem cotangentBaseChange_cast_eq_of_heq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))))]
    {p₁ p₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S'.toSchPseudofunctor) A'.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.2))} (hp : p₁ = p₂)
    {δ₁ : Sheaf.RingedToposMorphism.Iso ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)).comp (Ringed p₁)) ((Ringed q₁).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)))}
    {δ₂ : Sheaf.RingedToposMorphism.Iso ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)).comp (Ringed p₂)) ((Ringed q₂).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)))}
    (hk : HEq (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₁) (Ringed p₁) δ₁) (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₂) (Ringed p₂) δ₂)) :
    cast (congrArg (fun X₁ => X₁ ⟶ ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm))) (congrArg (fun pp => (CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)))) hp).symm) (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₂) (Ringed p₂) δ₂) = (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₁) (Ringed p₁) δ₁) :=
  eq_of_heq ((cast_heq _ _).trans hk.symm)

private theorem cotangentBaseChange_map_cast_eq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))))]
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    {p₁ p₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))}
    {q₁ q₂ : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S'.toSchPseudofunctor) A'.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS'
          (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S') A'.base n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS
          (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) A.base n).1.2))} (hp : p₁ = p₂)
    {δ₁ : Sheaf.RingedToposMorphism.Iso ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)).comp (Ringed p₁)) ((Ringed q₁).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)))}
    {δ₂ : Sheaf.RingedToposMorphism.Iso ((Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)).comp (Ringed p₂)) ((Ringed q₂).comp (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)))}
    (hcast : cast (congrArg (fun X₁ => X₁ ⟶ ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm))) (congrArg (fun pp => (CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)))) hp).symm) (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₂) (Ringed p₂) δ₂) = (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₁) (Ringed p₁) δ₁)) :
    (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).map (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₁) (Ringed p₁) δ₁) =
      cast (congrArg (fun X₁ => (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj X₁ ⟶ ((unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm))))) (congrArg (fun pp => (CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)))) hp).symm) ((unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).map (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₂) (Ringed p₂) δ₂)) := by
  rw [← hcast]
  rw [CategoryTheory.congrArg_cast_hom_left]
  rw [Functor.map_comp, eqToHom_map]
  exact (CategoryTheory.congrArg_cast_hom_left (congrArg (fun pp => (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm))))) hp) ((unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).map (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed q₂) (Ringed p₂) δ₂))).symm
  exact congrArg (fun pp => (CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)))) hp

private theorem cotangentPullbackToDm_fst_eq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂) (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
      e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))))]
    (hp : (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm) = (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm)) :
    (P.cotangentPullbackToDm hX hX' hS hS').1 =
      ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').1 := by
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X.toSchPseudofunctor) A.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X'.toSchPseudofunctor) A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X'.toSchPseudofunctor) A'.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  exact congrArg (fun pp => (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm))))) hp

private theorem cotangentBaseChange_map_heq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂) (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
      e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) A'.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2)))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (hp : (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm) = (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm)) (hq : (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₁ h₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm) A.base A'.base P.baseMap P.baseComm) = (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₂ h₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm) A.base A'.base (P.transport α β e₂ hcompat).baseMap (P.transport α β e₂ hcompat).baseComm)) :
    (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).map (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₁ h₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm) A.base A'.base P.baseMap P.baseComm)) (Ringed (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm)) (P.totalCechRingedSquare hX hX'.isAlgebraicStack hS hS').choose_spec.choose) =
      cast (congrArg (fun X₁ => (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj X₁ ⟶ (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm))))
        (congrArg (fun pp => ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed pp)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm))))) hp).symm) ((unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source hX')).map (ringedToposCotangentBaseChange (Ringed (relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (Ringed (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)) (Ringed (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₂ h₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm) A.base A'.base (P.transport α β e₂ hcompat).baseMap (P.transport α β e₂ hcompat).baseComm)) (Ringed (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm)) ((P.transport α β e₂ hcompat).totalCechRingedSquare hX hX'.isAlgebraicStack hS hS').choose_spec.choose)) := by
  have βP := (P.totalCechRingedSquare hX hX'.isAlgebraicStack hS
    hS').choose_spec.choose_spec
  have βt := ((P.transport α β e₂ hcompat).totalCechRingedSquare hX
    hX'.isAlgebraicStack hS hS').choose_spec.choose_spec
  have hkheq := cotangentBaseChange_heq_of_beta_eq hX hX' hS hS'
    (w₁ := (P.totalCechRingedSquare hX hX'.isAlgebraicStack hS hS').choose)
    (w₂ := ((P.transport α β e₂ hcompat).totalCechRingedSquare hX
      hX'.isAlgebraicStack hS hS').choose) hp hq βP βt
  have hcast := cotangentBaseChange_cast_eq_of_heq hX hX' hS hS' hp hkheq
  exact cotangentBaseChange_map_cast_eq hX hX' hS hS' hp hcast

private theorem cotangentPullbackToDm_snd_heq
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂) (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
      e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (hp : (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₁ g₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm) A.source A'.source P.sourceMap P.sourceComm) = (relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g₂ g₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm) A.source A'.source (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm)) (hq : (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₁ h₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm) A.base A'.base P.baseMap P.baseComm) = (relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h₂ h₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm) A.base A'.base (P.transport α β e₂ hcompat).baseMap (P.transport α β e₂ hcompat).baseComm)) :
    HEq (P.cotangentPullbackToDm hX hX' hS hS').2
      ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').2 := by
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X.toSchPseudofunctor) A.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X'.toSchPseudofunctor) A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X'.toSchPseudofunctor) A'.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hmapcast := cotangentBaseChange_map_heq hX hX' hS hS' P α β e₂ hcompat hp hq
  exact (heq_of_eq hmapcast).trans (cast_heq _ _)


/-- Transporting a presentation map along invertible 2-cells on the horizontal
stack morphisms does not change its Čech source model: the two source objects
are isomorphic compatibly with their maps to the target cotangent object. -/
theorem RelativeDmCotangentPresentationMap.cotangentPullbackToDm_transport
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁}
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂) (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
      e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    ∃ iso : (P.cotangentPullbackToDm hX hX' hS hS').1 ≅
        ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').1,
      iso.hom ≫ ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').2 =
        (P.cotangentPullbackToDm hX hX' hS hS').2 := by
  have hp := RelativeDmCotangentPresentationMap.relativeCechSquareSourceMap_transport
    hX hX'.isAlgebraicStack P α β e₂ hcompat
  have hq := RelativeDmCotangentPresentationMap.relativeCechSquareBaseMap_transport
    hS hS' P α β e₂ hcompat
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X.toSchPseudofunctor) A.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X'.toSchPseudofunctor) A'.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
        (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (𝟙 X'.toSchPseudofunctor) A'.source.map)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack
            (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') A'.source n).1.2))))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hfst := cotangentPullbackToDm_fst_eq hX hX' hS hS' P α β e₂ hcompat hp
  refine ⟨eqToIso hfst, ?_⟩
  have hheq : HEq (P.cotangentPullbackToDm hX hX' hS hS').2
      ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').2 :=
    cotangentPullbackToDm_snd_heq hX hX' hS hS' P α β e₂ hcompat hp hq
  have hcast : cast (congrArg (fun K => K ⟶ A'.cotangentObject hX' hS')
        hfst) (P.cotangentPullbackToDm hX hX' hS hS').2 =
      ((P.transport α β e₂ hcompat).cotangentPullbackToDm hX hX' hS hS').2 :=
    eq_of_heq ((cast_heq _ _).trans hheq)
  rw [← hcast, show cast (congrArg (fun K => K ⟶ A'.cotangentObject hX' hS')
        hfst) (P.cotangentPullbackToDm hX hX' hS hS').2 =
      eqToHom hfst.symm ≫
        (P.cotangentPullbackToDm hX hX' hS hS').2 from
    CategoryTheory.congrArg_cast_hom_left _ _, (show (eqToIso hfst).hom = eqToHom hfst from rfl), ← Category.assoc, eqToHom_trans,
    show hfst.trans hfst.symm =
      Eq.refl _ from proof_irrel _ _]
  simp

end HodgeAtoms.Stack
