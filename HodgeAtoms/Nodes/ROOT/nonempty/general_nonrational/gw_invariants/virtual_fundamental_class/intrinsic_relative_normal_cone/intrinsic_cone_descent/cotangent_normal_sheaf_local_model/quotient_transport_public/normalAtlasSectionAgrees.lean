module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v





/-- Compatibility predicate for a chosen morphism from `T` to the torsor carrier of
`sliceExtensionTotalComparison (quotientSlice A C)` at `(T.left, atlas(x))`: after
transport along the comparison image of the atlas-to-slice-extension identification
(via `normalQuotientCarrierMap`) and through the chosen torsor trivialization, its
underlying scheme morphism equals that of the section induced by the group unit of `A`
and `𝟙 T`. -/
def normalAtlasSectionAgrees {U : Scheme.{schemeLevel}} {A C : Over U} [GrpObj A] [ModObj A C]
    [IsAffineHom A.hom]
    (atlas : (schemeStack C.left).toSchPseudofunctor ⟶
      (quotientStackOver A C).X.toSchPseudofunctor)
    (T : Over U) (x : T ⟶ C) (E : QuotientStackObj A C T)
    (trivialization : E.E ≅ A ⊗ T)
    (e : (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩ ≅
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk T.hom E)
    (chosenSection : T ⟶ ((sliceExtensionTotalComparison (quotientSlice A C)).obj
      ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩).fiber.E) : Prop :=
  let Q := sliceExtensionTotalComparison (quotientSlice A C)
  let incl := Pseudofunctor.CoGrothendieck.ι (quotientStackOver A C).X.toSchPseudofunctor T.left
  chosenSection.left ≫ (normalQuotientCarrierMap (Q.map (incl.map e.hom))).left ≫
      trivialization.hom.left =
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit T ≫ η[A]) (𝟙 T)).left







end HodgeAtoms.Stack

