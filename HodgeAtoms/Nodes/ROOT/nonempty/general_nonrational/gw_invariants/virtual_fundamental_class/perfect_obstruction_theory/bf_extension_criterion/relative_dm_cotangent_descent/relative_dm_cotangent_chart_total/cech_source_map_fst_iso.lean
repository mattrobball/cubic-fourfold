module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The first projection of the transported level map is the source model
inverse followed by the first projection of the source level. -/
@[blueprint "cech_source_map_fst_iso"]
theorem cechSourceMap_fst_iso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ)
    (r : (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨n⟩ ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)))
    (P : TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)))
    (hr_fst : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map))
    (hPfst : P ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))) :
    Nonempty ((((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫ r) ≫ P) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
      (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map)) :=
  ⟨(α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ hPfst ≪≫
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ hr_fst⟩

end HodgeAtoms.Stack
