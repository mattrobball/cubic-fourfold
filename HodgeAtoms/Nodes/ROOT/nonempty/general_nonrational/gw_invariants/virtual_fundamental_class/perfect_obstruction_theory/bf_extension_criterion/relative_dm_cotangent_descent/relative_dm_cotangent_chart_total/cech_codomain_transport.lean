module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Transport along the target algebraic-space model equivalence gives
mutually inverse maps between the fibre product with the target Čech level
and the fibre product with its model, compatible with both projections. -/
@[blueprint "cech_codomain_transport"]
theorem cechCodomainTransport
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (P : TauCeti.Stack.twoFiberProduct.{u + 1, u} f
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
      (Q : TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))),
      Nonempty (P ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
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
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))) ∧
      Nonempty (P ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≫
        (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.hom) ∧
      Nonempty (Q ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))) ∧
      Nonempty (Q ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          ((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
                (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≫
        (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.inv) ∧
      Nonempty (P ≫ Q ≅ 𝟙 _) ∧
      Nonempty (Q ≫ P ≅ 𝟙 _) := by
  -- Q moves the right leg along the model equivalence inverse, with the identity triangle.
  -- P is its bicategorical inverse. Projection laws for Q are the mapRight projections;
  -- those for P are the same laws whiskered by the counit, cancelling the inverse leg
  -- with the equivalence counit.
  let M := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) A.base n).1.2
  let qV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
        (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)
  let e : M.inv ≫ qV ≅ M.inv ≫ qV := Iso.refl _
  let Q := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} f M.inv e
  have hQfst : Q ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qV ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (M.inv ≫ qV) :=
    TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} f M.inv e
  have hQsnd : Q ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qV ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (M.inv ≫ qV) ≫ M.inv :=
    TauCeti.Stack.twoFiberProduct.mapRightCompSnd.{u + 1, u} f M.inv e
  have qAppEquiv (a) : ((Q.app a).toFunctor).IsEquivalence :=
    letI : ((M.inv.app a).toFunctor).IsEquivalence :=
      CategoryTheory.Bicategory.Equivalence.isEquivalence_inv_app M a
    TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} f M.inv e a
  let E := by
    haveI : ∀ a, ((Q.app a).toFunctor).IsEquivalence := qAppEquiv
    exact CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Q
  let P := E.inv
  refine ⟨P, Q, ?_, ?_, ⟨hQfst⟩, ⟨hQsnd⟩, ⟨E.counit⟩, ⟨E.unit.symm⟩⟩
  · exact ⟨whiskerLeftIso P hQfst.symm ≪≫
      (associator P Q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qV)).symm ≪≫
      whiskerRightIso E.counit (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qV) ≪≫
      leftUnitor (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qV)⟩
  · let sndPi := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (M.inv ≫ qV)
    let sndQV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qV
    exact ⟨(rightUnitor (P ≫ sndPi)).symm ≪≫
      whiskerLeftIso (P ≫ sndPi) M.counit.symm ≪≫
      (associator (P ≫ sndPi) M.inv M.hom).symm ≪≫
      whiskerRightIso (associator P sndPi M.inv) M.hom ≪≫
      whiskerRightIso (whiskerLeftIso P hQsnd.symm) M.hom ≪≫
      whiskerRightIso (associator P Q sndQV).symm M.hom ≪≫
      whiskerRightIso (whiskerRightIso E.counit sndQV) M.hom ≪≫
      whiskerRightIso (leftUnitor sndQV) M.hom⟩

end HodgeAtoms.Stack
