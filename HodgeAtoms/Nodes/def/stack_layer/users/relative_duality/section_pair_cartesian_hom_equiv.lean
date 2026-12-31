module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Evaluation at a cartesian section pair `s` identifies morphisms out of the
section-pair sheaf `P_{f,V}` with sections over `U`. -/
@[blueprint "section_pair_cartesian_hom_equiv"]
theorem sectionPair_cartesian_homEquiv {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective
        (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s))
    (H : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :
    ∃ e : ((sectionPairFunctor f hX hY).obj V ⟶ H) ≃ H.obj.obj (op U),
      ∀ α, e α = α.hom.app (op U) s := by
  classical
  let J := etaleTopology Y.toSchPseudofunctor
  let Ppres := sectionPairPresheaf f V hX hY
  let P : Sheaf J (Type (u + 1)) := (sectionPairFunctor f hX hY).obj V
  let θ : uliftYoneda.{u + 1}.obj U ⟶ (sheafToPresheaf J (Type (u + 1))).obj P :=
    uliftYonedaEquiv.{u + 1}.symm s
  have hθapp : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : W ⟶ U),
      θ.app (op W) (ULift.up a) = Ppres.map a.op s := by
    intro W a
    simp only [θ]
    rfl
  have hθbij : ∀ W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ,
      Function.Bijective (θ.app W) := by
    intro W
    have hfun : (fun y : (uliftYoneda.{u + 1}.obj U).obj W =>
        θ.app W y) = (fun a : W.unop ⟶ U => Ppres.map a.op s) ∘ ULift.down := by
      funext ⟨a⟩
      exact hθapp W.unop a
    rw [show (θ.app W : (uliftYoneda.{u + 1}.obj U).obj W → Ppres.obj W) =
      (fun y => θ.app W y) from rfl, hfun]
    exact (hcart W.unop).comp Equiv.ulift.bijective
  haveI hθiso : IsIso θ := by
    haveI : ∀ W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ, IsIso (θ.app W) :=
      fun W => (CategoryTheory.isIso_iff_bijective _).mpr (hθbij W)
    exact NatIso.isIso_of_isIso_app θ
  let adj := sheafificationAdjunction J (Type (u + 1))
  let ψ : (uliftYoneda.{u + 1} ⋙ presheafToSheaf J (Type (u + 1))).obj U ⟶ P :=
    (adj.homEquiv (uliftYoneda.{u + 1}.obj U) P).symm θ
  haveI hψiso : IsIso ψ := by
    have hEq : ψ = (presheafToSheaf J (Type (u + 1))).map θ ≫ adj.counit.app P := by
      show (adj.homEquiv (uliftYoneda.{u + 1}.obj U) P).symm θ = _
      exact adj.homEquiv_counit _ _ θ
    rw [hEq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ θ)
      (isIso_sheafificationAdjunction_counit P)
  let e1 : (P ⟶ H) ≃ ((uliftYoneda.{u + 1} ⋙ presheafToSheaf J (Type (u + 1))).obj U ⟶ H) :=
    { toFun := fun α => ψ ≫ α
      invFun := fun β => inv ψ ≫ β
      left_inv := fun α => by
        show inv ψ ≫ (ψ ≫ α) = α
        rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      right_inv := fun β => by
        show ψ ≫ (inv ψ ≫ β) = β
        rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp] }
  let e : (P ⟶ H) ≃ H.obj.obj (op U) :=
    e1.trans ((adj.homEquiv (uliftYoneda.{u + 1}.obj U) H).trans uliftYonedaEquiv.{u + 1})
  have hEval : ∀ α : P ⟶ H, e α = α.hom.app (op U) s := by
    intro α
    change uliftYonedaEquiv.{u + 1} (adj.homEquiv _ _ (ψ ≫ α)) = α.hom.app (op U) s
    rw [Adjunction.homEquiv_naturality_right]
    rw [show adj.homEquiv _ _ ψ = θ from Equiv.apply_symm_apply _ _]
    rw [uliftYonedaEquiv_comp]
    rw [show uliftYonedaEquiv.{u + 1} θ = s from Equiv.apply_symm_apply _ _]
    rfl
  refine ⟨⟨fun α => α.hom.app (op U) s, e.symm, ?_, ?_⟩, fun α => rfl⟩
  · intro α
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hEval α).symm
  · intro x
    show (e.symm x).hom.app (op U) s = x
    rw [← hEval (e.symm x), e.apply_symm_apply]

end HodgeAtoms.Stack
