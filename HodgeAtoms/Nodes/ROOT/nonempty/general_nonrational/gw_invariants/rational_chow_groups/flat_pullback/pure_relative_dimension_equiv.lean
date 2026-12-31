module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local instance strongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Pure relative dimension of a morphism of pseudofunctors on schemes is invariant under
postcomposition with the hom component of a bicategorical equivalence. -/
theorem isPureRelativeDimensionDMStacks_vcomp_equivalence_hom
    {X Y Z : SchPseudofunctor.{u}} (f : X.StrongTrans Y)
    (e : Bicategory.Equivalence Y Z) (n : ℕ)
    (hf : IsPureRelativeDimensionDMStacks f n) :
    IsPureRelativeDimensionDMStacks (f ≫ e.hom) n := by
  classical
  intro T t
  let t' : (schemeStack T).toSchPseudofunctor ⟶ Y := t ≫ e.inv
  let Y₁ : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} e.hom t
  let Yfst : Y₁ ⟶ Y := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} e.hom t
  let Ysnd : Y₁ ⟶ (schemeStack T).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.hom t
  let isoY : Yfst ≫ e.hom ≅ Ysnd ≫ t :=
    TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} e.hom t
  let e' : Yfst ≅ Ysnd ≫ t' :=
    (ρ_ Yfst).symm ≪≫ Bicategory.whiskerLeftIso Yfst e.unit ≪≫
      (α_ Yfst e.hom e.inv).symm ≪≫ Bicategory.whiskerRightIso isoY e.inv ≪≫
      (α_ Ysnd t e.inv)
  let C : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f Yfst
  let A : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t'
  let B : SchPseudofunctor.{u} := TauCeti.Stack.twoFiberProduct.{u + 1, u} (f ≫ e.hom) t
  let P : C ⟶ B := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} e.hom t f
  let M : C ⟶ A := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} f Ysnd e'
  have hPapp : ∀ b, (P.app b).toFunctor.IsEquivalence := fun b =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
      e.hom t f b
  have hMapp : ∀ b, (M.app b).toFunctor.IsEquivalence := fun b => by
    haveI hα : (e.hom.app b).toFunctor.IsEquivalence :=
      CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app e b
    haveI hYsnd : (Ysnd.app b).toFunctor.IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app.{u + 1, u} e.hom t b
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} f Ysnd e' b
  haveI hPinst : ∀ b, (P.app b).toFunctor.IsEquivalence := hPapp
  haveI hMinst : ∀ b, (M.app b).toFunctor.IsEquivalence := hMapp
  let P_eqv : Bicategory.Equivalence C B :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (η := P)
  let M_eqv : Bicategory.Equivalence C A :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (η := M)
  let Ψ : Bicategory.Equivalence A B := M_eqv.symm.trans P_eqv
  let sndC : C ⟶ Y₁ :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f Yfst
  let S : C ⟶ (schemeStack T).toSchPseudofunctor := sndC ≫ Ysnd
  have hP_snd : P ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t ≅ S := by
    exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (f ≫ e.hom) t
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f Yfst) S
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso.{u + 1, u} e.hom t f)
  have hM_snd : M ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t' ≅ S := by
    exact TauCeti.Stack.twoFiberProduct.mapRightCompSnd.{u + 1, u} f Ysnd e'
  have hM_counit : M_eqv.inv ≫ M ≅ 𝟙 A := M_eqv.counit
  have hΨ_hom : Ψ.hom = M_eqv.inv ≫ P := rfl
  have hΨ : Ψ.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t' := by
    rw [hΨ_hom]
    exact (α_ M_eqv.inv P (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t)) ≪≫
      Bicategory.whiskerLeftIso M_eqv.inv hP_snd ≪≫
      Bicategory.whiskerLeftIso M_eqv.inv hM_snd.symm ≪≫
      (α_ M_eqv.inv M (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t')).symm ≪≫
      Bicategory.whiskerRightIso hM_counit (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t') ≪≫
      λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t')
  have hΨ_inv : Ψ.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t' ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t := by
    exact Bicategory.whiskerLeftIso Ψ.inv hΨ.symm ≪≫
      (α_ Ψ.inv Ψ.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t)).symm ≪≫
      Bicategory.whiskerRightIso Ψ.counit
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t) ≪≫
      λ_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ e.hom) t)
  have hΨ_symm_hom : Ψ.symm.hom = Ψ.inv := rfl
  constructor
  · obtain ⟨U, p', hp'E, hp'S⟩ := (hf T t').1
    refine ⟨U, p' ≫ Ψ.hom, ?_, ?_⟩
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) Ψ p').mp hp'E
    · exact (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective) Ψ p').mp
        hp'S
  · intro U p hpE hpS
    let p' : (schemeStack U).toSchPseudofunctor ⟶ A := p ≫ Ψ.inv
    have hp'E : IsRepresentableWith (HoldsViaSome @Etale) p' := by
      have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
        Ψ.symm p).mp hpE
      exact h
    have hp'S : IsRepresentableWith (HoldsViaSome @Surjective) p' := by
      have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective)
        Ψ.symm p).mp hpS
      exact h
    have hpure := (hf T t').2 U p' hp'E hp'S
    have hEq1 : p' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t' =
        p ≫ (Ψ.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t') :=
      strongTrans_vcomp_assoc p Ψ.inv (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t')
    have hEq2 :=
      preimage_homOfStrongTrans_eq_of_iso (Bicategory.whiskerLeftIso p hΨ_inv)
    have heq := (congrArg (fun m => yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
      (Y := yoneda.obj T) m)) hEq1).trans hEq2
    exact heq ▸ hpure

end HodgeAtoms.Stack

