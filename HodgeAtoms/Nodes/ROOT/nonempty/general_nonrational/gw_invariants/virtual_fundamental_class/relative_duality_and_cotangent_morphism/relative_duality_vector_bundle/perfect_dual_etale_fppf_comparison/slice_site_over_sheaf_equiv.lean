module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- The canonical diagonal section at the sheafified representable `Uhat` of `U`:
the over-morphism from the terminal object of the over category of `Uhat` to the
object obtained by applying `CategoryTheory.toOver Uhat` to `Uhat`, induced by the
diagonal map `Uhat -> Uhat x Uhat` in the sheaf topos. -/
def chartDiagonalSection (U : C) :
    ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⟶
      (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
  (Over.mkIdTerminal.from _) ≫ Over.homMk (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)) (by
    show CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _
    simp)

private noncomputable def sliceSiteOverSheafFunctor (U : C) :
    Sheaf (J.over U) (Type w) ⥤
      Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
  sheafToPresheaf (J.over U) (Type w) ⋙
    (TauCeti.overYonedaEquivPresheafOver U).inverse ⋙
    Over.post (X := yoneda.obj U) (presheafToSheaf J (Type w))

private noncomputable def taucetiFunctorIsoFiber (U : C) :
    (TauCeti.overYonedaEquivPresheafOver U).functor ≅
      Stacks.CategoryTheory.OverShriek.fiberFunctor (𝟙 (yoneda.obj U)) :=
  NatIso.ofComponents
    (fun T => NatIso.ofComponents
      (fun Y => Equiv.toIso
        (⟨fun p => ⟨p.val, p.prop.app.trans (yonedaEquiv_yoneda_map _)⟩,
          fun p => ⟨p.val, ⟨p.prop.trans (yonedaEquiv_yoneda_map _).symm⟩⟩,
          fun p => Subtype.ext rfl,
          fun p => Subtype.ext rfl⟩ :
          CategoryTheory.OverPresheafAux.OverArrows T.hom (yoneda.map Y.unop.hom) ≃
            {s : T.left.obj (op Y.unop.left) //
              T.hom.app (op Y.unop.left) s = Y.unop.hom}))
      (by
        intro Y Z f
        ext p
        exact Subtype.ext rfl))
    (by
      intro T T' ε
      ext Y p
      exact Subtype.ext rfl)

private noncomputable def sliceFunctorIsoProvider (U : C) :
    sliceSiteOverSheafFunctor (J := J) U ≅
      Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J :=
  show sheafToPresheaf (J.over U) (Type w) ⋙
        (TauCeti.overYonedaEquivPresheafOver U).inverse ⋙
        Over.post (presheafToSheaf J (Type w)) ≅
      sheafToPresheaf (J.over U) (Type w) ⋙
        Stacks.CategoryTheory.OverShriek.presheafFunctorToOver ⋙
        Over.post (presheafToSheaf J (Type w)) from
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight
        (Iso.isoInverseOfIsoFunctor
          (G := TauCeti.overYonedaEquivPresheafOver U)
          (G' := (Stacks.CategoryTheory.OverShriek.presheafEquivalence (U := U)).symm)
          (taucetiFunctorIsoFiber U)) _)

private theorem sliceSiteOverSheafFunctor_isEquivalence (U : C) :
    (sliceSiteOverSheafFunctor (J := J) U).IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (sliceFunctorIsoProvider (J := J) U)).2
    inferInstance

private theorem sliceSiteOverSheafFunctor_comparison (U : C) :
    Nonempty ((J.overPullback (Type w) U) ⋙ sliceSiteOverSheafFunctor U ≅
      toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :=
  ⟨Functor.isoWhiskerLeft _ (sliceFunctorIsoProvider (J := J) U) ≪≫
    Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
    Iso.refl _⟩

private theorem sliceSiteOverSheafEquiv_restriction (U : C) :
    Nonempty
      (Σ e : Sheaf (J.over U) (Type w) ≌
          Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)),
        (J.overPullback (Type w) U) ⋙ e.functor ≅ toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
  letI : (sliceSiteOverSheafFunctor (J := J) U).IsEquivalence :=
    sliceSiteOverSheafFunctor_isEquivalence U
  let e := (sliceSiteOverSheafFunctor (J := J) U).asEquivalence
  rcases sliceSiteOverSheafFunctor_comparison U with ⟨h⟩
  exact ⟨⟨e, h⟩⟩

private theorem equivalence_preserves_terminal
    {C D : Type*} [Category C] [Category D] [HasTerminal C] [HasTerminal D]
    (e : C ≌ D) : Nonempty (e.functor.obj (⊤_ C) ≅ ⊤_ D) := by
  let h : IsTerminal (e.functor.obj (⊤_ C)) :=
    (IsTerminal.isTerminalIffObj e.functor (⊤_ C)).1 terminalIsTerminal
  exact ⟨h.uniqueUpToIso terminalIsTerminal⟩

private theorem sliceSiteOverSheafEquiv_section (U : C) :
    ∀ (t : (⊤_ (Sheaf (J.over U) (Type w))) ⟶ (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
      (ht : ∀ (B : Over U) x, (t.hom.app (op B)) x =
              ((sheafificationAdjunction J (Type w)).unit.app
                (yoneda.obj U)).app (op B.left) B.hom),
      ((Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
        (sliceSiteOverSheafFunctor (J := J) U).map t ≫
        (Functor.isoWhiskerLeft _ (sliceFunctorIsoProvider (J := J) U) ≪≫
          Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
            Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
      chartDiagonalSection U := by
  classical
  intro t ht
  have hGen : ∀ (s : (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ⟶
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := U) J).functor.obj
          (⊤_ (Sheaf (J.over U) (Type w))))
      (t : (⊤_ (Sheaf (J.over U) (Type w))) ⟶ (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
      (ht : ∀ (B : Over U) x, (t.hom.app (op B)) x =
              ((sheafificationAdjunction J (Type w)).unit.app
                (yoneda.obj U)).app (op B.left) B.hom),
      (s ≫ (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := U) J).functor.map t ≫
        (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
      chartDiagonalSection U := by
    intro s t ht
    -- The first projection of the transported section is the identity: by the
    -- first-projection lemma for `overPullbackCompSheafFunctorToOverIso` it is
    -- `s.left` followed by the mate of `t` under `j_! ⊣ j^{-1}`, and that
    -- mate, read through `sheafFunctorToOverForgetIso`, is the structure map of
    -- the terminal object of the over category.
    have hClaim :
        (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
            (⊤_ (Sheaf (J.over U) (Type w))) ≫
          ((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
          (⊤_ (Sheaf (J.over U) (Type w)))).hom := by
      have hStep1 :
          (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
              (⊤_ (Sheaf (J.over U) (Type w))) =
            (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := U) J).inv.app
                ((sheafToPresheaf (J.over U) (Type w)).obj
                  (⊤_ (Sheaf (J.over U) (Type w)))) ≫
              ((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                  (⊤_ (Sheaf (J.over U) (Type w)))) := by
        rfl
      have hPhiHom :
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
              (⊤_ (Sheaf (J.over U) (Type w)))).hom =
            (presheafToSheaf J (Type w)).map
              (Stacks.CategoryTheory.OverShriek.presheafToYoneda
                ((sheafToPresheaf (J.over U) (Type w)).obj
                  (⊤_ (Sheaf (J.over U) (Type w))))) := by
        rfl
      apply (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
        (sheafificationAdjunction J (Type w))).homEquiv
        ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))
        ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).injective
      rw [hStep1, hPhiHom]
      change (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
            (sheafificationAdjunction J (Type w))).homEquiv
            ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
          ((((Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := U) J).inv.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
              ((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                  (⊤_ (Sheaf (J.over U) (Type w))))) ≫
            (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) =
        (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
            (sheafificationAdjunction J (Type w))).homEquiv
            ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
          ((presheafToSheaf J (Type w)).map
            (Stacks.CategoryTheory.OverShriek.presheafToYoneda
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))))
      have hInvMate :
          (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
              (sheafificationAdjunction J (Type w))).homEquiv
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))
              ((presheafToSheaf (J.over U) (Type w) ⋙
                (Over.forget U).sheafPullback (Type w) (J.over U) J).obj
                  ((sheafToPresheaf (J.over U) (Type w)).obj
                    (⊤_ (Sheaf (J.over U) (Type w))))))
              ((Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := U) J).inv.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) =
            (((sheafificationAdjunction (J.over U) (Type w)).comp
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J)).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) :=
        Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _
      have hCompUnitA :
          (((sheafificationAdjunction (J.over U) (Type w)).comp
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J)).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) =
            (sheafificationAdjunction (J.over U) (Type w)).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
              (sheafToPresheaf (J.over U) (Type w)).map
                (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                  ((presheafToSheaf (J.over U) (Type w)).obj
                    ((sheafToPresheaf (J.over U) (Type w)).obj
                      (⊤_ (Sheaf (J.over U) (Type w)))))) :=
        Adjunction.comp_unit_app _ _ _
      have hCompUnitB :
          (((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
              (sheafificationAdjunction J (Type w))).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) =
            (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
              (Stacks.CategoryTheory.OverShriek.restrict (U := U)).map
                ((sheafificationAdjunction J (Type w)).unit.app
                  (Stacks.CategoryTheory.OverShriek.presheafFunctor.obj
                    ((sheafToPresheaf (J.over U) (Type w)).obj
                      (⊤_ (Sheaf (J.over U) (Type w)))))) :=
        Adjunction.comp_unit_app _ _ _
      simp only [Adjunction.homEquiv_naturality_right]
      rw [hInvMate, hCompUnitA, Adjunction.homEquiv_unit, hCompUnitB]
      have hmateNat :
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
              (⊤_ (Sheaf (J.over U) (Type w))) ≫
            ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
              (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                  ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) = t := by
        have h1 : (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv
              (⊤_ (Sheaf (J.over U) (Type w)))
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).symm t =
            ((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv_counit _ _ t
        calc ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                (⊤_ (Sheaf (J.over U) (Type w))) ≫
              ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                  ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            = ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                (⊤_ (Sheaf (J.over U) (Type w))) ≫
              ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                ((((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv
                    (⊤_ (Sheaf (J.over U) (Type w)))
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).symm t) := by
              rw [h1]
          _ = ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv
                (⊤_ (Sheaf (J.over U) (Type w)))
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
                ((((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv
                    (⊤_ (Sheaf (J.over U) (Type w)))
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).symm t) :=
              (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).homEquiv_unit
                _ _ _).symm
          _ = t := Equiv.apply_symm_apply _ _
      have ht' : ∀ (B : (Over U)ᵒᵖ)
          (x : ((⊤_ (Sheaf (J.over U) (Type w))).obj.obj B)),
          (t.hom.app B) x =
            (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app
              (op B.unop.left)) B.unop.hom :=
        fun B => ht B.unop
      have hInner :
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
              ((presheafToSheaf (J.over U) (Type w)).obj
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
            ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
              (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                  ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                    (⊤_ (Sheaf (J.over U) (Type w)))) ≫
                (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                  ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) =
            ((sheafificationAdjunction (J.over U) (Type w)).counit.app
              (⊤_ (Sheaf (J.over U) (Type w)))) ≫ t := by
        have hnat :
            ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                ((presheafToSheaf (J.over U) (Type w)).obj
                  ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
              ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                  ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                    (⊤_ (Sheaf (J.over U) (Type w))))) =
              ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                  (⊤_ (Sheaf (J.over U) (Type w)))) ≫
                ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                  (⊤_ (Sheaf (J.over U) (Type w))) :=
          (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.naturality
            ((sheafificationAdjunction (J.over U) (Type w)).counit.app
              (⊤_ (Sheaf (J.over U) (Type w))))).symm
        rw [Functor.map_comp, ← Category.assoc, hnat, Category.assoc, hmateNat]
      have hRHS :
          (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (Stacks.CategoryTheory.OverShriek.restrict (U := U)).map
              ((sheafificationAdjunction J (Type w)).unit.app
                (Stacks.CategoryTheory.OverShriek.presheafFunctor.obj
                  ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                ((presheafToSheaf J (Type w)).map
                  (Stacks.CategoryTheory.OverShriek.presheafToYoneda
                    ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))))) =
            t.hom := by
        have hnat : ∀ (X : C) (f : X ⟶ U)
            (s : ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))).obj
              (op (Over.mk f))),
            (((toSheafify J (Stacks.CategoryTheory.OverShriek.presheafFunctor.obj
                  ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
                (sheafifyMap J (Stacks.CategoryTheory.OverShriek.presheafToYoneda
                  ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))))).app
                (op X)) ⟨f, s⟩) =
              ((toSheafify J (yoneda.obj U)).app (op X)) f := by
          intro X f s
          have h := congrFun (congrArg (fun α => α.app (op X))
            (toSheafify_naturality J
              (Stacks.CategoryTheory.OverShriek.presheafToYoneda
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))))) ⟨f, s⟩
          exact h.symm
        ext B s
        change ((sheafifyMap J (Stacks.CategoryTheory.OverShriek.presheafToYoneda
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))))).app
              (op B.unop.left))
            (((toSheafify J (Stacks.CategoryTheory.OverShriek.presheafFunctor.obj
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))))).app
                (op B.unop.left)) ⟨B.unop.hom, s⟩) =
          t.hom.app B s
        exact (hnat B.unop.left B.unop.hom s).trans (ht' B s).symm
      have hGB : ∀ {A B : Sheaf J (Type w)} (g : A ⟶ B),
          (sheafToPresheaf J (Type w) ⋙ Stacks.CategoryTheory.OverShriek.restrict (U := U)).map g =
            (sheafToPresheaf (J.over U) (Type w)).map
              (((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map g) :=
        fun g => rfl
      have hTri :
          (sheafificationAdjunction (J.over U) (Type w)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                (⊤_ (Sheaf (J.over U) (Type w)))) =
            𝟙 _ :=
        (sheafificationAdjunction (J.over U) (Type w)).right_triangle_components _
      simp only [hGB]
      have step1 :
          (((sheafificationAdjunction (J.over U) (Type w)).unit.app
                ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
              (sheafToPresheaf (J.over U) (Type w)).map
                (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                  ((presheafToSheaf (J.over U) (Type w)).obj
                    ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                  ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                    (⊤_ (Sheaf (J.over U) (Type w))))))) ≫
          (sheafToPresheaf (J.over U) (Type w)).map
            (((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
              (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                  ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))
          = (sheafificationAdjunction (J.over U) (Type w)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                  ((presheafToSheaf (J.over U) (Type w)).obj
                    ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
                ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                  (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                      ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                        (⊤_ (Sheaf (J.over U) (Type w)))) ≫
                    (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                      ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                        ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))) := by
        simp only [Category.assoc, ← Functor.map_comp]
      have step2 :
          (sheafificationAdjunction (J.over U) (Type w)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).unit.app
                  ((presheafToSheaf (J.over U) (Type w)).obj
                    ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫
                ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).map
                  (((Over.forget U).sheafPullback (Type w) (J.over U) J).map
                      ((sheafificationAdjunction (J.over U) (Type w)).counit.app
                        (⊤_ (Sheaf (J.over U) (Type w)))) ≫
                    (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                      ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                        ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))
          = (sheafificationAdjunction (J.over U) (Type w)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((sheafificationAdjunction (J.over U) (Type w)).counit.app
                  (⊤_ (Sheaf (J.over U) (Type w)))) ≫ t) := by
        rw [hInner]
      have step3 :
          (sheafificationAdjunction (J.over U) (Type w)).unit.app
              ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
            (sheafToPresheaf (J.over U) (Type w)).map
              (((sheafificationAdjunction (J.over U) (Type w)).counit.app
                  (⊤_ (Sheaf (J.over U) (Type w)))) ≫ t) =
          t.hom := by
        simp [hTri]
      exact step1.trans (step2.trans (step3.trans hRHS.symm))
    have hChartFst :
        ((Iso.refl (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫ CartesianMonoidalCategory.fst _ _ =
          CartesianMonoidalCategory.fst
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
      simp only [Iso.refl_hom, NatTrans.id_app, Over.id_left]
      exact Category.id_comp _
    have hFst :
        (s ≫ (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := U) J).functor.map t ≫
            (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
              Iso.refl _).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫ CartesianMonoidalCategory.fst _ _ =
          (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
      have hfst := Stacks.CategoryTheory.OverShriek.left_overPullbackCompSheafFunctorToOverIso_hom_app_comp_fst
        (U := U) (J := J) ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      have htrans :
          ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := U) J ≪≫
              Iso.refl _).hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
            (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := U) J).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
            (Iso.refl (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := rfl
      have stepA :
          (s ≫ (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := U) J).functor.map t ≫
              (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := U) J ≪≫
                Iso.refl _).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫ CartesianMonoidalCategory.fst _ _ =
            s.left ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
              ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := U) J).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
              ((Iso.refl (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫ CartesianMonoidalCategory.fst _ _ := by
        simp only [Stacks.CategoryTheory.OverShriek.sheafEquivalence_functor, Over.comp_left, htrans]
        rfl
      have stepB :
          s.left ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
              ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := U) J).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
              ((Iso.refl (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫ CartesianMonoidalCategory.fst _ _ =
            s.left ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        rw [hChartFst, hfst]
      have hnat' :
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
            (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
              ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
            (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
              (⊤_ (Sheaf (J.over U) (Type w))) ≫
              ((Over.forget U).sheafPullback (Type w) (J.over U) J).map t := by
        simpa using (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.naturality t
      have stepC :
          s.left ≫
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
            s.left ≫
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                (⊤_ (Sheaf (J.over U) (Type w))) ≫
              ((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        have hinner :
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t).left ≫
                ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                  ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
                  ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                  (⊤_ (Sheaf (J.over U) (Type w))) ≫
                (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                  ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                    ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
          rw [← Category.assoc, hnat', Category.assoc]
        exact congrArg (s.left ≫ ·) hinner
      have stepD :
          s.left ≫
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                (⊤_ (Sheaf (J.over U) (Type w))) ≫
              ((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
              ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
            (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
        have hinner2 :
            (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := U) J).hom.app
                (⊤_ (Sheaf (J.over U) (Type w))) ≫
              (((Over.forget U).sheafPullback (Type w) (J.over U) J).map t ≫
                ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app
                  ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
                (⊤_ (Sheaf (J.over U) (Type w)))).hom := by
          rw [hClaim]
        exact (congrArg (s.left ≫ ·) hinner2).trans (Over.w s)
      exact stepA.trans (stepB.trans (stepC.trans stepD))
    have hSnd : ∀ f : ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ⟶
          (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)),
        f.left ≫ CartesianMonoidalCategory.snd _ _ =
          (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom :=
      fun f => Over.w f
    have hFromLeft :
        (Over.mkIdTerminal.from
          (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))))).left =
          (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
      simpa using Over.w (Over.mkIdTerminal.from
        (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))))
    have hDiagFst : (chartDiagonalSection (J := J) U).left ≫ CartesianMonoidalCategory.fst _ _ =
          (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom := by
      dsimp only [chartDiagonalSection, Over.comp_left]
      rw [hFromLeft]
      change ((⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom ≫
          CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)) ≫ CartesianMonoidalCategory.fst _ _ =
        (⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).hom
      simp
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact hFst.trans hDiagFst.symm
    · exact (hSnd _).trans (hSnd _).symm
  have hOver := hGen ((Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
      (sliceFunctorIsoProvider (J := J) U).hom.app (⊤_ (Sheaf (J.over U) (Type w)))) t ht
  have hnat := (sliceFunctorIsoProvider (J := J) U).hom.naturality t
  have hκ : (Functor.isoWhiskerLeft _ (sliceFunctorIsoProvider (J := J) U) ≪≫
          Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
            Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      (sliceFunctorIsoProvider (J := J) U).hom.app
          ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := rfl
  rw [hκ]
  calc (Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
        (sliceSiteOverSheafFunctor (J := J) U).map t ≫
        ((sliceFunctorIsoProvider (J := J) U).hom.app
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
      = (Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
        (((sliceSiteOverSheafFunctor (J := J) U).map t ≫
          (sliceFunctorIsoProvider (J := J) U).hom.app
            ((J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
          (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
        simp only [Category.assoc]
    _ = (Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
        (((sliceFunctorIsoProvider (J := J) U).hom.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
          (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map t) ≫
          (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
        rw [hnat]
    _ = ((Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)))).inv ≫
          (sliceFunctorIsoProvider (J := J) U).hom.app (⊤_ (Sheaf (J.over U) (Type w)))) ≫
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := U) J).functor.map t ≫
        (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
          Iso.refl _).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
        simp only [Category.assoc, Stacks.CategoryTheory.OverShriek.sheafEquivalence_functor]
    _ = chartDiagonalSection U := hOver


/-- The slice sheaf topos over the sheafified representable of `U` is equivalent to the
over category of that sheaf. Moreover the equivalence carries the slice pullback functor
to `CategoryTheory.toOver` applied to the sheafified representable of `U`, the terminal
sheaf to the terminal over object, and
the canonical section of the restricted chart sheaf (the morphism from the terminal
slice sheaf whose components are the sheafification units of the arrows into `U`) to
the diagonal section: both projections of the transported section are identities. -/
@[blueprint "slice_site_over_sheaf_equiv"]
theorem sliceSiteOverSheafEquiv (U : C) :
    Nonempty
      (∃ (e : Sheaf (J.over U) (Type w) ≌
            Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        (κ : (J.overPullback (Type w) U) ⋙ e.functor ≅ toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        (hTop : e.functor.obj (⊤_ (Sheaf (J.over U) (Type w))) ≅
            ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))),
          ∀ (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
              (J.overPullback (Type w) U).obj
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
            (ht : ∀ (B : Over U) x, (t.hom.app (op B)) x =
              ((sheafificationAdjunction J (Type w)).unit.app
                (yoneda.obj U)).app (op B.left) B.hom),
            (hTop.inv ≫ e.functor.map t ≫ κ.hom.app
                ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
            chartDiagonalSection U) :=
  ⟨(@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U)),
    (Functor.isoWhiskerLeft _ (sliceFunctorIsoProvider (J := J) U) ≪≫
          Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
            Iso.refl _),
    Classical.choice (equivalence_preserves_terminal (@Functor.asEquivalence _ _ _ _ (sliceSiteOverSheafFunctor (J := J) U)
            (sliceSiteOverSheafFunctor_isEquivalence U))), by
      intro t ht
      exact sliceSiteOverSheafEquiv_section (J := J) U t ht⟩

end HodgeAtoms.Stack
