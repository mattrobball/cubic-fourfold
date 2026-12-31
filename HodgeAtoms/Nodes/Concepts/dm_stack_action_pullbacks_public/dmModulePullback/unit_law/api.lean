module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Expanded form of `twoTermUnitLaw` with both `dmModulePullbackCongr` factors rewritten to
`eqToHom` and with the projection typed with codomain `X`. -/
theorem twoTermUnitLaw_expanded
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M)
    (hunit : twoTermUnitLaw S G hX action hProd lin)
    (h_snd : Pseudofunctor.StrongTrans.vcomp (H := X.toSchPseudofunctor) action.unitMap
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    (dmModulePullbackId hX).inv.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) h_snd.symm) ≫
      (dmModulePullbackComp action.unitMap
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd hX).inv.app M ≫
      (dmModulePullback action.unitMap hProd hX).map lin.hom ≫
      (dmModulePullbackComp action.unitMap action.smul hX hProd hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) action.one_smul) ≫
      (dmModulePullbackId hX).hom.app M = 𝟙 M := by
  have dmModulePullbackCongr_hom_app_gen :
      ∀ {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
        (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g')
        {hCZ hCZ_M : (etaleTopology Z.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY : (etaleTopology Y.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ_M)),
        @NatTrans.app
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ))
          _
          (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
          _
          (dmModulePullback g hZ hY) (dmModulePullback g' hZ hY)
          (@Iso.hom
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Z.toSchPseudofunctor) hCZ) ⥤
             SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
            _
            (dmModulePullback g hZ hY) (dmModulePullback g' hZ hY)
            (dmModulePullbackCongr hZ hY h))
          N =
          @eqToHom
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing Y.toSchPseudofunctor) hCY))
            _ _ _
            (congrArg (fun k => (dmModulePullback k hZ hY).obj N) h) := by
    intro Y Z g g' hZ hY h hCZ hCZ_M hCY N
    subst h
    rw [dmModulePullbackCongr_def]
    simp
  have comp7_replace_2_6 :
      ∀ {C : Type (u + 2)} {inst : CategoryStruct.{u + 1} C}
        {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : C}
        {f₁ : A₁ ⟶ A₂} {f₂ f₂' : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅}
        {f₅ : A₅ ⟶ A₆} {f₆ f₆' : A₆ ⟶ A₇} {f₇ : A₇ ⟶ A₈} {rhs : A₁ ⟶ A₈},
        @CategoryStruct.comp C inst _ _ _ f₁
          (@CategoryStruct.comp C inst _ _ _ f₂
            (@CategoryStruct.comp C inst _ _ _ f₃
              (@CategoryStruct.comp C inst _ _ _ f₄
                (@CategoryStruct.comp C inst _ _ _ f₅
                  (@CategoryStruct.comp C inst _ _ _ f₆ f₇))))) = rhs →
        f₂ = f₂' → f₆ = f₆' →
        @CategoryStruct.comp C inst _ _ _ f₁
          (@CategoryStruct.comp C inst _ _ _ f₂'
            (@CategoryStruct.comp C inst _ _ _ f₃
              (@CategoryStruct.comp C inst _ _ _ f₄
                (@CategoryStruct.comp C inst _ _ _ f₅
                  (@CategoryStruct.comp C inst _ _ _ f₆' f₇))))) = rhs := by
    intro C inst A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ f₁ f₂ f₂' f₃ f₄ f₅ f₆ f₆' f₇ rhs h h2 h6
    rw [← h2, ← h6]
    exact h
  have transport_eq_across_subsingleton :
      ∀ {hC₁ hC₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {A₁ B₁ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)}
        {A₂ B₂ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)}
        {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂},
        HEq A₁ A₂ → HEq B₁ B₂ → HEq f₁ f₂ → HEq g₁ g₂ → f₁ = g₁ → f₂ = g₂ := by
    intro hC₁ hC₂ A₁ B₁ A₂ B₂ f₁ g₁ f₂ g₂ hA hB hf hg h
    cases Subsingleton.elim hC₁ hC₂
    cases eq_of_heq hA
    cases eq_of_heq hB
    cases eq_of_heq hf
    cases eq_of_heq hg
    exact h
  have comp_heq :
      ∀ {hC₁ hC₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {A₁ B₁ D₁ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)}
        {A₂ B₂ D₂ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)}
        {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ D₁} {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ D₂},
        HEq A₁ A₂ → HEq B₁ B₂ → HEq D₁ D₂ → HEq f₁ f₂ → HEq g₁ g₂ →
        HEq (@CategoryStruct.comp _ (@SheafOfModules.instCategory _ _ _
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)).toCategoryStruct _ _ _ f₁ g₁)
            (@CategoryStruct.comp _ (@SheafOfModules.instCategory _ _ _
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)).toCategoryStruct _ _ _ f₂ g₂) := by
    intro hC₁ hC₂ A₁ B₁ D₁ A₂ B₂ D₂ f₁ g₁ f₂ g₂ hA hB hD hf hg
    cases Subsingleton.elim hC₁ hC₂
    cases eq_of_heq hA
    cases eq_of_heq hB
    cases eq_of_heq hD
    cases eq_of_heq hf
    cases eq_of_heq hg
    rfl
  have id_heq :
      ∀ {hC₁ hC₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {A₁ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)}
        {A₂ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)},
        HEq A₁ A₂ →
        HEq (@CategoryStruct.id _ (@SheafOfModules.instCategory _ _ _
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)).toCategoryStruct A₁)
            (@CategoryStruct.id _ (@SheafOfModules.instCategory _ _ _
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)).toCategoryStruct A₂) := by
    intro hC₁ hC₂ A₁ A₂ hA
    cases Subsingleton.elim hC₁ hC₂
    cases eq_of_heq hA
    rfl
  have eqToHom_heq :
      ∀ {hC₁ hC₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {A₁ B₁ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)}
        {A₂ B₂ : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)},
        HEq A₁ A₂ → HEq B₁ B₂ → ∀ (h₁ : A₁ = B₁) (h₂ : A₂ = B₂),
        HEq (@eqToHom (SheafOfModules.{u + 1}
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₁)) _ A₁ B₁ h₁)
            (@eqToHom (SheafOfModules.{u + 1}
              (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hC₂)) _ A₂ B₂ h₂) := by
    intro hC₁ hC₂ A₁ B₁ A₂ B₂ hA hB h₁ h₂
    cases Subsingleton.elim hC₁ hC₂
    cases eq_of_heq hA
    cases eq_of_heq hB
    rfl
  have obj_heq_eq :
      ∀ {f₁ f₂ : StackInGroupoids.Hom X X} (_hf : f₁ = f₂)
        {hCX₁ hCX₂ hCX_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY₁ hCY₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX_M)),
        HEq (@Functor.obj
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
            (dmModulePullback f₁ hX hX) N)
          (@Functor.obj
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
            (dmModulePullback f₂ hX hX) N) := by
    intro f₁ f₂ hf hCX₁ hCX₂ hCX_M hCY₁ hCY₂ N
    subst hf
    cases Subsingleton.elim hCX₁ hCX₂
    cases Subsingleton.elim hCY₁ hCY₂
    rfl
  have obj_comp_heq :
      ∀ (f : StackInGroupoids.Hom X (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
        (g : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X X)
        {hCW₁ hCW₂ hCW_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCZ₁ hCZ₂ : (etaleTopology (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY₁ hCY₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW_M)),
        HEq (@Functor.obj
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
            (dmModulePullback f hProd hX)
            (@Functor.obj
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₁)) _
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₁)) _
              (dmModulePullback g hX hProd) N))
          (@Functor.obj
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
            (dmModulePullback f hProd hX)
            (@Functor.obj
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₂)) _
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₂)) _
              (dmModulePullback g hX hProd) N)) := by
    intro f g hCW₁ hCW₂ hCW_M hCZ₁ hCZ₂ hCY₁ hCY₂ N
    cases Subsingleton.elim hCW₁ hCW₂
    cases Subsingleton.elim hCZ₁ hCZ₂
    cases Subsingleton.elim hCY₁ hCY₂
    rfl
  have id_inv_app_heq :
      ∀ {hCX₁ hCX₂ hCX_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX_M)),
        HEq (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
            _ _
            (@Iso.inv
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
              _ _ (dmModulePullbackId hX)) N)
          (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
            _ _
            (@Iso.inv
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
              _ _ (dmModulePullbackId hX)) N) := by
    intro hCX₁ hCX₂ hCX_M N
    cases Subsingleton.elim hCX₁ hCX₂
    rfl
  have id_hom_app_heq :
      ∀ {hCX₁ hCX₂ hCX_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX_M)),
        HEq (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
            _ _
            (@Iso.hom
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₁)) _
              _ _ (dmModulePullbackId hX)) N)
          (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
            _ _
            (@Iso.hom
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCX₂)) _
              _ _ (dmModulePullbackId hX)) N) := by
    intro hCX₁ hCX₂ hCX_M N
    cases Subsingleton.elim hCX₁ hCX₂
    rfl
  have comp_inv_app_heq :
      ∀ (f : StackInGroupoids.Hom X (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
        (g : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X X)
        {hCW₁ hCW₂ hCW_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY₁ hCY₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW_M)),
        HEq (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
            _ _
            (@Iso.inv
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₁) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
              _ _ (dmModulePullbackComp f g hX hProd hX)) N)
          (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
            _ _
            (@Iso.inv
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₂) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
              _ _ (dmModulePullbackComp f g hX hProd hX)) N) := by
    intro f g hCW₁ hCW₂ hCW_M hCY₁ hCY₂ N
    cases Subsingleton.elim hCW₁ hCW₂
    cases Subsingleton.elim hCY₁ hCY₂
    rfl
  have comp_hom_app_heq :
      ∀ (f : StackInGroupoids.Hom X (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
        (g : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X X)
        {hCW₁ hCW₂ hCW_M : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY₁ hCY₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        (N : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW_M)),
        HEq (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
            _ _
            (@Iso.hom
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₁) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
              _ _ (dmModulePullbackComp f g hX hProd hX)) N)
          (@NatTrans.app
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
            _ _
            (@Iso.hom
              (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCW₂) ⥤
               SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
              _ _ (dmModulePullbackComp f g hX hProd hX)) N) := by
    intro f g hCW₁ hCW₂ hCW_M hCY₁ hCY₂ N
    cases Subsingleton.elim hCW₁ hCW₂
    cases Subsingleton.elim hCY₁ hCY₂
    rfl
  have map_isoHom_heq :
      ∀ (f : StackInGroupoids.Hom X (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
        {hCZ₁ hCZ₂ hCZ₃ hCZ₄ hCZ_A : (etaleTopology (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {hCY₁ hCY₂ : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1})}
        {A B : SheafOfModules.{u + 1}
          (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ_A)}
        (e : A ≅ B),
        HEq (@CategoryTheory.Functor.map
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₁)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₁)) _
            (dmModulePullback f hProd hX) _ _
            (@Iso.hom (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₃)) _ _ _ e))
          (@CategoryTheory.Functor.map
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₂)) _
            (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing X.toSchPseudofunctor) hCY₂)) _
            (dmModulePullback f hProd hX) _ _
            (@Iso.hom (SheafOfModules.{u + 1} (@ringCatSheaf _ _ _ (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor) hCZ₄)) _ _ _ e)) := by
    intro f hCZ₁ hCZ₂ hCZ₃ hCZ₄ hCZ_A hCY₁ hCY₂ A B e
    cases Subsingleton.elim hCZ₁ hCZ₂
    cases Subsingleton.elim hCZ₃ hCZ₁
    cases Subsingleton.elim hCZ₄ hCZ₁
    cases Subsingleton.elim hCY₁ hCY₂
    rfl
  unfold twoTermUnitLaw at hunit
  have h1 := comp7_replace_2_6 hunit
    (dmModulePullbackCongr_hom_app_gen hX hX _ M)
    (dmModulePullbackCongr_hom_app_gen hX hX _ M)
  refine transport_eq_across_subsingleton HEq.rfl HEq.rfl ?_ (id_heq HEq.rfl) h1
  exact comp_heq HEq.rfl (obj_heq_eq rfl M) HEq.rfl
    (id_inv_app_heq M)
    (comp_heq (obj_heq_eq rfl M) (obj_heq_eq rfl M) HEq.rfl
      (eqToHom_heq (obj_heq_eq rfl M) (obj_heq_eq rfl M) _ _)
      (comp_heq (obj_heq_eq rfl M) (obj_comp_heq _ _ M) HEq.rfl
        (comp_inv_app_heq _ _ M)
        (comp_heq (obj_comp_heq _ _ M) (obj_comp_heq _ _ M) HEq.rfl
          (map_isoHom_heq _ lin)
          (comp_heq (obj_comp_heq _ _ M) (obj_heq_eq rfl M) HEq.rfl
            (comp_hom_app_heq _ _ M)
            (comp_heq (obj_heq_eq rfl M) (obj_heq_eq rfl M) HEq.rfl
              (eqToHom_heq (obj_heq_eq rfl M) (obj_heq_eq rfl M) _ _)
              (id_hom_app_heq M))))))

/-- Abstract unit-law cancellation for `dmModulePullback`: given `u : X ⟶ P` and equal morphisms
`smul = pr : P ⟶ X` both retracting `u`, if `e : pr^* M ≅ smul^* M` satisfies the expanded
7-arrow unit law, then `u^*(e.hom ≫ congr) = 𝟙`. -/
theorem dmModulePullback_unit_cancel
    {X P : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (u : StackInGroupoids.Hom X P)
    (pr smul : StackInGroupoids.Hom P X)
    (h_snd : Pseudofunctor.StrongTrans.vcomp u pr =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (h_one : Pseudofunctor.StrongTrans.vcomp u smul =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hsm : smul = pr)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (e : (dmModulePullback pr hX hP).obj M ≅ (dmModulePullback smul hX hP).obj M)
    (hu :
      (dmModulePullbackId hX).inv.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) h_snd.symm) ≫
        (dmModulePullbackComp u pr hX hP hX).inv.app M ≫
        (dmModulePullback u hP hX).map e.hom ≫
        (dmModulePullbackComp u smul hX hP hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) h_one) ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M) :
    (dmModulePullback u hP hX).map
      (e.hom ≫ (dmModulePullbackCongr hX hP hsm).hom.app M) = 𝟙 _ := by
  subst hsm
  have hcancel3 :
      ∀ {C : Type (u + 2)} [Category.{u + 1} C]
        {A B D E : C}
        {i_inv : B ⟶ A} {i_hom : A ⟶ B}
        {e_inv : A ⟶ D} {e_hom : D ⟶ A}
        {c_inv : D ⟶ E} {c_hom : E ⟶ D}
        {f : E ⟶ E},
        i_hom ≫ i_inv = 𝟙 A →
        e_hom ≫ e_inv = 𝟙 D →
        c_hom ≫ c_inv = 𝟙 E →
        i_inv ≫ e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom ≫ i_hom = 𝟙 B →
        f = 𝟙 E := by
    intro C _ A B D E i_inv i_hom e_inv e_hom c_inv c_hom f hi he hc h
    have h1 : e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom = 𝟙 A := by
      calc e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom
          = (i_hom ≫ i_inv) ≫ e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom ≫ (i_hom ≫ i_inv) := by
            rw [hi, Category.id_comp, Category.comp_id]
        _ = i_hom ≫ (i_inv ≫ e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom ≫ i_hom) ≫ i_inv := by
            simp only [Category.assoc]
        _ = i_hom ≫ 𝟙 B ≫ i_inv := by rw [h]
        _ = 𝟙 A := by rw [Category.id_comp, hi]
    have h2 : c_inv ≫ f ≫ c_hom = 𝟙 D := by
      calc c_inv ≫ f ≫ c_hom
          = (e_hom ≫ e_inv) ≫ c_inv ≫ f ≫ c_hom ≫ (e_hom ≫ e_inv) := by
            rw [he, Category.id_comp, Category.comp_id]
        _ = e_hom ≫ (e_inv ≫ c_inv ≫ f ≫ c_hom ≫ e_hom) ≫ e_inv := by
            simp only [Category.assoc]
        _ = e_hom ≫ 𝟙 A ≫ e_inv := by rw [h1]
        _ = 𝟙 D := by rw [Category.id_comp, he]
    calc f
        = (c_hom ≫ c_inv) ≫ f ≫ (c_hom ≫ c_inv) := by
          rw [hc, Category.id_comp, Category.comp_id]
      _ = c_hom ≫ (c_inv ≫ f ≫ c_hom) ≫ c_inv := by simp only [Category.assoc]
      _ = c_hom ≫ 𝟙 D ≫ c_inv := by rw [h2]
      _ = 𝟙 E := by rw [Category.id_comp, hc]
  have heq_inv :
      ∀ {C : Type (u + 2)} [Category.{u + 1} C] {A B : C} (p : A = B) (q : B = A),
        eqToHom p ≫ eqToHom q = 𝟙 A := by
    intro C _ A B p q
    subst p
    simp
  have hf : (dmModulePullback u hP hX).map e.hom = 𝟙 _ :=
    hcancel3
      (Iso.hom_inv_id_app (dmModulePullbackId hX) M)
      (heq_inv _ _)
      (Iso.hom_inv_id_app (dmModulePullbackComp u smul hX hP hX) M)
      hu
  rw [dmModulePullbackCongr_def, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact hf

/-- For a group action whose action morphism equals the projection, the unit law implies that the
composite `lin.hom ≫ dmModulePullbackCongr hsmul` pulls back to the identity along the unit
section. -/
theorem twoTermUnitLaw_pullback_eq_id
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M)
    (hunit : twoTermUnitLaw S G hX action hProd lin)
    (hsmul : action.smul =
      HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) :
    (dmModulePullback action.unitMap hProd hX).map
      (lin.hom ≫ (dmModulePullbackCongr hX hProd hsmul).hom.app M) = 𝟙 _ := by
  have h_snd : Pseudofunctor.StrongTrans.vcomp (H := X.toSchPseudofunctor) action.unitMap
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
    action.unitMap_snd
  exact dmModulePullback_unit_cancel hX hProd action.unitMap
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
    action.smul h_snd action.one_smul hsmul lin
    (twoTermUnitLaw_expanded S G hX action hProd lin hunit h_snd)

/-- The unit law holds for any comparison isomorphism between pullbacks of a
zero sheaf of modules: every sheaf morphism with source a zero object equals
every other such morphism, so the whole composite in `twoTermUnitLaw` equals
the identity. -/
theorem twoTermUnitLaw_of_isZero
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : CategoryTheory.Limits.IsZero M)
    (lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
      (dmModulePullback action.smul hX hProd).obj M) :
    twoTermUnitLaw S G hX action hProd lin := by
  unfold twoTermUnitLaw
  exact hM.eq_of_src _ _

end HodgeAtoms
