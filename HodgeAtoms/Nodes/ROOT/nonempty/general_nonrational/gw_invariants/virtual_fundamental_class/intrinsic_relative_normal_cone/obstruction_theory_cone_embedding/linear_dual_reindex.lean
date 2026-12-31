module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_equivalence
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w a b

@[instance_reducible]
private def transportBraided {A B : Type*} [Category* A] [Category* B]
    {M₁ M₂ : MonoidalCategory A} {N₁ N₂ : MonoidalCategory B}
    {S₁ : @SymmetricCategory A _ M₁} {S₂ : @SymmetricCategory A _ M₂}
    {T₁ : @SymmetricCategory B _ N₁} {T₂ : @SymmetricCategory B _ N₂}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hS : HEq S₁ S₂) (hT : HEq T₁ T₂)
    (G : A ⥤ B)
    (hB : @Functor.Braided A _ M₁ S₁.toBraidedCategory B _ N₁ T₁.toBraidedCategory G) :
    @Functor.Braided A _ M₂ S₂.toBraidedCategory B _ N₂ T₂.toBraidedCategory G :=
  match hM, hN, hS, hT with
  | rfl, rfl, .rfl, .rfl => hB

private theorem transportNatTransIsMonoidal {A₁ A₂ B₁ B₂ : Type*}
    [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂]
    {MA₁ MA₁' : MonoidalCategory A₁} {MA₂ MA₂' : MonoidalCategory A₂}
    {MB₁ MB₁' : MonoidalCategory B₁} {MB₂ MB₂' : MonoidalCategory B₂}
    {SA₁ : @SymmetricCategory A₁ _ MA₁} {SA₁' : @SymmetricCategory A₁ _ MA₁'}
    {SA₂ : @SymmetricCategory A₂ _ MA₂} {SA₂' : @SymmetricCategory A₂ _ MA₂'}
    {SB₁ : @SymmetricCategory B₁ _ MB₁} {SB₁' : @SymmetricCategory B₁ _ MB₁'}
    {SB₂ : @SymmetricCategory B₂ _ MB₂} {SB₂' : @SymmetricCategory B₂ _ MB₂'}
    (hMA₁ : MA₁ = MA₁') (hMA₂ : MA₂ = MA₂') (hMB₁ : MB₁ = MB₁') (hMB₂ : MB₂ = MB₂')
    (hSA₁ : HEq SA₁ SA₁') (hSA₂ : HEq SA₂ SA₂') (hSB₁ : HEq SB₁ SB₁') (hSB₂ : HEq SB₂ SB₂')
    {rA : A₁ ⥤ A₂} {rB : B₁ ⥤ B₂} {G₁ : A₁ ⥤ B₁} {G₂ : A₂ ⥤ B₂}
    {RA : @Functor.Monoidal A₁ _ MA₁ A₂ _ MA₂ rA}
    {RA' : @Functor.Monoidal A₁ _ MA₁' A₂ _ MA₂' rA}
    {RB : @Functor.Monoidal B₁ _ MB₁ B₂ _ MB₂ rB}
    {RB' : @Functor.Monoidal B₁ _ MB₁' B₂ _ MB₂' rB}
    (hRA : HEq RA RA') (hRB : HEq RB RB')
    (hG₁ : @Functor.Braided A₁ _ MA₁ SA₁.toBraidedCategory B₁ _ MB₁ SB₁.toBraidedCategory G₁)
    (hG₂ : @Functor.Braided A₂ _ MA₂ SA₂.toBraidedCategory B₂ _ MB₂ SB₂.toBraidedCategory G₂)
    (τ : rA ⋙ G₂ ⟶ G₁ ⋙ rB)
    (hτ : @NatTrans.IsMonoidal A₁ _ MA₁ B₂ _ MB₂ (rA ⋙ G₂) (G₁ ⋙ rB) τ
      (@Functor.LaxMonoidal.comp _ _ MA₁ _ _ MA₂ _ _ MB₂ rA G₂ RA.toLaxMonoidal
        hG₂.toMonoidal.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp _ _ MA₁ _ _ MB₁ _ _ MB₂ G₁ rB hG₁.toMonoidal.toLaxMonoidal
        RB.toLaxMonoidal)) :
    @NatTrans.IsMonoidal A₁ _ MA₁' B₂ _ MB₂' (rA ⋙ G₂) (G₁ ⋙ rB) τ
      (@Functor.LaxMonoidal.comp _ _ MA₁' _ _ MA₂' _ _ MB₂' rA G₂ RA'.toLaxMonoidal
        (transportBraided hMA₂ hMB₂ hSA₂ hSB₂ G₂ hG₂).toMonoidal.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp _ _ MA₁' _ _ MB₁' _ _ MB₂' G₁ rB
        (transportBraided hMA₁ hMB₁ hSA₁ hSB₁ G₁ hG₁).toMonoidal.toLaxMonoidal
        RB'.toLaxMonoidal) := by
  cases hMA₁; cases hMA₂; cases hMB₁; cases hMB₂
  cases hSA₁; cases hSA₂; cases hSB₁; cases hSB₂
  cases hRA; cases hRB
  exact hτ

private theorem reindex_restriction_eq {A₁ A₂ B₁ B₂ : Type*}
    [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂] {α : Type*}
    (rP : A₁ ⥤ A₂) (rQ : B₁ ⥤ B₂) (F₁ : A₁ ⥤ B₁) (F₂ : A₂ ⥤ B₂)
    (rF : rP ⋙ F₂ ⟶ F₁ ⋙ rQ)
    (SPc' SPc : A₁ ⥤ A₁) (hPc : SPc' = SPc)
    (SQc' SQc : B₁ ⥤ B₁) (hQc : SQc' = SQc)
    (SPd : α → (A₂ ⥤ A₂)) (SQd : α → (B₂ ⥤ B₂))
    {a₁ a₂ : α} (ha : a₁ = a₂)
    (SPd' : A₂ ⥤ A₂) (hPd : SPd' = SPd a₂)
    (SQd' : B₂ ⥤ B₂) (hQd : SQd' = SQd a₂)
    (σc : SPc ⋙ F₁ ≅ F₁ ⋙ SQc)
    (σd : ∀ a, SPd a ⋙ F₂ ≅ F₂ ⋙ SQd a)
    (kP' : SPc' ⋙ rP ≅ rP ⋙ SPd') (kP : SPc ⋙ rP ≅ rP ⋙ SPd a₁)
    (kQ' : SQc' ⋙ rQ ≅ rQ ⋙ SQd') (kQ : SQc ⋙ rQ ≅ rQ ⋙ SQd a₁)
    (p : A₁)
    (hkP : kP'.hom.app p ≫ eqToHom (congrArg (fun G => G.obj (rP.obj p)) hPd) =
      eqToHom (congrArg (fun G => rP.obj (G.obj p)) hPc) ≫
        kP.hom.app p ≫ eqToHom (congrArg (fun a => (SPd a).obj (rP.obj p)) ha))
    (hkQ : kQ'.hom.app (F₁.obj p) ≫ eqToHom (congrArg (fun G => G.obj (rQ.obj (F₁.obj p))) hQd) =
      eqToHom (congrArg (fun G => rQ.obj (G.obj (F₁.obj p))) hQc) ≫
        kQ.hom.app (F₁.obj p) ≫ eqToHom (congrArg (fun a => (SQd a).obj (rQ.obj (F₁.obj p))) ha))
    (hk : F₂.map (kP.hom.app p) ≫ (σd a₁).hom.app (rP.obj p) ≫ (SQd a₁).map (rF.app p) =
      rF.app (SPc.obj p) ≫ rQ.map (σc.hom.app p) ≫ kQ.hom.app (F₁.obj p)) :
    F₂.map (kP'.hom.app p) ≫
        (eqToIso (congrArg (· ⋙ F₂) hPd) ≪≫ σd a₂ ≪≫
          eqToIso (congrArg (F₂ ⋙ ·) hQd.symm)).hom.app (rP.obj p) ≫
        SQd'.map (rF.app p) =
      rF.app (SPc'.obj p) ≫
        rQ.map ((eqToIso (congrArg (· ⋙ F₁) hPc) ≪≫ σc ≪≫
          eqToIso (congrArg (F₁ ⋙ ·) hQc.symm)).hom.app p) ≫
        kQ'.hom.app (F₁.obj p) := by
  cases hPc; cases hQc; cases hPd; cases hQd; cases ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom,
    eqToIso.hom] at hkP hkQ ⊢
  rw [hkP, hkQ]
  exact hk

private theorem reindex_one_eq {A B : Type*} [Category* A] [Category* B] {α : Type*}
    (F : A ⥤ B) (SP : α → (A ⥤ A)) (SQ : α → (B ⥤ B))
    {a₁ a₂ : α} (ha : a₁ = a₂)
    (SP' : A ⥤ A) (hP : SP' = SP a₁)
    (SQ' : B ⥤ B) (hQ : SQ' = SQ a₁)
    (σ : ∀ a, SP a ⋙ F ≅ F ⋙ SQ a)
    (uP' : SP' ≅ 𝟭 A) (uP : SP a₂ ≅ 𝟭 A)
    (uQ' : SQ' ≅ 𝟭 B) (uQ : SQ a₂ ≅ 𝟭 B)
    (p : A)
    (huP : uP'.hom.app p =
      eqToHom (congrArg (fun G => G.obj p) hP) ≫
        eqToHom (congrArg (fun a => (SP a).obj p) ha) ≫ uP.hom.app p)
    (huQ : uQ'.hom.app (F.obj p) =
      eqToHom (congrArg (fun G => G.obj (F.obj p)) hQ) ≫
        eqToHom (congrArg (fun a => (SQ a).obj (F.obj p)) ha) ≫ uQ.hom.app (F.obj p))
    (hk : (σ a₂).hom.app p ≫ uQ.hom.app (F.obj p) = F.map (uP.hom.app p)) :
    (eqToIso (congrArg (· ⋙ F) hP) ≪≫ σ a₁ ≪≫
        eqToIso (congrArg (F ⋙ ·) hQ.symm)).hom.app p ≫
        uQ'.hom.app (F.obj p) =
      F.map (uP'.hom.app p) := by
  cases hP; cases hQ; cases ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom,
    eqToIso.hom] at huP huQ ⊢
  rw [huP, huQ]
  exact hk

private theorem reindex_zero_eq {A B : Type*} [Category* A] [Category* B] {α : Type*}
    {M₁ M₂ : MonoidalCategory A} {N₁ N₂ : MonoidalCategory B}
    {S₁ : @SymmetricCategory A _ M₁} {S₂ : @SymmetricCategory A _ M₂}
    {T₁ : @SymmetricCategory B _ N₁} {T₂ : @SymmetricCategory B _ N₂}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hS : HEq S₁ S₂) (hT : HEq T₁ T₂)
    (F : A ⥤ B)
    (hB : @Functor.Braided A _ M₂ S₂.toBraidedCategory B _ N₂ T₂.toBraidedCategory F)
    (SP : α → (A ⥤ A)) (SQ : α → (B ⥤ B))
    {a₁ a₂ : α} (ha : a₁ = a₂)
    (SP' : A ⥤ A) (hP : SP' = SP a₁)
    (SQ' : B ⥤ B) (hQ : SQ' = SQ a₁)
    (σ : ∀ a, SP a ⋙ F ≅ F ⋙ SQ a)
    (zP' : SP' ≅ @MonoidalCategoryStruct.tensorUnit _ _
      (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M₁))
    (zP : SP a₂ ≅ @MonoidalCategoryStruct.tensorUnit _ _
      (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M₂))
    (zQ' : SQ' ≅ @MonoidalCategoryStruct.tensorUnit _ _
      (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ N₁))
    (zQ : SQ a₂ ≅ @MonoidalCategoryStruct.tensorUnit _ _
      (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ N₂))
    (p : A)
    (hzP : zP'.hom.app p =
      eqToHom (congrArg (fun G => G.obj p) hP) ≫
        eqToHom (congrArg (fun a => (SP a).obj p) ha) ≫
        zP.hom.app p ≫
        eqToHom (congrArg (fun M => (@MonoidalCategoryStruct.tensorUnit _ _
          (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M)).obj p) hM.symm))
    (hzQ : zQ'.hom.app (F.obj p) =
      eqToHom (congrArg (fun G => G.obj (F.obj p)) hQ) ≫
        eqToHom (congrArg (fun a => (SQ a).obj (F.obj p)) ha) ≫
        zQ.hom.app (F.obj p) ≫
        eqToHom (congrArg (fun N => (@MonoidalCategoryStruct.tensorUnit _ _
          (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ N)).obj (F.obj p)) hN.symm))
    (hk : (σ a₂).hom.app p ≫ zQ.hom.app (F.obj p) =
      F.map (zP.hom.app p) ≫
        @Functor.OplaxMonoidal.η A _ M₂ B _ N₂ F hB.toMonoidal.toOplaxMonoidal) :
    (eqToIso (congrArg (· ⋙ F) hP) ≪≫ σ a₁ ≪≫
        eqToIso (congrArg (F ⋙ ·) hQ.symm)).hom.app p ≫
        zQ'.hom.app (F.obj p) =
      F.map (zP'.hom.app p) ≫
        @Functor.OplaxMonoidal.η A _ M₁ B _ N₁ F
          (transportBraided hM.symm hN.symm hS.symm hT.symm F hB).toMonoidal.toOplaxMonoidal := by
  cases hM; cases hN; cases hS; cases hT; cases hP; cases hQ; cases ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom,
    eqToIso.hom] at hzP hzQ ⊢
  rw [hzP, hzQ]
  exact hk

private theorem reindex_mul_eq {A B : Type*} [Category* A] [Category* B] {α : Type*}
    (F : A ⥤ B) (SP : α → (A ⥤ A)) (SQ : α → (B ⥤ B))
    {ast₁ ast₂ as at_ : α} (hast : ast₁ = ast₂)
    (SP_st' SP_s' SP_t' : A ⥤ A)
    (hP_st : SP_st' = SP ast₁) (hP_s : SP_s' = SP as) (hP_t : SP_t' = SP at_)
    (SQ_st' SQ_s' SQ_t' : B ⥤ B)
    (hQ_st : SQ_st' = SQ ast₁) (hQ_s : SQ_s' = SQ as) (hQ_t : SQ_t' = SQ at_)
    (σ : ∀ a, SP a ⋙ F ≅ F ⋙ SQ a)
    (mP' : SP_st' ≅ SP_t' ⋙ SP_s') (mP : SP ast₂ ≅ SP at_ ⋙ SP as)
    (mQ' : SQ_st' ≅ SQ_t' ⋙ SQ_s') (mQ : SQ ast₂ ≅ SQ at_ ⋙ SQ as)
    (p : A)
    (hmP : mP'.hom.app p =
      eqToHom (congrArg (fun G => G.obj p) hP_st) ≫
        eqToHom (congrArg (fun a => (SP a).obj p) hast) ≫
        mP.hom.app p ≫
        eqToHom (show (SP at_ ⋙ SP as).obj p = (SP as).obj ((SP at_).obj p)
          from Functor.comp_obj _ _ _) ≫
        eqToHom (congrArg (fun G => G.obj ((SP at_).obj p)) hP_s.symm) ≫
        eqToHom (congrArg (fun G => SP_s'.obj (G.obj p)) hP_t.symm) ≫
        eqToHom (show SP_s'.obj (SP_t'.obj p) = (SP_t' ⋙ SP_s').obj p
          from (Functor.comp_obj _ _ _).symm))
    (hmQ : mQ'.hom.app (F.obj p) =
      eqToHom (congrArg (fun G => G.obj (F.obj p)) hQ_st) ≫
        eqToHom (congrArg (fun a => (SQ a).obj (F.obj p)) hast) ≫
        mQ.hom.app (F.obj p) ≫
        eqToHom (show (SQ at_ ⋙ SQ as).obj (F.obj p) = (SQ as).obj ((SQ at_).obj (F.obj p))
          from Functor.comp_obj _ _ _) ≫
        eqToHom (congrArg (fun G => G.obj ((SQ at_).obj (F.obj p))) hQ_s.symm) ≫
        eqToHom (congrArg (fun G => SQ_s'.obj (G.obj (F.obj p))) hQ_t.symm) ≫
        eqToHom (show SQ_s'.obj (SQ_t'.obj (F.obj p)) = (SQ_t' ⋙ SQ_s').obj (F.obj p)
          from (Functor.comp_obj _ _ _).symm))
    (hk : (σ ast₂).hom.app p ≫ mQ.hom.app (F.obj p) =
      F.map (mP.hom.app p) ≫ (σ as).hom.app ((SP at_).obj p) ≫ (SQ as).map ((σ at_).hom.app p)) :
    (eqToIso (congrArg (· ⋙ F) hP_st) ≪≫ σ ast₁ ≪≫
        eqToIso (congrArg (F ⋙ ·) hQ_st.symm)).hom.app p ≫
        mQ'.hom.app (F.obj p) =
      F.map (mP'.hom.app p) ≫
        (eqToIso (congrArg (· ⋙ F) hP_s) ≪≫ σ as ≪≫
          eqToIso (congrArg (F ⋙ ·) hQ_s.symm)).hom.app (SP_t'.obj p) ≫
        SQ_s'.map ((eqToIso (congrArg (· ⋙ F) hP_t) ≪≫ σ at_ ≪≫
          eqToIso (congrArg (F ⋙ ·) hQ_t.symm)).hom.app p) := by
  cases hP_st; cases hP_s; cases hP_t; cases hQ_st; cases hQ_s; cases hQ_t; cases hast
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom,
    eqToIso.hom] at hmP hmQ ⊢
  rw [hmP, hmQ]
  exact hk

private theorem reindex_scalarOnUnit_eq {A B : Type*} [Category* A] [Category* B]
    {M₁ M₂ : MonoidalCategory A} {N₁ N₂ : MonoidalCategory B}
    {S₁ : @SymmetricCategory A _ M₁} {S₂ : @SymmetricCategory A _ M₂}
    {T₁ : @SymmetricCategory B _ N₁} {T₂ : @SymmetricCategory B _ N₂}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hS : HEq S₁ S₂) (hT : HEq T₁ T₂)
    (F : A ⥤ B)
    (hB : @Functor.Braided A _ M₂ S₂.toBraidedCategory B _ N₂ T₂.toBraidedCategory F)
    (SP' SP : A ⥤ A) (hP : SP' = SP)
    (SQ' SQ : B ⥤ B) (hQ : SQ' = SQ)
    (hSP' : @Functor.Monoidal A _ M₁ A _ M₁ SP')
    (hSP : @Functor.Monoidal A _ M₂ A _ M₂ SP)
    (hSQ' : @Functor.Monoidal B _ N₁ B _ N₁ SQ')
    (hSQ : @Functor.Monoidal B _ N₂ B _ N₂ SQ)
    (σ : SP ⋙ F ≅ F ⋙ SQ)
    (hεP : @Functor.LaxMonoidal.ε A _ M₁ A _ M₁ SP' hSP'.toLaxMonoidal =
      eqToHom (congrArg
          (fun M => @MonoidalCategoryStruct.tensorUnit A _ M.toMonoidalCategoryStruct) hM) ≫
        @Functor.LaxMonoidal.ε A _ M₂ A _ M₂ SP hSP.toLaxMonoidal ≫
        eqToHom (congrArg
          (fun M => SP.obj (@MonoidalCategoryStruct.tensorUnit A _ M.toMonoidalCategoryStruct))
          hM.symm) ≫
        eqToHom (congrArg
          (fun G => G.obj (@MonoidalCategoryStruct.tensorUnit A _ M₁.toMonoidalCategoryStruct))
          hP.symm))
    (hεQ : @Functor.LaxMonoidal.ε B _ N₁ B _ N₁ SQ' hSQ'.toLaxMonoidal =
      eqToHom (congrArg
          (fun N => @MonoidalCategoryStruct.tensorUnit B _ N.toMonoidalCategoryStruct) hN) ≫
        @Functor.LaxMonoidal.ε B _ N₂ B _ N₂ SQ hSQ.toLaxMonoidal ≫
        eqToHom (congrArg
          (fun N => SQ.obj (@MonoidalCategoryStruct.tensorUnit B _ N.toMonoidalCategoryStruct))
          hN.symm) ≫
        eqToHom (congrArg
          (fun G => G.obj (@MonoidalCategoryStruct.tensorUnit B _ N₁.toMonoidalCategoryStruct))
          hQ.symm))
    (hk : σ.hom.app (@MonoidalCategoryStruct.tensorUnit A _ M₂.toMonoidalCategoryStruct) ≫
        SQ.map (@Functor.OplaxMonoidal.η A _ M₂ B _ N₂ F hB.toMonoidal.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η B _ N₂ B _ N₂ SQ hSQ.toOplaxMonoidal =
      F.map (@Functor.OplaxMonoidal.η A _ M₂ A _ M₂ SP hSP.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η A _ M₂ B _ N₂ F hB.toMonoidal.toOplaxMonoidal) :
    (eqToIso (congrArg (· ⋙ F) hP) ≪≫ σ ≪≫
        eqToIso (congrArg (F ⋙ ·) hQ.symm)).hom.app
        (@MonoidalCategoryStruct.tensorUnit A _ M₁.toMonoidalCategoryStruct) ≫
        SQ'.map (@Functor.OplaxMonoidal.η A _ M₁ B _ N₁ F
          (transportBraided hM.symm hN.symm hS.symm hT.symm F hB).toMonoidal.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ'.toOplaxMonoidal =
      F.map (@Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP'.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η A _ M₁ B _ N₁ F
          (transportBraided hM.symm hN.symm hS.symm hT.symm F hB).toMonoidal.toOplaxMonoidal := by
  cases hM; cases hN; cases hS; cases hT; cases hP; cases hQ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Iso.trans_hom,
    eqToIso.hom] at hεP hεQ ⊢
  have hηP : @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP'.toOplaxMonoidal =
      @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP.toOplaxMonoidal := by
    calc @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP'.toOplaxMonoidal
        = @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP'.toOplaxMonoidal ≫
            (@Functor.LaxMonoidal.ε A _ M₁ A _ M₁ SP' hSP.toLaxMonoidal ≫
              @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP.toOplaxMonoidal) := by
          rw [@Functor.Monoidal.ε_η A _ M₁ A _ M₁ SP' hSP, Category.comp_id]
      _ = (@Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP'.toOplaxMonoidal ≫
            @Functor.LaxMonoidal.ε A _ M₁ A _ M₁ SP' hSP'.toLaxMonoidal) ≫
            @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP.toOplaxMonoidal := by
          rw [← hεP, Category.assoc]
      _ = @Functor.OplaxMonoidal.η A _ M₁ A _ M₁ SP' hSP.toOplaxMonoidal := by
          rw [@Functor.Monoidal.η_ε A _ M₁ A _ M₁ SP' hSP', Category.id_comp]
  have hηQ : @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ'.toOplaxMonoidal =
      @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ.toOplaxMonoidal := by
    calc @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ'.toOplaxMonoidal
        = @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ'.toOplaxMonoidal ≫
            (@Functor.LaxMonoidal.ε B _ N₁ B _ N₁ SQ' hSQ.toLaxMonoidal ≫
              @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ.toOplaxMonoidal) := by
          rw [@Functor.Monoidal.ε_η B _ N₁ B _ N₁ SQ' hSQ, Category.comp_id]
      _ = (@Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ'.toOplaxMonoidal ≫
            @Functor.LaxMonoidal.ε B _ N₁ B _ N₁ SQ' hSQ'.toLaxMonoidal) ≫
            @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ.toOplaxMonoidal := by
          rw [← hεQ, Category.assoc]
      _ = @Functor.OplaxMonoidal.η B _ N₁ B _ N₁ SQ' hSQ.toOplaxMonoidal := by
          rw [@Functor.Monoidal.η_ε B _ N₁ B _ N₁ SQ' hSQ', Category.id_comp]
  rw [hηP, hηQ]
  exact hk

/-- Transport a scalar-compatible morphism of structure-sheaf-linear Picard stacks
along an equivalence of sites to the structures chosen by `linearPicard_siteEquivalence`,
commuting with `coGrothendieckPrecomp` on total categories. -/
theorem reindex_linear
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (hJ : e.functor.inducedTopology K = J)
    (R : Sheaf J CommRingCat.{w}) (O : Sheaf K CommRingCat.{w})
    (ρ : R.obj ≅ e.functor.op ⋙ O.obj)
    (P Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    (LP : StructureSheafLinearPicardStack K O P)
    (LQ : StructureSheafLinearPicardStack K O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility LP LQ F) :
    let LP' := (linearPicard_siteEquivalence e hJ R O ρ P LP).choose
    let LQ' := (linearPicard_siteEquivalence e hJ R O ρ Q LQ).choose
    ∃ F' : PicardStackMorphism
        (e.functor.op.toPseudofunctor.comp P) (e.functor.op.toPseudofunctor.comp Q)
        (fun c => LP'.monoidal c.as.unop) (fun c => LQ'.monoidal c.as.unop)
        (fun c => LP'.symmetric c.as.unop) (fun c => LQ'.symmetric c.as.unop)
        (fun f => LP'.restrictionMonoidal f) (fun f => LQ'.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LP' LQ' F') ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map F'.toStrongTrans ⋙
          coGrothendieckPrecomp e.functor Q ≅
        coGrothendieckPrecomp e.functor P ⋙
          Pseudofunctor.CoGrothendieck.map F.toStrongTrans) := by
  dsimp only
  obtain ⟨_, ⟨hP_scalar⟩, hP_mono, hP_symm, hP_restr, hP_restrC, hP_one, hP_zero, hP_mul, hP_eps⟩ :=
    (linearPicard_siteEquivalence e hJ R O ρ P LP).choose_spec
  obtain ⟨_, ⟨hQ_scalar⟩, hQ_mono, hQ_symm, hQ_restr, hQ_restrC, hQ_one, hQ_zero, hQ_mul, hQ_eps⟩ :=
    (linearPicard_siteEquivalence e hJ R O ρ Q LQ).choose_spec
  set LP' := (linearPicard_siteEquivalence e hJ R O ρ P LP).choose
  set LQ' := (linearPicard_siteEquivalence e hJ R O ρ Q LQ).choose
  let Fr := F.reindex e.functor.op
  let F' : PicardStackMorphism
      (e.functor.op.toPseudofunctor.comp P) (e.functor.op.toPseudofunctor.comp Q)
      (fun c => LP'.monoidal c.as.unop) (fun c => LQ'.monoidal c.as.unop)
      (fun c => LP'.symmetric c.as.unop) (fun c => LQ'.symmetric c.as.unop)
      (fun f => LP'.restrictionMonoidal f) (fun f => LQ'.restrictionMonoidal f) :=
    { toStrongTrans := Fr.toStrongTrans
      braided := fun X =>
        transportBraided (hP_mono X.as.unop).symm (hQ_mono X.as.unop).symm
          (hP_symm X.as.unop).symm (hQ_symm X.as.unop).symm
          (Fr.toStrongTrans.app X).toFunctor (Fr.braided X)
      naturalityMonoidal := fun {X Y} f =>
        transportNatTransIsMonoidal
          (hP_mono X.as.unop).symm (hP_mono Y.as.unop).symm
          (hQ_mono X.as.unop).symm (hQ_mono Y.as.unop).symm
          (hP_symm X.as.unop).symm (hP_symm Y.as.unop).symm
          (hQ_symm X.as.unop).symm (hQ_symm Y.as.unop).symm
          (hP_restr f).symm (hQ_restr f).symm
          (Fr.braided X) (Fr.braided Y)
          (show ((e.functor.op.toPseudofunctor.comp P).map f).toFunctor ⋙
              (Fr.toStrongTrans.app Y).toFunctor ⟶
            (Fr.toStrongTrans.app X).toFunctor ⋙
              ((e.functor.op.toPseudofunctor.comp Q).map f).toFunctor
            from (Fr.toStrongTrans.naturality f).hom.toNatTrans)
          (Fr.naturalityMonoidal f) }
  refine ⟨F', ⟨{
    scalarIso := fun c s =>
      eqToIso (congrArg (· ⋙ (F'.toStrongTrans.app ⟨op c⟩).toFunctor) (hP_scalar c s)) ≪≫
        k.scalarIso (e.functor.obj c) ((ρ.hom.app (op c)).hom s) ≪≫
        eqToIso (congrArg ((F'.toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ·) (hQ_scalar c s).symm)
    restriction := fun {c d} f s p => by
      have hρ : O.obj.map (e.functor.map f).op ((ρ.hom.app (op c)).hom s) =
          (ρ.hom.app (op d)).hom (R.obj.map f.op s) :=
        (congrArg (fun g => g.hom s) (ρ.hom.naturality f.op)).symm
      exact reindex_restriction_eq
        ((P.map (e.functor.map f).op.toLoc).toFunctor)
        ((Q.map (e.functor.map f).op.toLoc).toFunctor)
        ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor)
        ((F.toStrongTrans.app ⟨op (e.functor.obj d)⟩).toFunctor)
        ((F.toStrongTrans.naturality (e.functor.map f).op.toLoc).hom.toNatTrans)
        (LP'.scalar c s) (LP.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)) (hP_scalar c s)
        (LQ'.scalar c s) (LQ.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)) (hQ_scalar c s)
        (LP.scalar (e.functor.obj d)) (LQ.scalar (e.functor.obj d)) hρ
        (LP'.scalar d (R.obj.map f.op s)) (hP_scalar d (R.obj.map f.op s))
        (LQ'.scalar d (R.obj.map f.op s)) (hQ_scalar d (R.obj.map f.op s))
        (k.scalarIso (e.functor.obj c) ((ρ.hom.app (op c)).hom s))
        (k.scalarIso (e.functor.obj d))
        (LP'.scalarRestriction f s)
        (LP.scalarRestriction (e.functor.map f) ((ρ.hom.app (op c)).hom s))
        (LQ'.scalarRestriction f s)
        (LQ.scalarRestriction (e.functor.map f) ((ρ.hom.app (op c)).hom s))
        p
        (hP_restrC f s p hρ hP_scalar)
        (hQ_restrC f s ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor.obj p) hρ hQ_scalar)
        (k.restriction (e.functor.map f) ((ρ.hom.app (op c)).hom s) p)
    one := fun c p =>
      reindex_one_eq
        ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor)
        (LP.scalar (e.functor.obj c)) (LQ.scalar (e.functor.obj c))
        (map_one (ρ.hom.app (op c)).hom)
        (LP'.scalar c 1) (hP_scalar c 1)
        (LQ'.scalar c 1) (hQ_scalar c 1)
        (k.scalarIso (e.functor.obj c))
        (LP'.scalarOne c) (LP.scalarOne (e.functor.obj c))
        (LQ'.scalarOne c) (LQ.scalarOne (e.functor.obj c))
        p
        (hP_one c p hP_scalar)
        (hQ_one c ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor.obj p) hQ_scalar)
        (k.one (e.functor.obj c) p)
    zero := fun c p =>
      reindex_zero_eq
        (hP_mono c) (hQ_mono c) (hP_symm c) (hQ_symm c)
        ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor)
        (F.braided ⟨op (e.functor.obj c)⟩)
        (LP.scalar (e.functor.obj c)) (LQ.scalar (e.functor.obj c))
        (map_zero (ρ.hom.app (op c)).hom)
        (LP'.scalar c 0) (hP_scalar c 0)
        (LQ'.scalar c 0) (hQ_scalar c 0)
        (k.scalarIso (e.functor.obj c))
        (LP'.scalarZero c) (LP.scalarZero (e.functor.obj c))
        (LQ'.scalarZero c) (LQ.scalarZero (e.functor.obj c))
        p
        (hP_zero c p hP_scalar hP_mono)
        (hQ_zero c ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor.obj p) hQ_scalar hQ_mono)
        (k.zero (e.functor.obj c) p)
    mul := fun c s t p =>
      reindex_mul_eq
        ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor)
        (LP.scalar (e.functor.obj c)) (LQ.scalar (e.functor.obj c))
        (map_mul (ρ.hom.app (op c)).hom s t)
        (LP'.scalar c (s * t)) (LP'.scalar c s) (LP'.scalar c t)
        (hP_scalar c (s * t)) (hP_scalar c s) (hP_scalar c t)
        (LQ'.scalar c (s * t)) (LQ'.scalar c s) (LQ'.scalar c t)
        (hQ_scalar c (s * t)) (hQ_scalar c s) (hQ_scalar c t)
        (k.scalarIso (e.functor.obj c))
        (LP'.scalarMul c s t)
        (LP.scalarMul (e.functor.obj c) ((ρ.hom.app (op c)).hom s) ((ρ.hom.app (op c)).hom t))
        (LQ'.scalarMul c s t)
        (LQ.scalarMul (e.functor.obj c) ((ρ.hom.app (op c)).hom s) ((ρ.hom.app (op c)).hom t))
        p
        (hP_mul c s t p hP_scalar)
        (hQ_mul c s t ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor.obj p) hQ_scalar)
        (k.mul (e.functor.obj c) ((ρ.hom.app (op c)).hom s) ((ρ.hom.app (op c)).hom t) p)
    scalarOnUnit := fun c s =>
      reindex_scalarOnUnit_eq
        (hP_mono c) (hQ_mono c) (hP_symm c) (hQ_symm c)
        ((F.toStrongTrans.app ⟨op (e.functor.obj c)⟩).toFunctor)
        (F.braided ⟨op (e.functor.obj c)⟩)
        (LP'.scalar c s) (LP.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)) (hP_scalar c s)
        (LQ'.scalar c s) (LQ.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)) (hQ_scalar c s)
        (LP'.scalarMonoidal c s) (LP.scalarMonoidal (e.functor.obj c) ((ρ.hom.app (op c)).hom s))
        (LQ'.scalarMonoidal c s) (LQ.scalarMonoidal (e.functor.obj c) ((ρ.hom.app (op c)).hom s))
        (k.scalarIso (e.functor.obj c) ((ρ.hom.app (op c)).hom s))
        (hP_eps c s hP_scalar hP_mono)
        (hQ_eps c s hQ_scalar hQ_mono)
        (k.scalarOnUnit (e.functor.obj c) ((ρ.hom.app (op c)).hom s))
  }⟩, ⟨by
    have hobj : ∀ x : (e.functor.op.toPseudofunctor.comp P).CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.map F'.toStrongTrans ⋙
            coGrothendieckPrecomp e.functor Q).obj x =
          (coGrothendieckPrecomp e.functor P ⋙
            Pseudofunctor.CoGrothendieck.map F.toStrongTrans).obj x := by
      intro x
      simp only [Functor.comp_obj, coGrothendieckPrecomp_obj]
      rfl
    have hnat : ∀ {a₁ a₂ b₁ b₂ : Q.CoGrothendieck} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂), HEq u v → u ≫ eqToHom hb = eqToHom ha ≫ v := by
      intro a₁ a₂ b₁ b₂ ha hb u v huv
      cases ha
      cases hb
      simp [eq_of_heq huv]
    refine NatIso.ofComponents (fun x => eqToIso (hobj x)) (fun {x y} f => ?_)
    refine hnat (hobj x) (hobj y) _ _ ?_
    change HEq ((coGrothendieckPrecomp e.functor Q).map
        ((Pseudofunctor.CoGrothendieck.map F'.toStrongTrans).map f))
      ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
        ((coGrothendieckPrecomp e.functor P).map f))
    rw [coGrothendieckPrecomp_map, coGrothendieckPrecomp_map]
    rfl⟩⟩

end HodgeAtoms.Stack
