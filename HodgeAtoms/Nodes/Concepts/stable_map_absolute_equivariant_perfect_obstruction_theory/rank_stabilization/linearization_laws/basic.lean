module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.body_bridge.api
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

universe u

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false

/-- Naturality of the unit-law composite for arbitrary stack morphisms. -/
theorem linearizationUnitBody_naturality
    {D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (linN : (dmModulePullback p hX hD).obj N ≅ (dmModulePullback q hX hD).obj N)
    (f : M ⟶ N)
    (hf : (dmModulePullback p hX hD).map f ≫ linN.hom =
      linM.hom ≫ (dmModulePullback q hX hD).map f) :
    ((dmModulePullbackId hX).inv.app M ≫
        (dmModulePullbackCongr hX hX e₁).hom.app M ≫
        (dmModulePullbackComp w p hX hD hX).inv.app M ≫
        (dmModulePullback w hD hX).map linM.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app M ≫
        (dmModulePullbackCongr hX hX e₂).hom.app M ≫
        (dmModulePullbackId hX).hom.app M) ≫ f =
      f ≫ ((dmModulePullbackId hX).inv.app N ≫
        (dmModulePullbackCongr hX hX e₁).hom.app N ≫
        (dmModulePullbackComp w p hX hD hX).inv.app N ≫
        (dmModulePullback w hD hX).map linN.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app N ≫
        (dmModulePullbackCongr hX hX e₂).hom.app N ≫
        (dmModulePullbackId hX).hom.app N) := by
  have hChain7 :
      ∀ {C C' : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} C']
        {F₁ F₂ F₄ F₅ : C ⥤ C} {P A : C ⥤ C'} {U : C' ⥤ C}
        (α₁ : 𝟭 C ⟶ F₁) (α₂ : F₁ ⟶ F₂) (α₃ : F₂ ⟶ P ⋙ U)
        (α₅ : A ⋙ U ⟶ F₄) (α₆ : F₄ ⟶ F₅) (α₇ : F₅ ⟶ 𝟭 C)
        {X₁ X₂ : C} (l₁ : P.obj X₁ ⟶ A.obj X₁) (l₂ : P.obj X₂ ⟶ A.obj X₂)
        (g : X₁ ⟶ X₂) (hg : P.map g ≫ l₂ = l₁ ≫ A.map g),
        (α₁.app X₁ ≫ α₂.app X₁ ≫ α₃.app X₁ ≫ U.map l₁ ≫ α₅.app X₁ ≫ α₆.app X₁ ≫ α₇.app X₁) ≫ g =
        g ≫ (α₁.app X₂ ≫ α₂.app X₂ ≫ α₃.app X₂ ≫ U.map l₂ ≫ α₅.app X₂ ≫ α₆.app X₂ ≫ α₇.app X₂) := by
    intro C C' _ _ F₁ F₂ F₄ F₅ P A U α₁ α₂ α₃ α₅ α₆ α₇ X₁ X₂ l₁ l₂ g hg
    have h7 : α₇.app X₁ ≫ g = F₅.map g ≫ α₇.app X₂ := (α₇.naturality g).symm
    have h1 : α₁.app X₁ ≫ F₁.map g = g ≫ α₁.app X₂ := (α₁.naturality g).symm
    have h3 : α₃.app X₁ ≫ U.map (P.map g) = F₂.map g ≫ α₃.app X₂ := (α₃.naturality g).symm
    have h5 : α₅.app X₁ ≫ F₄.map g = U.map (A.map g) ≫ α₅.app X₂ := (α₅.naturality g).symm
    simp only [Category.assoc]
    rw [h7, ← α₆.naturality_assoc g, reassoc_of% h5,
      ← U.map_comp_assoc, ← hg, U.map_comp_assoc, reassoc_of% h3,
      ← α₂.naturality_assoc g, reassoc_of% h1]
  exact hChain7
    (dmModulePullbackId hX).inv
    (dmModulePullbackCongr hX hX e₁).hom
    (dmModulePullbackComp w p hX hD hX).inv
    (dmModulePullbackComp w q hX hD hX).hom
    (dmModulePullbackCongr hX hX e₂).hom
    (dmModulePullbackId hX).hom
    linM.hom linN.hom f hf

/-- Naturality of both sides of `LinearizationCocycleBody` for arbitrary stack morphisms. -/
theorem linearizationCocycleBody_naturality
    {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
    (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (linN : (dmModulePullback q hX hD).obj N ≅ (dmModulePullback a hX hD).obj N)
    (f : M ⟶ N)
    (hf : (dmModulePullback q hX hD).map f ≫ linN.hom =
      linM.hom ≫ (dmModulePullback a hX hD).map f) :
    (LinearizationCocycleLeft hX hD hT m r a q c₁ linM ≫
        (dmModulePullback (r ≫ₛ q) hX hT).map f =
      (dmModulePullback (m ≫ₛ a) hX hT).map f ≫
        LinearizationCocycleLeft hX hD hT m r a q c₁ linN) ∧
    ((LinearizationCocycleToBq hX hD hT m b a q c₂ linM ≫
        (dmModulePullbackCongr hX hT c₃).hom.app M ≫
        LinearizationCocycleFromRa hX hD hT r a q linM) ≫
        (dmModulePullback (r ≫ₛ q) hX hT).map f =
      (dmModulePullback (m ≫ₛ a) hX hT).map f ≫
        (LinearizationCocycleToBq hX hD hT m b a q c₂ linN ≫
        (dmModulePullbackCongr hX hT c₃).hom.app N ≫
        LinearizationCocycleFromRa hX hD hT r a q linN)) := by
  have hStep :
      ∀ {C C' E : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} C'] [Category.{u + 1} E]
        {P A : C ⥤ C'} {K : C' ⥤ E} {KA KP : C ⥤ E}
        (α₁ : KA ⟶ A ⋙ K) (α₂ : P ⋙ K ⟶ KP)
        {X₁ X₂ : C} (l₁ : A.obj X₁ ⟶ P.obj X₁) (l₂ : A.obj X₂ ⟶ P.obj X₂)
        (g : X₁ ⟶ X₂) (hg : A.map g ≫ l₂ = l₁ ≫ P.map g),
        (α₁.app X₁ ≫ K.map l₁ ≫ α₂.app X₁) ≫ KP.map g =
        KA.map g ≫ (α₁.app X₂ ≫ K.map l₂ ≫ α₂.app X₂) := by
    intro C C' E _ _ _ P A K KA KP α₁ α₂ X₁ X₂ l₁ l₂ g hg
    have h1 : α₁.app X₁ ≫ K.map (A.map g) = KA.map g ≫ α₁.app X₂ := (α₁.naturality g).symm
    have h2 : α₂.app X₁ ≫ KP.map g = K.map (P.map g) ≫ α₂.app X₂ := (α₂.naturality g).symm
    simp only [Category.assoc]
    rw [h2, ← K.map_comp_assoc, ← hg, K.map_comp_assoc, reassoc_of% h1]
  have hfinv : (dmModulePullback a hX hD).map f ≫ linN.inv =
      linM.inv ≫ (dmModulePullback q hX hD).map f := by
    apply (cancel_mono linN.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hf, Iso.inv_hom_id_assoc]
  constructor
  · rw [LinearizationCocycleLeft_eq, LinearizationCocycleLeft_eq]
    have hm := hStep (dmModulePullbackComp m a hT hD hX).inv
      (dmModulePullbackComp m q hT hD hX).hom linM.inv linN.inv f hfinv
    simp only [Category.assoc] at hm ⊢
    rw [← (dmModulePullbackCongr hX hT c₁).hom.naturality f, reassoc_of% hm]
  · rw [LinearizationCocycleToBq_eq, LinearizationCocycleFromRa_eq,
      LinearizationCocycleToBq_eq, LinearizationCocycleFromRa_eq]
    have hr := hStep (dmModulePullbackComp r a hT hD hX).inv
      (dmModulePullbackComp r q hT hD hX).hom linM.inv linN.inv f hfinv
    have hb := hStep (dmModulePullbackComp b a hT hD hX).inv
      (dmModulePullbackComp b q hT hD hX).hom linM.inv linN.inv f hfinv
    simp only [Category.assoc] at hr hb ⊢
    rw [hr, ← (dmModulePullbackCongr hX hT c₃).hom.naturality_assoc f,
      reassoc_of% hb, ← (dmModulePullbackCongr hX hT c₂).hom.naturality_assoc f]

/-- The trivial `G`-linearization on the monoidal unit (structure sheaf) of a DM stack. -/
noncomputable def dmStackModuleLinearization_unit
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)) :
    DmStackModuleLinearization S G hX action hProd hTriple
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
  letI : (dmModulePullback
      (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).Monoidal :=
    dmModulePullback_monoidal _ hX hProd
  letI : (dmModulePullback action.smul hX hProd).Monoidal :=
    dmModulePullback_monoidal action.smul hX hProd
  let lin : (dmModulePullback
      (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj (𝟙_ _) ≅
      (dmModulePullback action.smul hX hProd).obj (𝟙_ _) :=
    (Functor.Monoidal.εIso (dmModulePullback
        (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd)).symm ≪≫
      Functor.Monoidal.εIso (dmModulePullback action.smul hX hProd)
  { lin := lin
    unit := by
      have hUnit :
          ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
            (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
            (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
            (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
            letI := dmModulePullback_monoidal p hX hD
            letI := dmModulePullback_monoidal q hX hD
            LinearizationUnitBody hX hD w p q e₁ e₂
              ((Functor.Monoidal.εIso (dmModulePullback p hX hD)).symm ≪≫
                Functor.Monoidal.εIso (dmModulePullback q hX hD)) := by
        intro D hD w p q e₁ e₂
        have hAbstract :
            ∀ {C C' : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} C']
              [MonoidalCategory C] [MonoidalCategory C']
              (F_id F_wp F_wq : C ⥤ C) (F_p F_q : C ⥤ C') (F_w : C' ⥤ C)
              [F_id.Monoidal] [F_wp.Monoidal] [F_wq.Monoidal]
              [F_p.Monoidal] [F_q.Monoidal] [F_w.Monoidal]
              (eId : F_id ≅ 𝟭 C) [NatTrans.IsMonoidal eId.hom]
              (α₁ : F_id ⟶ F_wp) (hα₁ : Functor.LaxMonoidal.ε F_id ≫ α₁.app (𝟙_ C) = Functor.LaxMonoidal.ε F_wp)
              (eCompP : F_p ⋙ F_w ≅ F_wp) [NatTrans.IsMonoidal eCompP.hom]
              (eCompQ : F_q ⋙ F_w ≅ F_wq) [NatTrans.IsMonoidal eCompQ.hom]
              (α₂ : F_wq ⟶ F_id) (hα₂ : Functor.LaxMonoidal.ε F_wq ≫ α₂.app (𝟙_ C) = Functor.LaxMonoidal.ε F_id),
              eId.inv.app (𝟙_ C) ≫ α₁.app (𝟙_ C) ≫ eCompP.inv.app (𝟙_ C) ≫
                F_w.map ((Functor.Monoidal.εIso F_p).symm ≪≫ Functor.Monoidal.εIso F_q).hom ≫
                eCompQ.hom.app (𝟙_ C) ≫ α₂.app (𝟙_ C) ≫ eId.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
          intro C C' _ _ _ _ F_id F_wp F_wq F_p F_q F_w _ _ _ _ _ _ eId _ α₁ hα₁ eCompP _ eCompQ _ α₂ hα₂
          have hId : Functor.LaxMonoidal.ε F_id ≫ eId.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
            NatTrans.IsMonoidal.unit (τ := eId.hom)
          have hId_inv : eId.inv.app (𝟙_ C) = Functor.LaxMonoidal.ε F_id := by
            calc eId.inv.app (𝟙_ C)
                = 𝟙 (𝟙_ C) ≫ eId.inv.app (𝟙_ C) := (Category.id_comp _).symm
              _ = (Functor.LaxMonoidal.ε F_id ≫ eId.hom.app (𝟙_ C)) ≫ eId.inv.app (𝟙_ C) := by rw [hId]
              _ = Functor.LaxMonoidal.ε F_id := by rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
          have hCompP_inv : Functor.LaxMonoidal.ε F_wp ≫ eCompP.inv.app (𝟙_ C) =
              Functor.LaxMonoidal.ε F_w ≫ F_w.map (Functor.LaxMonoidal.ε F_p) := by
            have h : (Functor.LaxMonoidal.ε F_w ≫ F_w.map (Functor.LaxMonoidal.ε F_p)) ≫
                eCompP.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε F_wp :=
              NatTrans.IsMonoidal.unit (τ := eCompP.hom)
            rw [← h, Category.assoc, Iso.hom_inv_id_app]
            exact Category.comp_id _
          have hlin : Functor.LaxMonoidal.ε F_p ≫
              ((Functor.Monoidal.εIso F_p).symm ≪≫ Functor.Monoidal.εIso F_q).hom =
              Functor.LaxMonoidal.ε F_q := by
            simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_hom,
              Functor.Monoidal.εIso_inv, Functor.Monoidal.ε_η_assoc]
          have hCompQ : (Functor.LaxMonoidal.ε F_w ≫ F_w.map (Functor.LaxMonoidal.ε F_q)) ≫
              eCompQ.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε F_wq :=
            NatTrans.IsMonoidal.unit (τ := eCompQ.hom)
          rw [hId_inv, reassoc_of% hα₁, reassoc_of% hCompP_inv,
            ← Functor.map_comp_assoc, hlin, ← Category.assoc, ← Category.assoc, hCompQ,
            reassoc_of% hα₂, hId]
        let := dmModulePullback_monoidal (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
        let := dmModulePullback_monoidal w hD hX
        let := dmModulePullback_monoidal p hX hD
        let := dmModulePullback_monoidal q hX hD
        let := dmModulePullback_monoidal (w ≫ₛ p) hX hX
        let := dmModulePullback_monoidal (w ≫ₛ q) hX hX
        have := dmModulePullbackId_isMonoidal hX
        have := dmModulePullbackComp_isMonoidal w p hX hD hX
        have := dmModulePullbackComp_isMonoidal w q hX hD hX
        rw [LinearizationUnitBody_iff]
        exact hAbstract _ _ _ _ _ _ (dmModulePullbackId hX)
          (dmModulePullbackCongr hX hX e₁).hom (dmModulePullbackCongr_ε hX hX e₁)
          (dmModulePullbackComp w p hX hD hX) (dmModulePullbackComp w q hX hD hX)
          (dmModulePullbackCongr hX hX e₂).hom (dmModulePullbackCongr_ε hX hX e₂)
      exact (twoTermUnitLaw_iff_body S G hX action hProd lin).mpr
        (hUnit hProd action.unitMap _ action.smul action.unitMap_snd.symm action.one_smul)
    cocycle := by
      have hCocycle :
          ∀ {T D : StackInGroupoids.{u}} (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
            (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
            (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a),
            letI := dmModulePullback_monoidal q hX hD
            letI := dmModulePullback_monoidal a hX hD
            LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃
              ((Functor.Monoidal.εIso (dmModulePullback q hX hD)).symm ≪≫
                Functor.Monoidal.εIso (dmModulePullback a hX hD)) := by
        intro T D hD hT m b r a q c₁ c₂ c₃
        have hStepAbstract :
            ∀ {C C' E : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} C'] [Category.{u + 1} E]
              [MonoidalCategory C] [MonoidalCategory C'] [MonoidalCategory E]
              (F_q F_a : C ⥤ C') (K : C' ⥤ E) (KA KQ : C ⥤ E)
              [F_q.Monoidal] [F_a.Monoidal] [K.Monoidal] [KA.Monoidal] [KQ.Monoidal]
              (eA : F_a ⋙ K ≅ KA) [NatTrans.IsMonoidal eA.hom]
              (eQ : F_q ⋙ K ≅ KQ) [NatTrans.IsMonoidal eQ.hom],
              Functor.LaxMonoidal.ε KA ≫
                eA.inv.app (𝟙_ C) ≫
                K.map ((Functor.Monoidal.εIso F_q).symm ≪≫ Functor.Monoidal.εIso F_a).inv ≫
                eQ.hom.app (𝟙_ C) =
              Functor.LaxMonoidal.ε KQ := by
          intro C C' E _ _ _ _ _ _ F_q F_a K KA KQ _ _ _ _ _ eA _ eQ _
          have h1 : Functor.LaxMonoidal.ε KA ≫ eA.inv.app (𝟙_ C) =
              Functor.LaxMonoidal.ε K ≫ K.map (Functor.LaxMonoidal.ε F_a) := by
            have h : (Functor.LaxMonoidal.ε K ≫ K.map (Functor.LaxMonoidal.ε F_a)) ≫
                eA.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε KA :=
              NatTrans.IsMonoidal.unit (τ := eA.hom)
            rw [← h, Category.assoc, Iso.hom_inv_id_app]
            exact Category.comp_id _
          have hlin_inv : Functor.LaxMonoidal.ε F_a ≫
              ((Functor.Monoidal.εIso F_q).symm ≪≫ Functor.Monoidal.εIso F_a).inv =
              Functor.LaxMonoidal.ε F_q := by
            simp only [Iso.trans_inv, Iso.symm_inv, Functor.Monoidal.εIso_hom,
              Functor.Monoidal.εIso_inv, Functor.Monoidal.ε_η_assoc]
          have h2 : (Functor.LaxMonoidal.ε K ≫ K.map (Functor.LaxMonoidal.ε F_q)) ≫
              eQ.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε KQ :=
            NatTrans.IsMonoidal.unit (τ := eQ.hom)
          rw [reassoc_of% h1, ← Functor.map_comp_assoc, hlin_inv, ← Category.assoc, h2]
        have hCocycleAbstract :
            ∀ {E : Type (u + 2)} [Category.{u + 1} E]
              {I MA MQ BA BQ RA RQ : E}
              (ε_ma : I ⟶ MA) [Epi ε_ma]
              (ε_mq : I ⟶ MQ) (ε_ba : I ⟶ BA) (ε_bq : I ⟶ BQ) (ε_ra : I ⟶ RA) (ε_rq : I ⟶ RQ)
              (sM : MA ⟶ MQ) (hsM : ε_ma ≫ sM = ε_mq)
              (c1 : MQ ⟶ RQ) (hc1 : ε_mq ≫ c1 = ε_rq)
              (c2 : MA ⟶ BA) (hc2 : ε_ma ≫ c2 = ε_ba)
              (sB : BA ⟶ BQ) (hsB : ε_ba ≫ sB = ε_bq)
              (c3 : BQ ⟶ RA) (hc3 : ε_bq ≫ c3 = ε_ra)
              (sR : RA ⟶ RQ) (hsR : ε_ra ≫ sR = ε_rq),
              sM ≫ c1 = (c2 ≫ sB) ≫ c3 ≫ sR := by
          intro E _ I MA MQ BA BQ RA RQ ε_ma _ ε_mq ε_ba ε_bq ε_ra ε_rq sM hsM c1 hc1 c2 hc2 sB hsB c3 hc3 sR hsR
          apply (cancel_epi ε_ma).mp
          rw [← Category.assoc, hsM, hc1]
          simp only [← Category.assoc]
          rw [hc2, hsB, hc3, hsR]
        let := dmModulePullback_monoidal q hX hD
        let := dmModulePullback_monoidal a hX hD
        let := dmModulePullback_monoidal m hD hT
        let := dmModulePullback_monoidal b hD hT
        let := dmModulePullback_monoidal r hD hT
        let := dmModulePullback_monoidal (m ≫ₛ a) hX hT
        let := dmModulePullback_monoidal (m ≫ₛ q) hX hT
        let := dmModulePullback_monoidal (b ≫ₛ a) hX hT
        let := dmModulePullback_monoidal (b ≫ₛ q) hX hT
        let := dmModulePullback_monoidal (r ≫ₛ a) hX hT
        let := dmModulePullback_monoidal (r ≫ₛ q) hX hT
        have := dmModulePullbackComp_isMonoidal m a hT hD hX
        have := dmModulePullbackComp_isMonoidal m q hT hD hX
        have := dmModulePullbackComp_isMonoidal b a hT hD hX
        have := dmModulePullbackComp_isMonoidal b q hT hD hX
        have := dmModulePullbackComp_isMonoidal r a hT hD hX
        have := dmModulePullbackComp_isMonoidal r q hT hD hX
        have hsM := hStepAbstract (dmModulePullback q hX hD) (dmModulePullback a hX hD)
          (dmModulePullback m hD hT) (dmModulePullback (m ≫ₛ a) hX hT)
          (dmModulePullback (m ≫ₛ q) hX hT)
          (dmModulePullbackComp m a hT hD hX) (dmModulePullbackComp m q hT hD hX)
        have hsB := hStepAbstract (dmModulePullback q hX hD) (dmModulePullback a hX hD)
          (dmModulePullback b hD hT) (dmModulePullback (b ≫ₛ a) hX hT)
          (dmModulePullback (b ≫ₛ q) hX hT)
          (dmModulePullbackComp b a hT hD hX) (dmModulePullbackComp b q hT hD hX)
        have hsR := hStepAbstract (dmModulePullback q hX hD) (dmModulePullback a hX hD)
          (dmModulePullback r hD hT) (dmModulePullback (r ≫ₛ a) hX hT)
          (dmModulePullback (r ≫ₛ q) hX hT)
          (dmModulePullbackComp r a hT hD hX) (dmModulePullbackComp r q hT hD hX)
        have hres := hCocycleAbstract
          (Functor.LaxMonoidal.ε (dmModulePullback (m ≫ₛ a) hX hT))
          (Functor.LaxMonoidal.ε (dmModulePullback (m ≫ₛ q) hX hT))
          (Functor.LaxMonoidal.ε (dmModulePullback (b ≫ₛ a) hX hT))
          (Functor.LaxMonoidal.ε (dmModulePullback (b ≫ₛ q) hX hT))
          (Functor.LaxMonoidal.ε (dmModulePullback (r ≫ₛ a) hX hT))
          (Functor.LaxMonoidal.ε (dmModulePullback (r ≫ₛ q) hX hT))
          _ hsM
          ((dmModulePullbackCongr hX hT c₁).hom.app (𝟙_ _)) (dmModulePullbackCongr_ε hX hT c₁)
          ((dmModulePullbackCongr hX hT c₂).hom.app (𝟙_ _)) (dmModulePullbackCongr_ε hX hT c₂)
          _ hsB
          ((dmModulePullbackCongr hX hT c₃).hom.app (𝟙_ _)) (dmModulePullbackCongr_ε hX hT c₃)
          _ hsR
        rw [LinearizationCocycleBody_iff, LinearizationCocycleLeft_eq,
          LinearizationCocycleToBq_eq, LinearizationCocycleFromRa_eq]
        simpa only [Category.assoc] using hres
      exact (twoTermCocycleLaw_iff_body S G hX action hProd hTriple lin).mpr
        (hCocycle hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
          action.faceDrop action.smul _
          (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
          (equivariantLinearization_hbq S G action)) }

/-- Characterization of the isomorphism of `dmStackModuleLinearization_unit`: it carries the
projection monoidal unit `ε` to the action monoidal unit `ε`. -/
theorem dmStackModuleLinearization_unit_ε
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)) :
    letI := dmModulePullback_monoidal
      (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
    letI := dmModulePullback_monoidal action.smul hX hProd
    Functor.LaxMonoidal.ε (dmModulePullback
        (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd) ≫
      (dmStackModuleLinearization_unit S G hX action hProd hTriple).lin.hom =
      Functor.LaxMonoidal.ε (dmModulePullback action.smul hX hProd) := by
  let := dmModulePullback_monoidal
    (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
  let := dmModulePullback_monoidal action.smul hX hProd
  dsimp only [dmStackModuleLinearization_unit]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.ε_η_assoc]

/-- The isomorphism underlying `dmStackModuleLinearization_retract`. -/
noncomputable def dmStackModuleLinearization_retract_lin
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M) (p : M ⟶ U) (hsplit : incl ≫ p = 𝟙 U)
    (hcomm : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map (p ≫ incl) ≫ linM.lin.hom =
      linM.lin.hom ≫ (dmModulePullback action.smul hX hProd).map (p ≫ incl)) :
    (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).obj U ≅
      (dmModulePullback action.smul hX hProd).obj U :=
  let F := dmModulePullback
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
  let A := dmModulePullback action.smul hX hProd
  have hcomm_inv : A.map (p ≫ incl) ≫ linM.lin.inv = linM.lin.inv ≫ F.map (p ≫ incl) := by
    apply (cancel_mono linM.lin.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hcomm, Iso.inv_hom_id_assoc]
  { hom := F.map incl ≫ linM.lin.hom ≫ A.map p
    inv := A.map incl ≫ linM.lin.inv ≫ F.map p
    hom_inv_id := by
      simp only [Category.assoc]
      rw [← A.map_comp_assoc, reassoc_of% hcomm_inv, Iso.hom_inv_id_assoc, ← F.map_comp,
        ← F.map_comp, Category.assoc, hsplit, Category.comp_id, hsplit, F.map_id]
    inv_hom_id := by
      simp only [Category.assoc]
      rw [← F.map_comp_assoc, reassoc_of% hcomm, Iso.inv_hom_id_assoc, ← A.map_comp,
        ← A.map_comp, Category.assoc, hsplit, Category.comp_id, hsplit, A.map_id] }

/-- The composite `pr^* incl ≫ linM ≫ act^* p` intertwines `incl`. -/
theorem dmStackModuleLinearization_retract_lin_map
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M) (p : M ⟶ U) (hsplit : incl ≫ p = 𝟙 U)
    (hcomm : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map (p ≫ incl) ≫ linM.lin.hom =
      linM.lin.hom ≫ (dmModulePullback action.smul hX hProd).map (p ≫ incl)) :
    (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map incl ≫ linM.lin.hom =
      (dmStackModuleLinearization_retract_lin S G hX action hProd hTriple linM incl p hsplit hcomm).hom ≫
        (dmModulePullback action.smul hX hProd).map incl := by
  dsimp only [dmStackModuleLinearization_retract_lin]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← hcomm,
    ← Functor.map_comp_assoc, ← Category.assoc incl p incl, hsplit, Category.id_comp]

/-- The restricted linearization satisfies the unit law. -/
theorem dmStackModuleLinearization_retract_unit_aux
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M) (p : M ⟶ U) (hsplit : incl ≫ p = 𝟙 U)
    (linU : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).obj U ≅ (dmModulePullback action.smul hX hProd).obj U)
    (hincl : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map incl ≫ linM.lin.hom =
      linU.hom ≫ (dmModulePullback action.smul hX hProd).map incl) :
    twoTermUnitLaw S G hX action hProd linU := by
  refine (twoTermUnitLaw_iff_body S G hX action hProd linU).mpr ?_
  have hm : LinearizationUnitBody hX hProd action.unitMap
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      action.smul action.unitMap_snd.symm action.one_smul linM.lin :=
    (twoTermUnitLaw_iff_body S G hX action hProd linM.lin).mp linM.unit
  rw [LinearizationUnitBody_iff] at hm ⊢
  have hn := linearizationUnitBody_naturality hX hProd action.unitMap
    (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
    action.smul action.unitMap_snd.symm action.one_smul linU linM.lin incl hincl
  rw [hm, Category.comp_id] at hn
  have h' := congrArg (· ≫ p) hn
  simp only [Category.assoc, hsplit] at h'
  exact h'

/-- Naturality along the retract inclusion for the cocycle equation of the restricted
linearization. -/
theorem dmStackModuleLinearization_retract_cocycle_aux_heq
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M)
    (linU : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).obj U ≅ (dmModulePullback action.smul hX hProd).obj U)
    (hincl : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map incl ≫ linM.lin.hom =
      linU.hom ≫ (dmModulePullback action.smul hX hProd).map incl) :
    LinearizationCocycleLeft hX hProd hTriple
        action.mulWhisker action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) linU ≫
        (dmModulePullback (action.faceDrop ≫ₛ
          groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hTriple).map incl =
      (LinearizationCocycleToBq hX hProd hTriple action.mulWhisker
          (action.assoc ≫ₛ action.actWhisker) action.smul
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          action.mul_smul linU ≫
        (dmModulePullbackCongr hX hTriple (equivariantLinearization_hbq S G action)).hom.app U ≫
        LinearizationCocycleFromRa hX hProd hTriple action.faceDrop action.smul
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          linU) ≫
        (dmModulePullback (action.faceDrop ≫ₛ
          groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hTriple).map incl := by
  have hm : LinearizationCocycleBody hX hProd hTriple action.mulWhisker
      (action.assoc ≫ₛ action.actWhisker) action.faceDrop action.smul
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
      (equivariantLinearization_hbq S G action) linM.lin :=
    (twoTermCocycleLaw_iff_body S G hX action hProd hTriple linM.lin).mp linM.cocycle
  rw [LinearizationCocycleBody_iff] at hm
  have hn := linearizationCocycleBody_naturality hX hProd hTriple
    action.mulWhisker (action.assoc ≫ₛ action.actWhisker) action.faceDrop action.smul
    (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
    (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
    (equivariantLinearization_hbq S G action) linU linM.lin incl hincl
  rw [hn.1, hn.2, hm]

/-- The restricted linearization satisfies the cocycle law. -/
theorem dmStackModuleLinearization_retract_cocycle_aux
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M) (p : M ⟶ U) (hsplit : incl ≫ p = 𝟙 U)
    (linU : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).obj U ≅ (dmModulePullback action.smul hX hProd).obj U)
    (hincl : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map incl ≫ linM.lin.hom =
      linU.hom ≫ (dmModulePullback action.smul hX hProd).map incl) :
    twoTermCocycleLaw S G hX action hProd hTriple linU := by
  refine (twoTermCocycleLaw_iff_body S G hX action hProd hTriple linU).mpr ?_
  rw [LinearizationCocycleBody_iff]
  have heq := dmStackModuleLinearization_retract_cocycle_aux_heq
    S G hX action hProd hTriple linM incl linU hincl
  let F := dmModulePullback (action.faceDrop ≫ₛ
      groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hTriple
  haveI : Mono (F.map incl) := SplitMono.mono ⟨F.map p, by
    rw [← CategoryTheory.Functor.map_comp, hsplit, CategoryTheory.Functor.map_id]⟩
  exact (cancel_mono (F.map incl)).mp heq

/-- Restrict a `G`-linearization to a retract cut out by an equivariant idempotent. -/
noncomputable def dmStackModuleLinearization_retract
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M U : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM : DmStackModuleLinearization S G hX action hProd hTriple M)
    (incl : U ⟶ M) (p : M ⟶ U) (hsplit : incl ≫ p = 𝟙 U)
    (hcomm : (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map (p ≫ incl) ≫ linM.lin.hom =
      linM.lin.hom ≫ (dmModulePullback action.smul hX hProd).map (p ≫ incl)) :
    DmStackModuleLinearization S G hX action hProd hTriple U :=
  let linU := dmStackModuleLinearization_retract_lin S G hX action hProd hTriple linM incl p hsplit hcomm
  let hincl := dmStackModuleLinearization_retract_lin_map S G hX action hProd hTriple linM incl p hsplit hcomm
  { lin := linU
    unit := dmStackModuleLinearization_retract_unit_aux S G hX action hProd hTriple linM incl p hsplit linU hincl
    cocycle := dmStackModuleLinearization_retract_cocycle_aux S G hX action hProd hTriple linM incl p hsplit linU hincl }

/-- Binary biproduct of two `G`-linearizations. -/
noncomputable def dmStackModuleLinearization_biprod
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M₁ M₂ : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin₁ : DmStackModuleLinearization S G hX action hProd hTriple M₁)
    (lin₂ : DmStackModuleLinearization S G hX action hProd hTriple M₂) :
    DmStackModuleLinearization S G hX action hProd hTriple (M₁ ⊞ M₂) :=
  let F := dmModulePullback
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
  let A := dmModulePullback action.smul hX hProd
  haveI : F.Additive := dmModulePullback_additive _ hX hProd
  haveI : A.Additive := dmModulePullback_additive action.smul hX hProd
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  haveI : PreservesBinaryBiproducts A := preservesBinaryBiproducts_of_preservesBiproducts A
  let lin : F.obj (M₁ ⊞ M₂) ≅ A.obj (M₁ ⊞ M₂) :=
    F.mapBiprod M₁ M₂ ≪≫ biprod.mapIso lin₁.lin lin₂.lin ≪≫ (A.mapBiprod M₁ M₂).symm
  have hinl : F.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ≫ lin.hom =
      lin₁.lin.hom ≫ A.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) := by
    apply (cancel_mono (A.mapBiprod M₁ M₂).hom).mp
    dsimp only [lin]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hFl : F.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ≫ (F.mapBiprod M₁ M₂).hom = biprod.inl := by
      apply biprod.hom_ext
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp,
          biprod.inl_fst, F.map_id, biprod.inl_fst]
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp,
          biprod.inl_snd, F.map_zero, biprod.inl_snd]
    have hAl : A.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ≫ (A.mapBiprod M₁ M₂).hom = biprod.inl := by
      apply biprod.hom_ext
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← A.map_comp,
          biprod.inl_fst, A.map_id, biprod.inl_fst]
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← A.map_comp,
          biprod.inl_snd, A.map_zero, biprod.inl_snd]
    rw [reassoc_of% hFl, hAl, biprod.mapIso_hom, biprod.inl_map]
  have hinr : F.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ≫ lin.hom =
      lin₂.lin.hom ≫ A.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) := by
    apply (cancel_mono (A.mapBiprod M₁ M₂).hom).mp
    dsimp only [lin]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hFr : F.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ≫ (F.mapBiprod M₁ M₂).hom = biprod.inr := by
      apply biprod.hom_ext
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp,
          biprod.inr_fst, F.map_zero, biprod.inr_fst]
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp,
          biprod.inr_snd, F.map_id, biprod.inr_snd]
    have hAr : A.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ≫ (A.mapBiprod M₁ M₂).hom = biprod.inr := by
      apply biprod.hom_ext
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← A.map_comp,
          biprod.inr_fst, A.map_zero, biprod.inr_fst]
      · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← A.map_comp,
          biprod.inr_snd, A.map_id, biprod.inr_snd]
    rw [reassoc_of% hFr, hAr, biprod.mapIso_hom, biprod.inr_map]
  { lin := lin
    unit := by
      have hBipUnit :
          ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
            (w : StackInGroupoids.Hom X D) (pr a : StackInGroupoids.Hom D X)
            (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ pr)
            (e₂ : w ≫ₛ a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
            (l₁ : (dmModulePullback pr hX hD).obj M₁ ≅ (dmModulePullback a hX hD).obj M₁)
            (l₂ : (dmModulePullback pr hX hD).obj M₂ ≅ (dmModulePullback a hX hD).obj M₂)
            (l : (dmModulePullback pr hX hD).obj (M₁ ⊞ M₂) ≅ (dmModulePullback a hX hD).obj (M₁ ⊞ M₂)),
            (dmModulePullback pr hX hD).map biprod.inl ≫ l.hom =
              l₁.hom ≫ (dmModulePullback a hX hD).map biprod.inl →
            (dmModulePullback pr hX hD).map biprod.inr ≫ l.hom =
              l₂.hom ≫ (dmModulePullback a hX hD).map biprod.inr →
            LinearizationUnitBody hX hD w pr a e₁ e₂ l₁ →
            LinearizationUnitBody hX hD w pr a e₁ e₂ l₂ →
            LinearizationUnitBody hX hD w pr a e₁ e₂ l := by
        intro D hD w pr a e₁ e₂ l₁ l₂ l hl hr h1 h2
        rw [LinearizationUnitBody_iff] at h1 h2 ⊢
        apply biprod.hom_ext'
        · have hn := linearizationUnitBody_naturality hX hD w pr a e₁ e₂ l₁ l biprod.inl hl
          simpa only [Functor.id_obj, h1, Category.id_comp, Category.comp_id] using hn.symm
        · have hn := linearizationUnitBody_naturality hX hD w pr a e₁ e₂ l₂ l biprod.inr hr
          simpa only [Functor.id_obj, h2, Category.id_comp, Category.comp_id] using hn.symm
      exact (twoTermUnitLaw_iff_body S G hX action hProd lin).mpr
        (hBipUnit hProd action.unitMap _ action.smul action.unitMap_snd.symm action.one_smul
          lin₁.lin lin₂.lin lin hinl hinr
          ((twoTermUnitLaw_iff_body S G hX action hProd lin₁.lin).mp lin₁.unit)
          ((twoTermUnitLaw_iff_body S G hX action hProd lin₂.lin).mp lin₂.unit))
    cocycle := by
      have hBipCoc :
          ∀ {T D : StackInGroupoids.{u}} (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
            (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
            (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
            (l₁ : (dmModulePullback q hX hD).obj M₁ ≅ (dmModulePullback a hX hD).obj M₁)
            (l₂ : (dmModulePullback q hX hD).obj M₂ ≅ (dmModulePullback a hX hD).obj M₂)
            (l : (dmModulePullback q hX hD).obj (M₁ ⊞ M₂) ≅ (dmModulePullback a hX hD).obj (M₁ ⊞ M₂)),
            (dmModulePullback q hX hD).map biprod.inl ≫ l.hom =
              l₁.hom ≫ (dmModulePullback a hX hD).map biprod.inl →
            (dmModulePullback q hX hD).map biprod.inr ≫ l.hom =
              l₂.hom ≫ (dmModulePullback a hX hD).map biprod.inr →
            LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ l₁ →
            LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ l₂ →
            LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ l := by
        intro T D hD hT m b r a q c₁ c₂ c₃ l₁ l₂ l hl hr h1 h2
        rw [LinearizationCocycleBody_iff] at h1 h2 ⊢
        let Tfun := dmModulePullback (m ≫ₛ a) hX hT
        have : Tfun.Additive := dmModulePullback_additive _ hX hT
        have : PreservesBinaryBiproducts Tfun := preservesBinaryBiproducts_of_preservesBiproducts Tfun
        apply (cancel_epi (Tfun.mapBiprod M₁ M₂).inv).mp
        apply biprod.hom_ext'
        · have hTl : biprod.inl ≫ (Tfun.mapBiprod M₁ M₂).inv = Tfun.map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) := by
            apply (cancel_mono (Tfun.mapBiprod M₁ M₂).hom).mp
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            apply biprod.hom_ext
            · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← Tfun.map_comp,
                biprod.inl_fst, Tfun.map_id, Category.comp_id]
            · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← Tfun.map_comp,
                biprod.inl_snd, Tfun.map_zero, Category.comp_id]
          have hn := linearizationCocycleBody_naturality hX hD hT m b r a q c₁ c₂ c₃ l₁ l biprod.inl hl
          dsimp only [LinearizationCocycleLeft, LinearizationCocycleToBq,
            LinearizationCocycleFromRa] at hn h1 ⊢
          simp only [Category.assoc] at hn h1 ⊢
          simp only [reassoc_of% hTl]
          rw [← hn.1, ← hn.2]
          have hh := congrArg (fun x : (dmModulePullback (m ≫ₛ a) hX hT).obj M₁ ⟶
              (dmModulePullback (r ≫ₛ q) hX hT).obj M₁ =>
            x ≫ (dmModulePullback (r ≫ₛ q) hX hT).map (biprod.inl : M₁ ⟶ M₁ ⊞ M₂)) h1
          simp only [Category.assoc] at hh
          exact hh
        · have hTr : biprod.inr ≫ (Tfun.mapBiprod M₁ M₂).inv = Tfun.map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) := by
            apply (cancel_mono (Tfun.mapBiprod M₁ M₂).hom).mp
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            apply biprod.hom_ext
            · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← Tfun.map_comp,
                biprod.inr_fst, Tfun.map_zero, Category.comp_id]
            · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← Tfun.map_comp,
                biprod.inr_snd, Tfun.map_id, Category.comp_id]
          have hn := linearizationCocycleBody_naturality hX hD hT m b r a q c₁ c₂ c₃ l₂ l biprod.inr hr
          dsimp only [LinearizationCocycleLeft, LinearizationCocycleToBq,
            LinearizationCocycleFromRa] at hn h2 ⊢
          simp only [Category.assoc] at hn h2 ⊢
          simp only [reassoc_of% hTr]
          rw [← hn.1, ← hn.2]
          have hh := congrArg (fun x : (dmModulePullback (m ≫ₛ a) hX hT).obj M₂ ⟶
              (dmModulePullback (r ≫ₛ q) hX hT).obj M₂ =>
            x ≫ (dmModulePullback (r ≫ₛ q) hX hT).map (biprod.inr : M₂ ⟶ M₁ ⊞ M₂)) h2
          simp only [Category.assoc] at hh
          exact hh
      exact (twoTermCocycleLaw_iff_body S G hX action hProd hTriple lin).mpr
        (hBipCoc hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
          action.faceDrop action.smul _
          (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
          (equivariantLinearization_hbq S G action) lin₁.lin lin₂.lin lin hinl hinr
          ((twoTermCocycleLaw_iff_body S G hX action hProd hTriple lin₁.lin).mp lin₁.cocycle)
          ((twoTermCocycleLaw_iff_body S G hX action hProd hTriple lin₂.lin).mp lin₂.cocycle)) }

/-- Projection `biprod.fst` is equivariant for the binary biproduct linearization. -/
theorem dmStackModuleLinearization_biprod_fst
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M₁ M₂ : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin₁ : DmStackModuleLinearization S G hX action hProd hTriple M₁)
    (lin₂ : DmStackModuleLinearization S G hX action hProd hTriple M₂) :
    (dmStackModuleLinearization_biprod S G hX action hProd hTriple lin₁ lin₂).lin.hom ≫
      (dmModulePullback action.smul hX hProd).map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) =
    (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) ≫ lin₁.lin.hom := by
  let F := dmModulePullback
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
  let A := dmModulePullback action.smul hX hProd
  have : F.Additive := dmModulePullback_additive _ hX hProd
  have : A.Additive := dmModulePullback_additive action.smul hX hProd
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have : PreservesBinaryBiproducts A := preservesBinaryBiproducts_of_preservesBiproducts A
  dsimp only [dmStackModuleLinearization_biprod]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hAfst : (A.mapBiprod M₁ M₂).inv ≫ A.map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) = biprod.fst := by
    apply (cancel_epi (A.mapBiprod M₁ M₂).hom).mp
    rw [Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_fst]
  have hFfst : (F.mapBiprod M₁ M₂).hom ≫ biprod.fst = F.map (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) := by
    rw [Functor.mapBiprod_hom, biprod.lift_fst]
  rw [hAfst, biprod.mapIso_hom, biprod.map_fst, ← Category.assoc, hFfst]

/-- The binary biproduct linearization intertwines `biprod.map f g` when the summands do. -/
theorem dmStackModuleLinearization_biprod_map
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M₁ M₂ N₁ N₂ : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (linM₁ : DmStackModuleLinearization S G hX action hProd hTriple M₁)
    (linM₂ : DmStackModuleLinearization S G hX action hProd hTriple M₂)
    (linN₁ : DmStackModuleLinearization S G hX action hProd hTriple N₁)
    (linN₂ : DmStackModuleLinearization S G hX action hProd hTriple N₂)
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂)
    (hf : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).map f ≫ linN₁.lin.hom =
      linM₁.lin.hom ≫ (dmModulePullback action.smul hX hProd).map f)
    (hg : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).map g ≫ linN₂.lin.hom =
      linM₂.lin.hom ≫ (dmModulePullback action.smul hX hProd).map g) :
    (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).map (biprod.map f g) ≫
      (dmStackModuleLinearization_biprod S G hX action hProd hTriple linN₁ linN₂).lin.hom =
    (dmStackModuleLinearization_biprod S G hX action hProd hTriple linM₁ linM₂).lin.hom ≫
      (dmModulePullback action.smul hX hProd).map (biprod.map f g) := by
  let F := dmModulePullback
    (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hProd
  let A := dmModulePullback action.smul hX hProd
  have : F.Additive := dmModulePullback_additive _ hX hProd
  have : A.Additive := dmModulePullback_additive action.smul hX hProd
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have : PreservesBinaryBiproducts A := preservesBinaryBiproducts_of_preservesBiproducts A
  have hFmap : F.map (biprod.map f g) ≫ (F.mapBiprod N₁ N₂).hom =
      (F.mapBiprod M₁ M₂).hom ≫ biprod.map (F.map f) (F.map g) := by
    apply biprod.hom_ext
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← F.map_comp, biprod.map_fst,
        F.map_comp, Category.assoc, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← F.map_comp, biprod.map_snd,
        F.map_comp, Category.assoc, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
  have hAmap : A.map (biprod.map f g) ≫ (A.mapBiprod N₁ N₂).hom =
      (A.mapBiprod M₁ M₂).hom ≫ biprod.map (A.map f) (A.map g) := by
    apply biprod.hom_ext
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, ← A.map_comp, biprod.map_fst,
        A.map_comp, Category.assoc, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
    · rw [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, ← A.map_comp, biprod.map_snd,
        A.map_comp, Category.assoc, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
  have hcomp : biprod.map (F.map f) (F.map g) ≫ biprod.map linN₁.lin.hom linN₂.lin.hom =
      biprod.map linM₁.lin.hom linM₂.lin.hom ≫ biprod.map (A.map f) (A.map g) := by
    apply biprod.hom_ext
    · have hF_fst : biprod.map (F.map f) (F.map g) ≫
            (biprod.fst : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₁) =
          (biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫ F.map f := biprod.map_fst _ _
      have hN_fst : biprod.map linN₁.lin.hom linN₂.lin.hom ≫
            (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁) =
          (biprod.fst : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₁) ≫ linN₁.lin.hom := biprod.map_fst _ _
      have hM_fst : biprod.map linM₁.lin.hom linM₂.lin.hom ≫
            (biprod.fst : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₁) =
          (biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫ linM₁.lin.hom := biprod.map_fst _ _
      have hA_fst : biprod.map (A.map f) (A.map g) ≫
            (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁) =
          (biprod.fst : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₁) ≫ A.map f := biprod.map_fst _ _
      calc
        (biprod.map (F.map f) (F.map g) ≫ biprod.map linN₁.lin.hom linN₂.lin.hom) ≫
            (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁)
            = biprod.map (F.map f) (F.map g) ≫
                (biprod.map linN₁.lin.hom linN₂.lin.hom ≫
                  (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁)) := Category.assoc _ _ _
        _ = biprod.map (F.map f) (F.map g) ≫
              ((biprod.fst : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₁) ≫ linN₁.lin.hom) := by rw [hN_fst]
        _ = (biprod.map (F.map f) (F.map g) ≫
                (biprod.fst : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₁)) ≫ linN₁.lin.hom :=
              (Category.assoc _ _ _).symm
        _ = ((biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫ F.map f) ≫ linN₁.lin.hom := by
              rw [hF_fst]
        _ = (biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫ (F.map f ≫ linN₁.lin.hom) :=
              Category.assoc _ _ _
        _ = (biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫
              (linM₁.lin.hom ≫ A.map f) := by rw [hf]
        _ = ((biprod.fst : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₁) ≫ linM₁.lin.hom) ≫ A.map f :=
              (Category.assoc _ _ _).symm
        _ = (biprod.map linM₁.lin.hom linM₂.lin.hom ≫
                (biprod.fst : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₁)) ≫ A.map f := by rw [hM_fst]
        _ = biprod.map linM₁.lin.hom linM₂.lin.hom ≫
              ((biprod.fst : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₁) ≫ A.map f) :=
              Category.assoc _ _ _
        _ = biprod.map linM₁.lin.hom linM₂.lin.hom ≫
              (biprod.map (A.map f) (A.map g) ≫
                (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁)) := by rw [hA_fst]
        _ = (biprod.map linM₁.lin.hom linM₂.lin.hom ≫
                biprod.map (A.map f) (A.map g)) ≫
              (biprod.fst : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₁) := (Category.assoc _ _ _).symm
    · have hF_snd : biprod.map (F.map f) (F.map g) ≫
            (biprod.snd : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₂) =
          (biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫ F.map g := biprod.map_snd _ _
      have hN_snd : biprod.map linN₁.lin.hom linN₂.lin.hom ≫
            (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂) =
          (biprod.snd : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₂) ≫ linN₂.lin.hom := biprod.map_snd _ _
      have hM_snd : biprod.map linM₁.lin.hom linM₂.lin.hom ≫
            (biprod.snd : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₂) =
          (biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫ linM₂.lin.hom := biprod.map_snd _ _
      have hA_snd : biprod.map (A.map f) (A.map g) ≫
            (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂) =
          (biprod.snd : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₂) ≫ A.map g := biprod.map_snd _ _
      calc
        (biprod.map (F.map f) (F.map g) ≫ biprod.map linN₁.lin.hom linN₂.lin.hom) ≫
            (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂)
            = biprod.map (F.map f) (F.map g) ≫
                (biprod.map linN₁.lin.hom linN₂.lin.hom ≫
                  (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂)) := Category.assoc _ _ _
        _ = biprod.map (F.map f) (F.map g) ≫
              ((biprod.snd : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₂) ≫ linN₂.lin.hom) := by rw [hN_snd]
        _ = (biprod.map (F.map f) (F.map g) ≫
                (biprod.snd : F.obj N₁ ⊞ F.obj N₂ ⟶ F.obj N₂)) ≫ linN₂.lin.hom :=
              (Category.assoc _ _ _).symm
        _ = ((biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫ F.map g) ≫ linN₂.lin.hom := by
              rw [hF_snd]
        _ = (biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫ (F.map g ≫ linN₂.lin.hom) :=
              Category.assoc _ _ _
        _ = (biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫
              (linM₂.lin.hom ≫ A.map g) := by rw [hg]
        _ = ((biprod.snd : F.obj M₁ ⊞ F.obj M₂ ⟶ F.obj M₂) ≫ linM₂.lin.hom) ≫ A.map g :=
              (Category.assoc _ _ _).symm
        _ = (biprod.map linM₁.lin.hom linM₂.lin.hom ≫
                (biprod.snd : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₂)) ≫ A.map g := by rw [hM_snd]
        _ = biprod.map linM₁.lin.hom linM₂.lin.hom ≫
              ((biprod.snd : A.obj M₁ ⊞ A.obj M₂ ⟶ A.obj M₂) ≫ A.map g) :=
              Category.assoc _ _ _
        _ = biprod.map linM₁.lin.hom linM₂.lin.hom ≫
              (biprod.map (A.map f) (A.map g) ≫
                (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂)) := by rw [hA_snd]
        _ = (biprod.map linM₁.lin.hom linM₂.lin.hom ≫
                biprod.map (A.map f) (A.map g)) ≫
              (biprod.snd : A.obj N₁ ⊞ A.obj N₂ ⟶ A.obj N₂) := (Category.assoc _ _ _).symm
  dsimp only [dmStackModuleLinearization_biprod]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, biprod.mapIso_hom]
  change F.map (biprod.map f g) ≫ (F.mapBiprod N₁ N₂).hom ≫
        biprod.map linN₁.lin.hom linN₂.lin.hom ≫ (A.mapBiprod N₁ N₂).inv =
      (F.mapBiprod M₁ M₂).hom ≫ biprod.map linM₁.lin.hom linM₂.lin.hom ≫
        (A.mapBiprod M₁ M₂).inv ≫ A.map (biprod.map f g)
  apply (cancel_mono (A.mapBiprod N₁ N₂).hom).mp
  simp only [Category.assoc]
  conv_lhs => rw [← Category.assoc]
  rw [hFmap]
  conv_rhs => rw [hAmap]
  rw [Iso.inv_hom_id_assoc]
  rw [Iso.inv_hom_id]
  rw [Category.comp_id]
  simp only [Category.assoc]
  exact congrArg (fun k => (F.mapBiprod M₁ M₂).hom ≫ k) hcomp
/-- Finite biproduct of `G`-linearizations. -/
noncomputable def dmStackModuleLinearization_biproduct
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {idx : Type} [Fintype idx]
    (M : idx → SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (lins : ∀ i : idx, DmStackModuleLinearization S G hX action hProd hTriple (M i)) :
    DmStackModuleLinearization S G hX action hProd hTriple (⨁ M) :=
  haveI : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).Additive := dmModulePullback_additive _ hX hProd
  haveI : (dmModulePullback action.smul hX hProd).Additive :=
    dmModulePullback_additive action.smul hX hProd
  let lin : (dmModulePullback
      (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj (⨁ M) ≅
      (dmModulePullback action.smul hX hProd).obj (⨁ M) :=
    (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).mapBiproduct M ≪≫
      biproduct.mapIso (fun i => (lins i).lin) ≪≫
      ((dmModulePullback action.smul hX hProd).mapBiproduct M).symm
  have hincl : ∀ i : idx,
      (dmModulePullback
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd).map (biproduct.ι M i) ≫ lin.hom =
        (lins i).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map (biproduct.ι M i) := by
    intro i
    apply (cancel_mono ((dmModulePullback action.smul hX hProd).mapBiproduct M).hom).mp
    dsimp only [lin]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hFι : (dmModulePullback
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hProd).map (biproduct.ι M i) ≫
        ((dmModulePullback
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hProd).mapBiproduct M).hom =
        biproduct.ι ((dmModulePullback
          (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hProd).obj ∘ M) i := by
      have h1 : biproduct.ι ((dmModulePullback
            (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
            hX hProd).obj ∘ M) i ≫
          ((dmModulePullback
            (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
            hX hProd).mapBiproduct M).inv =
          (dmModulePullback
            (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
            hX hProd).map (biproduct.ι M i) := by
        rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
      rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hAι : (dmModulePullback action.smul hX hProd).map (biproduct.ι M i) ≫
        ((dmModulePullback action.smul hX hProd).mapBiproduct M).hom =
        biproduct.ι ((dmModulePullback action.smul hX hProd).obj ∘ M) i := by
      have h1 : biproduct.ι ((dmModulePullback action.smul hX hProd).obj ∘ M) i ≫
          ((dmModulePullback action.smul hX hProd).mapBiproduct M).inv =
          (dmModulePullback action.smul hX hProd).map (biproduct.ι M i) := by
        rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
      rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hFι, hAι, biproduct.mapIso_hom, biproduct.ι_map]
    rfl
  { lin := lin
    unit := by
      have hProdUnit :
          ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
            (w : StackInGroupoids.Hom X D) (pr a : StackInGroupoids.Hom D X)
            (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ pr)
            (e₂ : w ≫ₛ a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
            (li : ∀ i : idx, (dmModulePullback pr hX hD).obj (M i) ≅ (dmModulePullback a hX hD).obj (M i))
            (l : (dmModulePullback pr hX hD).obj (⨁ M) ≅ (dmModulePullback a hX hD).obj (⨁ M)),
            (∀ i, (dmModulePullback pr hX hD).map (biproduct.ι M i) ≫ l.hom =
              (li i).hom ≫ (dmModulePullback a hX hD).map (biproduct.ι M i)) →
            (∀ i, LinearizationUnitBody hX hD w pr a e₁ e₂ (li i)) →
            LinearizationUnitBody hX hD w pr a e₁ e₂ l := by
        intro D hD w pr a e₁ e₂ li l hinc hi
        rw [LinearizationUnitBody_iff]
        apply biproduct.hom_ext'
        intro i
        have hn := linearizationUnitBody_naturality hX hD w pr a e₁ e₂ (li i) l (biproduct.ι M i) (hinc i)
        have hii := (LinearizationUnitBody_iff hX hD w pr a e₁ e₂ (li i)).mp (hi i)
        simpa only [Functor.id_obj, hii, Category.id_comp, Category.comp_id] using hn.symm
      exact (twoTermUnitLaw_iff_body S G hX action hProd lin).mpr
        (hProdUnit hProd action.unitMap _ action.smul action.unitMap_snd.symm action.one_smul
          (fun i => (lins i).lin) lin hincl
          (fun i => (twoTermUnitLaw_iff_body S G hX action hProd (lins i).lin).mp (lins i).unit))
    cocycle := by
      have hProdCoc :
          ∀ {T D : StackInGroupoids.{u}} (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
            (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
            (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
            (li : ∀ i : idx, (dmModulePullback q hX hD).obj (M i) ≅ (dmModulePullback a hX hD).obj (M i))
            (l : (dmModulePullback q hX hD).obj (⨁ M) ≅ (dmModulePullback a hX hD).obj (⨁ M)),
            (∀ i, (dmModulePullback q hX hD).map (biproduct.ι M i) ≫ l.hom =
              (li i).hom ≫ (dmModulePullback a hX hD).map (biproduct.ι M i)) →
            (∀ i, LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ (li i)) →
            LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ l := by
        intro T D hD hT m b r a q c₁ c₂ c₃ li l hinc hi
        rw [LinearizationCocycleBody_iff]
        let Tfun := dmModulePullback (m ≫ₛ a) hX hT
        have : Tfun.Additive := dmModulePullback_additive _ hX hT
        apply (cancel_epi (Tfun.mapBiproduct M).inv).mp
        apply biproduct.hom_ext'
        intro i
        have hTι : biproduct.ι (Tfun.obj ∘ M) i ≫ (Tfun.mapBiproduct M).inv =
            Tfun.map (biproduct.ι M i) := by
          rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
        have hn := linearizationCocycleBody_naturality hX hD hT m b r a q c₁ c₂ c₃ (li i) l
          (biproduct.ι M i) (hinc i)
        have hii := (LinearizationCocycleBody_iff hX hD hT m b r a q c₁ c₂ c₃ (li i)).mp (hi i)
        dsimp only [LinearizationCocycleLeft, LinearizationCocycleToBq,
          LinearizationCocycleFromRa] at hn hii ⊢
        simp only [Category.assoc] at hn hii ⊢
        simp only [reassoc_of% hTι]
        rw [← hn.1, ← hn.2]
        have hh := congrArg (fun x : (dmModulePullback (m ≫ₛ a) hX hT).obj (M i) ⟶
            (dmModulePullback (r ≫ₛ q) hX hT).obj (M i) =>
          x ≫ (dmModulePullback (r ≫ₛ q) hX hT).map (biproduct.ι M i)) hii
        simp only [Category.assoc] at hh
        exact hh
      exact (twoTermCocycleLaw_iff_body S G hX action hProd hTriple lin).mpr
        (hProdCoc hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
          action.faceDrop action.smul _
          (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
          (equivariantLinearization_hbq S G action) (fun i => (lins i).lin) lin hincl
          (fun i => (twoTermCocycleLaw_iff_body S G hX action hProd hTriple (lins i).lin).mp
            (lins i).cocycle)) }

end HodgeAtoms
