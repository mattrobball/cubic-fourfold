module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre

/-! # A 2-fibre product of schemes over a stack, from descent data

Let `h_A ⟶ D` and `h_B ⟶ D` classify objects `x_A` and `x_B` of a stack in groupoids `D`. If the
pairs of a map `t : T ⟶ B` and an isomorphism `q^* x_A ≅ t^* x_B` correspond to the lifts `T ⟶ W`
of `q : T ⟶ A`, compatibly with base change, then `h_W` is the 2-fibre product.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] CategoryTheory.uliftCategory

/-- Conjugating the base change of a morphism by comparison isomorphisms is the base change of the
conjugated morphism. -/
theorem conj_map_transport {C : Type*} {C' : Type*} [Category C] [Category C'] (F : C ⥤ C')
    {x₁ x₂ y₁ y₂ : C} (α : x₁ ≅ y₁) (β : x₂ ≅ y₂) (i : x₁ ⟶ x₂) {X₁ X₂ Y₁ Y₂ : C'}
    (n₁ : X₁ ≅ F.obj x₁) (n₂ : X₂ ≅ F.obj x₂) (α' : X₁ ≅ Y₁) (β' : X₂ ≅ Y₂)
    (m₁ : Y₁ ⟶ F.obj y₁) (m₂ : Y₂ ⟶ F.obj y₂) (m₂' : F.obj y₂ ⟶ Y₂)
    (h₁ : n₁.hom ≫ F.map α.hom = α'.hom ≫ m₁) (h₂ : n₂.hom ≫ F.map β.hom = β'.hom ≫ m₂)
    (hm : m₂ ≫ m₂' = 𝟙 _) :
    α'.inv ≫ (n₁.hom ≫ F.map i ≫ n₂.inv) ≫ β'.hom =
      m₁ ≫ F.map (α.inv ≫ i ≫ β.hom) ≫ m₂' := by
  have e2 : n₂.inv ≫ β'.hom = F.map β.hom ≫ m₂' := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h₂, Category.assoc, hm, Category.comp_id]
  have e1 : α'.inv ≫ n₁.hom = m₁ ≫ F.map α.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₁, Category.assoc, ← F.map_comp, α.hom_inv_id,
      F.map_id, Category.comp_id]
  calc α'.inv ≫ (n₁.hom ≫ F.map i ≫ n₂.inv) ≫ β'.hom
      = (α'.inv ≫ n₁.hom) ≫ F.map i ≫ n₂.inv ≫ β'.hom := by simp only [Category.assoc]
    _ = (m₁ ≫ F.map α.inv) ≫ F.map i ≫ F.map β.hom ≫ m₂' := by rw [e1, e2]
    _ = _ := by simp only [Category.assoc, F.map_comp]

/-- Let `cA : h_A ⟶ D` and `cB : h_B ⟶ D` classify the objects `objA` and `objB`. Let `Dat q`, for
`q : T ⟶ A`, be data equivalent to a map `t : T ⟶ B` with a morphism `q^* objA ⟶ t^* objB`, and
also equivalent to the lifts `T ⟶ W` of `q` along `r : W ⟶ A`, both compatibly with base change.
Then `h_W` is the 2-fibre product of `cA` and `cB`, as a stack over `h_A`. -/
theorem exists_twoFiber_scheme_overEquiv_of_data {D : StackInGroupoids.{u}} {A B W : Scheme.{u}}
    (cA : StackInGroupoids.Hom (schemeStack A) D) (cB : StackInGroupoids.Hom (schemeStack B) D)
    (r : W ⟶ A) (objA : D.toSchPseudofunctor.obj ⟨op A⟩) (objB : D.toSchPseudofunctor.obj ⟨op B⟩)
    (isoA : ∀ {T : Scheme.{u}} (qa : T ⟶ A), (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅
      (D.toSchPseudofunctor.map qa.op.toLoc).toFunctor.obj objA)
    (isoB : ∀ {T : Scheme.{u}} (qb : T ⟶ B), (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩ ≅
      (D.toSchPseudofunctor.map qb.op.toLoc).toFunctor.obj objB)
    (natA : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (qa : T ⟶ A),
      (Cat.Hom.toNatIso (cA.naturality s.op.toLoc)).hom.app ⟨⟨qa⟩⟩ ≫
          (D.toSchPseudofunctor.map s.op.toLoc).toFunctor.map (isoA qa).hom =
        (isoA (s ≫ qa)).hom ≫
          (D.toSchPseudofunctor.mapComp qa.op.toLoc s.op.toLoc).hom.toNatTrans.app objA)
    (natB : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (qb : T ⟶ B),
      (Cat.Hom.toNatIso (cB.naturality s.op.toLoc)).hom.app ⟨⟨qb⟩⟩ ≫
          (D.toSchPseudofunctor.map s.op.toLoc).toFunctor.map (isoB qb).hom =
        (isoB (s ≫ qb)).hom ≫
          (D.toSchPseudofunctor.mapComp qb.op.toLoc s.op.toLoc).hom.toNatTrans.app objB)
    (Dat : ∀ {T : Scheme.{u}}, (T ⟶ A) → Type w)
    (snd : ∀ {T : Scheme.{u}} {qa : T ⟶ A}, Dat qa → (T ⟶ B))
    (lam : ∀ {T : Scheme.{u}} {qa : T ⟶ A} (d : Dat qa),
      (D.toSchPseudofunctor.map qa.op.toLoc).toFunctor.obj objA ⟶
        (D.toSchPseudofunctor.map (snd d).op.toLoc).toFunctor.obj objB)
    (lam_inj : ∀ {T : Scheme.{u}} {qa : T ⟶ A} (d d' : Dat qa),
      snd d = snd d' → HEq (lam d) (lam d') → d = d')
    (lam_surj : ∀ {T : Scheme.{u}} (qa : T ⟶ A) (qb : T ⟶ B)
      (l : (D.toSchPseudofunctor.map qa.op.toLoc).toFunctor.obj objA ⟶
        (D.toSchPseudofunctor.map qb.op.toLoc).toFunctor.obj objB),
      ∃ d : Dat qa, snd d = qb ∧ HEq (lam d) l)
    (pull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) {qa : T ⟶ A}, Dat qa → Dat (s ≫ qa))
    (snd_pull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) {qa : T ⟶ A} (d : Dat qa),
      snd (pull s d) = s ≫ snd d)
    (lam_pull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) {qa : T ⟶ A} (d : Dat qa),
      HEq (lam (pull s d))
        ((D.toSchPseudofunctor.mapComp qa.op.toLoc s.op.toLoc).hom.toNatTrans.app objA ≫
          (D.toSchPseudofunctor.map s.op.toLoc).toFunctor.map (lam d) ≫
            (D.toSchPseudofunctor.mapComp (snd d).op.toLoc s.op.toLoc).inv.toNatTrans.app objB))
    (pnt : ∀ {T : Scheme.{u}} {qa : T ⟶ A}, Dat qa → (T ⟶ W))
    (pnt_r : ∀ {T : Scheme.{u}} {qa : T ⟶ A} (d : Dat qa), pnt d ≫ r = qa)
    (pnt_inj : ∀ {T : Scheme.{u}} {qa : T ⟶ A} (d d' : Dat qa), pnt d = pnt d' → d = d')
    (pnt_surj : ∀ {T : Scheme.{u}} (g : T ⟶ W), ∃ d : Dat (g ≫ r), pnt d = g)
    (pnt_pull : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) {qa : T ⟶ A} (d : Dat qa),
      pnt (pull s d) = s ≫ pnt d) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶ (schemeStack W).toSchPseudofunctor,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ schemeStackMap r ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  choose dat hsnd hlam using fun {T : Scheme.{u}} (qa : T ⟶ A) (qb : T ⟶ B)
    (i : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩) =>
      lam_surj qa qb ((isoA qa).inv ≫ i.hom ≫ (isoB qb).hom)
  have huniq : ∀ {T : Scheme.{u}} {qa : T ⟶ A} (d : Dat qa) (qb : T ⟶ B)
      (i : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩),
      snd d = qb → HEq (lam d) ((isoA qa).inv ≫ i.hom ≫ (isoB qb).hom) → dat qa qb i = d :=
    fun d qb i h h' => lam_inj _ _ ((hsnd _ qb i).trans h.symm) ((hlam _ qb i).trans h'.symm)
  refine exists_twoFiber_scheme_overEquiv cA cB r (fun qa qb i => pnt (dat qa qb i))
    (fun qa qb i => pnt_r _) ?_ ?_ ?_
  · intro T' T s qa qb i
    refine (congrArg pnt ?_).trans (pnt_pull s (dat qa qb i))
    refine huniq (pull s (dat qa qb i)) (s ≫ qb) _
      ((snd_pull s _).trans (congrArg (s ≫ ·) (hsnd qa qb i))) ((lam_pull s _).trans ?_)
    have h1 : ∀ (qb' : T ⟶ B) (_ : qb' = qb)
        (l' : (D.toSchPseudofunctor.map qa.op.toLoc).toFunctor.obj objA ⟶
          (D.toSchPseudofunctor.map qb'.op.toLoc).toFunctor.obj objB)
        (_ : HEq l' ((isoA qa).inv ≫ i.hom ≫ (isoB qb).hom)),
        HEq ((D.toSchPseudofunctor.mapComp qa.op.toLoc s.op.toLoc).hom.toNatTrans.app objA ≫
          (D.toSchPseudofunctor.map s.op.toLoc).toFunctor.map l' ≫
            (D.toSchPseudofunctor.mapComp qb'.op.toLoc s.op.toLoc).inv.toNatTrans.app objB)
          ((D.toSchPseudofunctor.mapComp qa.op.toLoc s.op.toLoc).hom.toNatTrans.app objA ≫
          (D.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
            ((isoA qa).inv ≫ i.hom ≫ (isoB qb).hom) ≫
            (D.toSchPseudofunctor.mapComp qb.op.toLoc s.op.toLoc).inv.toNatTrans.app objB) := by
      rintro _ rfl l' h
      obtain rfl := eq_of_heq h
      exact HEq.rfl
    refine (h1 _ (hsnd qa qb i) _ (hlam qa qb i)).trans (heq_of_eq ?_)
    exact (conj_map_transport (D.toSchPseudofunctor.map s.op.toLoc).toFunctor (isoA qa) (isoB qb)
      i.hom ((Cat.Hom.toNatIso (cA.naturality s.op.toLoc)).app ⟨⟨qa⟩⟩)
      ((Cat.Hom.toNatIso (cB.naturality s.op.toLoc)).app ⟨⟨qb⟩⟩) (isoA (s ≫ qa)) (isoB (s ≫ qb))
      _ _ _ (natA s qa) (natB s qb)
      (Cat.Hom.hom_inv_id_toNatTrans_app
        (D.toSchPseudofunctor.mapComp qb.op.toLoc s.op.toLoc) objB)).symm
  · intro T qa qb qb' i i' h
    have hd := pnt_inj _ _ h
    obtain rfl : qb = qb' := (hsnd qa qb i).symm.trans ((congrArg snd hd).trans (hsnd qa qb' i'))
    refine ⟨rfl, Iso.ext ?_⟩
    have h2 : ∀ (d d' : Dat qa), d = d' → HEq (lam d) (lam d') := by rintro d _ rfl; exact HEq.rfl
    have h3 := eq_of_heq ((hlam qa qb i).symm.trans ((h2 _ _ hd).trans (hlam qa qb i')))
    exact (cancel_mono (isoB qb).hom).1 ((cancel_epi (isoA qa).inv).1 h3)
  · intro T g
    obtain ⟨d, hd⟩ := pnt_surj g
    have hiso : IsIso (lam d) := @IsGroupoid.all_isIso _ _ (D.isGroupoid T) _ _ (lam d)
    refine ⟨g ≫ r, snd d, isoA (g ≫ r) ≪≫ asIso (lam d) ≪≫ (isoB (snd d)).symm,
      (congrArg pnt (huniq d _ _ rfl (heq_of_eq ?_))).trans hd⟩
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
