module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma spaceRep_objOf_pointOf_iso' {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Nonempty (R.objOf (R.pointOf c) ≅ c) := by
  have := R.isEquivalence b
  refine ⟨?_⟩
  change (R.equiv b).obj ⟨⟨((R.equiv b).inv.obj c).down.as⟩⟩ ≅ c
  exact (R.equiv b).asEquivalence.counitIso.app c

private lemma spaceRep_map_pointOf {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    R.space.map v (R.pointOf c) =
      R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c) := by
  rw [← R.pointOf_objOf (R.space.map v (R.pointOf c)), R.pointOf_eq_iff]
  obtain ⟨eR⟩ := spaceRep_objOf_pointOf_iso' R c
  refine ⟨?_⟩
  exact ((R.naturality v).app
      (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨R.pointOf c⟩⟩)) ≪≫
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).mapIso eR

private noncomputable def toA_map_iso' {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) (t.vcomp g) v).obj
        ⟨c.fst, c.snd, (g.app ⟨b⟩).toFunctor.mapIso c.iso⟩ ≅
      ⟨((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c).fst,
       ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c).snd,
       (g.app ⟨b'⟩).toFunctor.mapIso
         ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c).iso⟩ := by
  refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
  erw [((f.vcomp g).app ⟨b'⟩).toFunctor.map_id _, ((t.vcomp g).app ⟨b'⟩).toFunctor.map_id _,
    Category.id_comp, Category.comp_id]
  change (g.app ⟨b'⟩).toFunctor.map
      ((f.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        (G.map v.toLoc).toFunctor.map c.iso.hom ≫
        (t.naturality v.toLoc).inv.toNatTrans.app c.snd) =
    (((f.vcomp g).naturality v.toLoc).hom.toNatTrans.app c.fst ≫
      (H.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
      ((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app c.snd)
  have hf_hom : ((f.vcomp g).naturality v.toLoc).hom.toNatTrans.app c.fst =
      (g.app ⟨b'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
        (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj c.fst) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app f g v.toLoc c.fst
  have ht_inv : ((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app c.snd =
      (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
        (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd) :=
    Pseudofunctor.StrongTrans.comp_naturality_inv_app t g v.toLoc c.snd
  have h1 : (g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) =
      (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj c.fst) ≫
        (H.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
        (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) := by
    have hnat := (g.naturality v.toLoc).hom.toNatTrans.naturality c.iso.hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnat
    calc (g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom)
        = (g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
            (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) := by
          rw [Cat.Hom.hom_inv_id_toNatTrans_app]; exact (Category.comp_id _).symm
      _ = ((g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
            (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd)) ≫
            (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) :=
          (Category.assoc _ _ _).symm
      _ = _ := by rw [hnat, Category.assoc]
  rw [hf_hom, ht_inv, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  change (g.app ⟨b'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
      (g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map c.iso.hom) ≫
      (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd) =
    ((g.app ⟨b'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
      (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj c.fst)) ≫
      (H.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
      (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
      (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd)
  rw [h1, Category.assoc, Category.assoc, Category.assoc]

@[blueprint "postcomp_pullback_class_iso_space"]
theorem postcomp_pullback_class_iso_space {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (S : SpaceRep g (t.vcomp g)) (R : SpaceRep (f.vcomp g) (t.vcomp g))
    (q : R.space ⟶ S.space)
    (hq : ∀ b x,
      q.app b x = S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x)))
    [∀ b : Scheme.{u}ᵒᵖ,
      Small.{u} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) ] :
    let cT : CategoricalPullback (g.app ⟨op T⟩).toFunctor
        ((t.vcomp g).app ⟨op T⟩).toFunctor :=
      ⟨(t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩),
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩), Iso.refl _⟩
    let k : yoneda.obj T ⟶ S.space :=
      (CategoryTheory.yonedaEquiv).symm (S.pointOf cT)
    Nonempty (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl) ≅ pullback q k) := by
  intro cT k
  let C : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let mC : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (C b ⥤ C b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mCId : ∀ b, mC (𝟙 b) ≅ 𝟭 (C b) := fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mCComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      mC (v ≫ w) ≅ mC v ⋙ mC w := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  let cClass := isoClassPresheaf C mC mCId mCComp
  let toA {b : Scheme.{u}ᵒᵖ} (c : C b) :
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor ((t.vcomp g).app ⟨b⟩).toFunctor :=
    ⟨c.fst, c.snd, (g.app ⟨b⟩).toFunctor.mapIso c.iso⟩
  let sec {b : Scheme.{u}ᵒᵖ} (y : b.unop ⟶ T) :
      CategoricalPullback (g.app ⟨b⟩).toFunctor ((t.vcomp g).app ⟨b⟩).toFunctor :=
    ⟨(t.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩),
      (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩), Iso.refl _⟩
  let secIso {b : Scheme.{u}ᵒᵖ} (c : C b) :
      (compFibreToBase f g (t.vcomp g) b).obj (toA c) ≅
        sec (pt (yoneda.obj T) (T := b.unop) c.snd) :=
    CategoricalPullback.mkIso c.iso (Iso.refl _) (by
      erw [((t.vcomp g).app ⟨b⟩).toFunctor.map_id c.snd]
      exact (Category.comp_id _).trans (Category.comp_id _).symm)
  have hk : ∀ (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ T), k.app b y = S.pointOf (sec y) := by
    intro b y
    have hk_eq : k.app b y = S.space.map y.op (S.pointOf cT) := rfl
    rw [hk_eq, spaceRep_map_pointOf S y.op cT, S.pointOf_eq_iff]
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
      show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
    let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩
    have hpt : ((schemeStack T).toSchPseudofunctor.map y.op.toLoc).toFunctor.obj idT = y' := by
      apply ULift.ext; apply Discrete.ext; exact Category.comp_id y
    refine ⟨CategoricalPullback.mkIso
      (((Cat.Hom.toNatIso (t.naturality y.op.toLoc)).app idT).symm ≪≫
        (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hpt))
      (eqToIso hpt) ?_⟩
    change (g.app ⟨b⟩).toFunctor.map
        ((t.naturality y.op.toLoc).inv.toNatTrans.app idT ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hpt)) ≫
        𝟙 _ =
      ((g.naturality y.op.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj idT) ≫
        (H.map y.op.toLoc).toFunctor.map (𝟙 _) ≫
        ((t.vcomp g).naturality y.op.toLoc).inv.toNatTrans.app idT) ≫
        (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom hpt))
    have ht_inv : ((t.vcomp g).naturality y.op.toLoc).inv.toNatTrans.app idT =
        (g.naturality y.op.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj idT) ≫
          (g.app ⟨b⟩).toFunctor.map ((t.naturality y.op.toLoc).inv.toNatTrans.app idT) :=
      Pseudofunctor.StrongTrans.comp_naturality_inv_app t g y.op.toLoc idT
    rw [ht_inv]
    change (g.app ⟨b⟩).toFunctor.map
        ((t.naturality y.op.toLoc).inv.toNatTrans.app idT ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hpt)) ≫
        𝟙 _ =
      ((g.naturality y.op.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj idT) ≫
        (H.map y.op.toLoc).toFunctor.map (𝟙 _) ≫
        (g.naturality y.op.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj idT) ≫
        (g.app ⟨b⟩).toFunctor.map ((t.naturality y.op.toLoc).inv.toNatTrans.app idT)) ≫
        (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom hpt))
    rw [CategoryTheory.Functor.map_id, Category.comp_id,
      CategoryTheory.Functor.map_comp]
    erw [Category.id_comp, Category.assoc, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
  have toA_iso : ∀ {b : Scheme.{u}ᵒᵖ} {c₁ c₂ : C b},
      Nonempty (c₁ ≅ c₂) → Nonempty (toA c₁ ≅ toA c₂) := by
    rintro b c₁ c₂ ⟨e⟩
    refine ⟨CategoricalPullback.mkIso
      { hom := e.hom.fst, inv := e.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
      { hom := e.hom.snd, inv := e.inv.snd
        hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id } ?_⟩
    change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map e.hom.fst) ≫
        (g.app ⟨b⟩).toFunctor.map c₂.iso.hom =
      (g.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫
        (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map e.hom.snd)
    rw [← Functor.map_comp, ← Functor.map_comp, e.hom.w]
  let liftC {b : Scheme.{u}ᵒᵖ} {α : Type u} (fn : C b → α)
      (hfn : ∀ c₁ c₂, Nonempty (c₁ ≅ c₂) → fn c₁ = fn c₂) (z : cClass.obj b) : α :=
    Quotient.lift fn (fun c₁ c₂ h => hfn c₁ c₂ h)
      ((equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).symm z)
  have liftC_isoClass : ∀ {b : Scheme.{u}ᵒᵖ} {α : Type u} (fn : C b → α)
      (hfn : ∀ c₁ c₂, Nonempty (c₁ ≅ c₂) → fn c₁ = fn c₂) (c : C b),
      liftC fn hfn (isoClass mC mCId mCComp c) = fn c := by
    intro b α fn hfn c
    dsimp [liftC, isoClass]
    rw [Equiv.symm_apply_apply]
    rfl
  let π₁ : cClass ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (liftC (fun c => R.pointOf (toA c))
        (fun c₁ c₂ h => R.pointOf_eq_iff.2 (toA_iso h)))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨q₀, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).surjective z
        induction q₀ using Quotient.inductionOn with
        | _ c =>
          change liftC _ _ (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b')))
              (isomorphismClasses.map (mC v).toCatHom
                ((equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).symm
                  (isoClass mC mCId mCComp c)))) =
            R.space.map v (liftC _ _ (isoClass mC mCId mCComp c))
          rw [liftC_isoClass]
          dsimp only [isoClass]
          rw [Equiv.symm_apply_apply]
          change liftC _ _ (isoClass mC mCId mCComp ((mC v).obj c)) =
            R.space.map v (R.pointOf (toA c))
          rw [liftC_isoClass, spaceRep_map_pointOf R v (toA c)]
          exact R.pointOf_eq_iff.2 ⟨(toA_map_iso' f g t v c).symm⟩ }
  let π₂ : cClass ⟶ yoneda.obj T :=
    { app := fun b => TypeCat.ofHom (liftC (fun c => pt (yoneda.obj T) (T := b.unop) c.snd)
        (fun _ _ ⟨e⟩ => hom_eq (yoneda.obj T) (T := b.unop) e.hom.snd))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨q₀, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).surjective z
        induction q₀ using Quotient.inductionOn with
        | _ c =>
          change liftC _ _ (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b')))
              (isomorphismClasses.map (mC v).toCatHom
                ((equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).symm
                  (isoClass mC mCId mCComp c)))) =
            (yoneda.obj T).map v (liftC _ _ (isoClass mC mCId mCComp c))
          rw [liftC_isoClass]
          dsimp only [isoClass]
          rw [Equiv.symm_apply_apply]
          change liftC _ _ (isoClass mC mCId mCComp ((mC v).obj c)) =
            (yoneda.obj T).map v (pt (yoneda.obj T) (T := b.unop) c.snd)
          rw [liftC_isoClass]
          rfl }
  have hcomm : π₁ ≫ q = π₂ ≫ k := by
    ext b z
    obtain ⟨q₀, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).surjective z
    induction q₀ using Quotient.inductionOn with
    | _ c =>
      change q.app b (liftC _ _ (isoClass mC mCId mCComp c)) =
        k.app b (liftC _ _ (isoClass mC mCId mCComp c))
      rw [liftC_isoClass, liftC_isoClass, hq, hk]
      obtain ⟨eR⟩ := spaceRep_objOf_pointOf_iso' R (toA c)
      exact S.pointOf_eq_iff.2
        ⟨(compFibreToBase f g (t.vcomp g) b).mapIso eR ≪≫ secIso c⟩
  have hjoint : ∀ {b : Scheme.{u}ᵒᵖ} {z₁ z₂ : cClass.obj b},
      π₁.app b z₁ = π₁.app b z₂ → π₂.app b z₁ = π₂.app b z₂ → z₁ = z₂ := by
    intro b z₁ z₂ h1 h2
    obtain ⟨q₁, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).surjective z₁
    obtain ⟨q₂, rfl⟩ := (equivShrink.{u} (Quotient (isIsomorphicSetoid (C b)))).surjective z₂
    induction q₁ using Quotient.inductionOn with
    | _ c₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ c₂ =>
        change isoClass mC mCId mCComp c₁ = isoClass mC mCId mCComp c₂
        rw [isoClass_eq_iff]
        have h1' : R.pointOf (toA c₁) = R.pointOf (toA c₂) :=
          (liftC_isoClass _ _ c₁).symm.trans (h1.trans (liftC_isoClass _ _ c₂))
        have h2' : pt (yoneda.obj T) (T := b.unop) c₁.snd =
            pt (yoneda.obj T) (T := b.unop) c₂.snd :=
          (liftC_isoClass _ _ c₁).symm.trans (h2.trans (liftC_isoClass _ _ c₂))
        obtain ⟨eA⟩ := R.pointOf_eq_iff.1 h1'
        rcases c₁ with ⟨x₁, ⟨⟨y₁⟩⟩, iso₁⟩
        rcases c₂ with ⟨x₂, ⟨⟨y₂⟩⟩, iso₂⟩
        dsimp only [pt] at h2'
        subst h2'
        let c₁ : C b := ⟨x₁, ⟨⟨y₁⟩⟩, iso₁⟩
        let c₂ : C b := ⟨x₂, ⟨⟨y₁⟩⟩, iso₂⟩
        let eAlt : (compFibreToBase f g (t.vcomp g) b).obj (toA c₁) ≅ sec y₁ :=
          (compFibreToBase f g (t.vcomp g) b).mapIso eA ≪≫ secIso c₂
        have hhom : (secIso c₁).hom = eAlt.hom := (S.subsingleton_hom b _ _).elim _ _
        have hfst : iso₁.hom = (f.app ⟨b⟩).toFunctor.map eA.hom.fst ≫ iso₂.hom :=
          congrArg CategoricalPullback.Hom.fst hhom
        refine ⟨CategoricalPullback.mkIso
          { hom := eA.hom.fst, inv := eA.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst eA.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst eA.inv_hom_id }
          (Iso.refl _) ?_⟩
        change (f.app ⟨b⟩).toFunctor.map eA.hom.fst ≫ iso₂.hom =
          iso₁.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        erw [(t.app ⟨b⟩).toFunctor.map_id _, Category.comp_id]
        exact hfst.symm
  have hex : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b) (y : b.unop ⟶ T),
      q.app b x = k.app b y → ∃ z : cClass.obj b, π₁.app b z = x ∧ π₂.app b z = y := by
    intro b x y hxy
    have hB : S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x)) =
        S.pointOf (sec y) := by
      rw [← hq, ← hk]; exact hxy
    obtain ⟨e⟩ := S.pointOf_eq_iff.1 hB
    let eFst : (f.app ⟨b⟩).toFunctor.obj (R.objOf x).fst ≅
        (t.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩) :=
      { hom := e.hom.fst, inv := e.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
    let c : C b := ⟨(R.objOf x).fst, ⟨⟨y⟩⟩, eFst⟩
    refine ⟨isoClass mC mCId mCComp c, ?_, ?_⟩
    · change liftC _ _ (isoClass mC mCId mCComp c) = x
      rw [liftC_isoClass, ← R.pointOf_objOf x]
      refine R.pointOf_eq_iff.2
        ⟨(CategoricalPullback.mkIso (x := R.objOf x) (y := toA c) (Iso.refl _)
          { hom := e.hom.snd, inv := e.inv.snd
            hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id } ?_).symm⟩
      erw [((f.vcomp g).app ⟨b⟩).toFunctor.map_id (R.objOf x).fst, Category.id_comp]
      exact (Category.comp_id ((g.app ⟨b⟩).toFunctor.map e.hom.fst)).symm.trans e.hom.w
    · change liftC _ _ (isoClass mC mCId mCComp c) = y
      rw [liftC_isoClass]
      rfl
  let cone : PullbackCone q k := PullbackCone.mk π₁ π₂ hcomm
  let isLim : IsLimit cone := PullbackCone.IsLimit.mk hcomm
    (fun l =>
      { app := fun b => TypeCat.ofHom fun x =>
          Classical.choose (hex (l.fst.app b x) (l.snd.app b x)
            (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))
        naturality := fun {b b'} v => by
          apply ConcreteCategory.hom_ext
          intro x
          apply hjoint
          · have hsp1 := (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
              (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).1
            have hsp2 := (Classical.choose_spec (hex (l.fst.app b' (l.pt.map v x))
              (l.snd.app b' (l.pt.map v x))
              (congrArg (fun f : l.pt ⟶ S.space => f.app b' (l.pt.map v x)) l.condition))).1
            change π₁.app b' _ = π₁.app b' (cClass.map v _)
            calc
              π₁.app b' _ = l.fst.app b' (l.pt.map v x) := hsp2
              _ = R.space.map v (l.fst.app b x) :=
                congrArg (fun f : l.pt.obj b ⟶ R.space.obj b' => f x) (l.fst.naturality v)
              _ = R.space.map v (π₁.app b _) := congrArg (R.space.map v) hsp1.symm
              _ = π₁.app b' (cClass.map v _) :=
                congrArg (fun f : cClass.obj b ⟶ R.space.obj b' => f _) (π₁.naturality v).symm
          · have hsp1 := (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
              (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).2
            have hsp2 := (Classical.choose_spec (hex (l.fst.app b' (l.pt.map v x))
              (l.snd.app b' (l.pt.map v x))
              (congrArg (fun f : l.pt ⟶ S.space => f.app b' (l.pt.map v x)) l.condition))).2
            change π₂.app b' _ = π₂.app b' (cClass.map v _)
            calc
              π₂.app b' _ = l.snd.app b' (l.pt.map v x) := hsp2
              _ = (yoneda.obj T).map v (l.snd.app b x) :=
                congrArg (fun f : l.pt.obj b ⟶ (yoneda.obj T).obj b' => f x) (l.snd.naturality v)
              _ = (yoneda.obj T).map v (π₂.app b _) := congrArg ((yoneda.obj T).map v) hsp1.symm
              _ = π₂.app b' (cClass.map v _) :=
                congrArg (fun f : cClass.obj b ⟶ (yoneda.obj T).obj b' => f _) (π₂.naturality v).symm })
    (fun l => by
      ext b x
      exact (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
        (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).1)
    (fun l => by
      ext b x
      exact (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
        (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).2)
    (fun l m hm1 hm2 => by
      ext b x
      apply hjoint
      · calc
          π₁.app b (m.app b x) = l.fst.app b x :=
            congrArg (fun f : l.pt ⟶ R.space => f.app b x) hm1
          _ = _ := (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
            (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).1.symm
      · calc
          π₂.app b (m.app b x) = l.snd.app b x :=
            congrArg (fun f : l.pt ⟶ yoneda.obj T => f.app b x) hm2
          _ = _ := (Classical.choose_spec (hex (l.fst.app b x) (l.snd.app b x)
            (congrArg (fun f : l.pt ⟶ S.space => f.app b x) l.condition))).2.symm)
  exact ⟨isLim.conePointUniqueUpToIso (limit.isLimit _)⟩

end HodgeAtoms.Stack
