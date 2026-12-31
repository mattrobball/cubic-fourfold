module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_hom_inv_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_inv_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app

@[expose] public section

open CategoryTheory Bicategory Limits Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v w v₁ u₁ v' u' t

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

/-! ### Strong transformations act on descent data -/

section Push



/-- The inverse naturality isomorphism of a strong transformation against `mapComp'`. -/
@[reassoc]
lemma strongTrans_mapComp'_naturality_inv {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{v', u'}} (η : F ⟶ G) {a b c : B} (u : a ⟶ b) (v : b ⟶ c) (w : a ⟶ c)
    (h : u ≫ v = w) (x : F.obj a) :
    (G.mapComp' u v w h).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (G.map v).toFunctor.map ((η.naturality u).inv.toNatTrans.app x) =
      (η.naturality w).inv.toNatTrans.app x ≫
        (η.app c).toFunctor.map ((F.mapComp' u v w h).hom.toNatTrans.app x) ≫
          (η.naturality v).hom.toNatTrans.app ((F.map u).toFunctor.obj x) := by
  rw [← cancel_epi ((η.naturality w).hom.toNatTrans.app x),
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
    Pseudofunctor.StrongTrans.naturality_comp'_hom_app η u v w h]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc, ← Functor.map_comp,
    Cat.Hom.hom_inv_id_toNatTrans_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The naturality isomorphisms of a strong transformation intertwine the descent data of an
object and of its image. -/
lemma strongTrans_push_comm {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{v', u'}} (η : F ⟶ G) {a b₁ b₂ c : B} (u₁ : a ⟶ b₁) (v₁ : b₁ ⟶ c)
    (u₂ : a ⟶ b₂) (v₂ : b₂ ⟶ c) (w : a ⟶ c) (h₁ : u₁ ≫ v₁ = w) (h₂ : u₂ ≫ v₂ = w)
    (x : F.obj a) :
    (G.map v₁).toFunctor.map ((η.naturality u₁).inv.toNatTrans.app x) ≫
        (η.naturality v₁).inv.toNatTrans.app ((F.map u₁).toFunctor.obj x) ≫
          (η.app c).toFunctor.map ((F.mapComp' u₁ v₁ w h₁).inv.toNatTrans.app x ≫
            (F.mapComp' u₂ v₂ w h₂).hom.toNatTrans.app x) ≫
          (η.naturality v₂).hom.toNatTrans.app ((F.map u₂).toFunctor.obj x) =
      ((G.mapComp' u₁ v₁ w h₁).inv.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (G.mapComp' u₂ v₂ w h₂).hom.toNatTrans.app ((η.app a).toFunctor.obj x)) ≫
          (G.map v₂).toFunctor.map ((η.naturality u₂).inv.toNatTrans.app x) := by
  refine (cancel_epi ((G.mapComp' u₁ v₁ w h₁).hom.toNatTrans.app
    ((η.app a).toFunctor.obj x))).1 ?_
  rw [strongTrans_mapComp'_naturality_inv_assoc η u₁ v₁ w h₁, Category.assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc, strongTrans_mapComp'_naturality_inv η u₂ v₂ w h₂]
  simp

variable {C : Type u₁} [Category.{v₁} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (η : F ⟶ G) {ι : Type t} {S : C} {X : ι → C} (p : ∀ i, X i ⟶ S)

/-- Pushing the descent datum of an object along `η` is the descent datum of its image. -/
@[no_expose] def pushDescentDataIso (M : F.obj ⟨op S⟩) :
    (G.toDescentData p).obj ((η.app _).toFunctor.obj M) ≅
      (η.mapDescentData p).obj ((F.toDescentData p).obj M) :=
  Pseudofunctor.DescentData.isoMk
    (fun i => ((Cat.Hom.toNatIso (η.naturality (p i).op.toLoc)).app M).symm)
    (by
      intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
      simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
      exact strongTrans_push_comm η (p i₁).op.toLoc f₁.op.toLoc
        (p i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by rw [← hf₁]; rfl) (by rw [← hf₂]; rfl) M)

end Push

/-! ### The 2-fibre product: components of its structure isomorphisms -/

section Components

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)

lemma twoFibreProduct_mapComp'_hom_fst {b₀ b₁ b₂ : Cᵒᵖ} (u : b₀ ⟶ b₁) (v : b₁ ⟶ b₂)
    (uv : b₀ ⟶ b₂) (h : u.toLoc ≫ v.toLoc = uv.toLoc)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    (((TauCeti.Stack.twoFiberProduct f g).mapComp' u.toLoc v.toLoc uv.toLoc h).hom.toNatTrans.app x).fst =
      (F.mapComp' u.toLoc v.toLoc uv.toLoc h).hom.toNatTrans.app x.fst := by
  obtain rfl : uv = u ≫ v := (congrArg Discrete.as h).symm
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact (twoFibreProductMapComp_app f g u v x).1

lemma twoFibreProduct_mapComp'_inv_fst {b₀ b₁ b₂ : Cᵒᵖ} (u : b₀ ⟶ b₁) (v : b₁ ⟶ b₂)
    (uv : b₀ ⟶ b₂) (h : u.toLoc ≫ v.toLoc = uv.toLoc)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    (((TauCeti.Stack.twoFiberProduct f g).mapComp' u.toLoc v.toLoc uv.toLoc h).inv.toNatTrans.app x).fst =
      (F.mapComp' u.toLoc v.toLoc uv.toLoc h).inv.toNatTrans.app x.fst := by
  obtain rfl : uv = u ≫ v := (congrArg Discrete.as h).symm
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact (twoFibreProductMapComp_app f g u v x).2.2.1

lemma twoFibreProduct_mapComp'_hom_snd {b₀ b₁ b₂ : Cᵒᵖ} (u : b₀ ⟶ b₁) (v : b₁ ⟶ b₂)
    (uv : b₀ ⟶ b₂) (h : u.toLoc ≫ v.toLoc = uv.toLoc)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    (((TauCeti.Stack.twoFiberProduct f g).mapComp' u.toLoc v.toLoc uv.toLoc h).hom.toNatTrans.app x).snd =
      (H.mapComp' u.toLoc v.toLoc uv.toLoc h).hom.toNatTrans.app x.snd := by
  obtain rfl : uv = u ≫ v := (congrArg Discrete.as h).symm
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact (twoFibreProductMapComp_app f g u v x).2.1

lemma twoFibreProduct_mapComp'_inv_snd {b₀ b₁ b₂ : Cᵒᵖ} (u : b₀ ⟶ b₁) (v : b₁ ⟶ b₂)
    (uv : b₀ ⟶ b₂) (h : u.toLoc ≫ v.toLoc = uv.toLoc)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    (((TauCeti.Stack.twoFiberProduct f g).mapComp' u.toLoc v.toLoc uv.toLoc h).inv.toNatTrans.app x).snd =
      (H.mapComp' u.toLoc v.toLoc uv.toLoc h).inv.toNatTrans.app x.snd := by
  obtain rfl : uv = u ≫ v := (congrArg Discrete.as h).symm
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  exact (twoFibreProductMapComp_app f g u v x).2.2.2


lemma twoFibreProduct_pullHom_fst ⦃X₁ X₂ : C⦄ ⦃M₁ : (TauCeti.Stack.twoFiberProduct f g).obj ⟨op X₁⟩⦄
    ⦃M₂ : (TauCeti.Stack.twoFiberProduct f g).obj ⟨op X₂⟩⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((TauCeti.Stack.twoFiberProduct f g).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((TauCeti.Stack.twoFiberProduct f g).map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
    (s : Y' ⟶ Y) (sf₁ : Y' ⟶ X₁) (sf₂ : Y' ⟶ X₂) (h₁ : s ≫ f₁ = sf₁) (h₂ : s ≫ f₂ = sf₂) :
    (pullHom φ s sf₁ sf₂ h₁ h₂).fst = pullHom (F := F) φ.fst s sf₁ sf₂ h₁ h₂ := by
  have e₁ := twoFibreProduct_mapComp'_hom_fst f g f₁.op s.op sf₁.op (by rw [← h₁]; rfl) M₁
  have e₂ := twoFibreProduct_mapComp'_inv_fst f g f₂.op s.op sf₂.op (by rw [← h₂]; rfl) M₂
  exact congrArg₂ (fun a b => a ≫ (F.map s.op.toLoc).toFunctor.map φ.fst ≫ b) e₁ e₂

lemma twoFibreProduct_pullHom_snd ⦃X₁ X₂ : C⦄ ⦃M₁ : (TauCeti.Stack.twoFiberProduct f g).obj ⟨op X₁⟩⦄
    ⦃M₂ : (TauCeti.Stack.twoFiberProduct f g).obj ⟨op X₂⟩⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((TauCeti.Stack.twoFiberProduct f g).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((TauCeti.Stack.twoFiberProduct f g).map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
    (s : Y' ⟶ Y) (sf₁ : Y' ⟶ X₁) (sf₂ : Y' ⟶ X₂) (h₁ : s ≫ f₁ = sf₁) (h₂ : s ≫ f₂ = sf₂) :
    (pullHom φ s sf₁ sf₂ h₁ h₂).snd = pullHom (F := H) φ.snd s sf₁ sf₂ h₁ h₂ := by
  have e₁ := twoFibreProduct_mapComp'_hom_snd f g f₁.op s.op sf₁.op (by rw [← h₁]; rfl) M₁
  have e₂ := twoFibreProduct_mapComp'_inv_snd f g f₂.op s.op sf₂.op (by rw [← h₂]; rfl) M₂
  exact congrArg₂ (fun a b => a ≫ (H.map s.op.toLoc).toFunctor.map φ.snd ≫ b) e₁ e₂

end Components

/-! ### Two diagram lemmas in a category -/

section Diagram

variable {𝒞 : Type*} [Category 𝒞]

/-- Conjugating a commutative square by isomorphisms on both ends. -/
lemma conj_square_comm {A A' B B' K K' E E' : 𝒞} (x : A ⟶ B) (y : K ⟶ E) (n₁ : A ≅ A')
    (n₂ : B ≅ B') (m₁ : K ≅ K') (m₂ : E ≅ E') (e₁ : A' ⟶ K') (e₂ : B' ⟶ E')
    (w : x ≫ n₂.hom ≫ e₂ ≫ m₂.inv = (n₁.hom ≫ e₁ ≫ m₁.inv) ≫ y) :
    e₁ ≫ m₁.inv ≫ y ≫ m₂.hom = (n₁.inv ≫ x ≫ n₂.hom) ≫ e₂ := by
  rw [← cancel_epi n₁.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% w]
  simp

/-- Transport of a commutative square along naturality squares. -/
lemma square_of_naturality {x₁ y₁ x₂ y₂ X₁ Y₁ X₂ Y₂ : 𝒞} (u : x₁ ⟶ y₁) (v : x₂ ⟶ y₂)
    (U : X₁ ⟶ Y₁) (V : X₂ ⟶ Y₂) (nx : x₁ ≅ X₁) (ny : y₁ ≅ Y₁) (mx : x₂ ≅ X₂) (my : y₂ ≅ Y₂)
    (ex : X₁ ⟶ X₂) (ey : Y₁ ⟶ Y₂) (hu : u ≫ ny.hom = nx.hom ≫ U)
    (hv : v ≫ my.hom = mx.hom ≫ V)
    (w : u ≫ ny.hom ≫ ey ≫ my.inv = (nx.hom ≫ ex ≫ mx.inv) ≫ v) :
    U ≫ ey = ex ≫ V := by
  rw [← cancel_epi nx.hom, ← reassoc_of% hu, ← cancel_mono my.inv]
  simp only [Category.assoc] at w ⊢
  rw [w]
  congr 2
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hv]
  simp

/-- Inserting and removing two isomorphisms. -/
lemma comp_eq_conj_cancel {A A' B K L Z : 𝒞} (a : A ⟶ A') (d : A' ⟶ B) (k : K ≅ B)
    (n : K ≅ L) (m : A ≅ Z) :
    a ≫ d = (m.hom ≫ (m.inv ≫ a ≫ d ≫ k.inv ≫ n.hom) ≫ n.inv) ≫ k.hom := by
  simp

end Diagram

/-! ### Descent data of the 2-fibre product -/

section Descent

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G) {ι : Type t} {S : C} {X : ι → C} (p : ∀ i, X i ⟶ S)

/-- The first projection of a descent datum for the 2-fibre product. -/
@[no_expose] def twoFibreProductFstDescentData :
    (TauCeti.Stack.twoFiberProduct f g).DescentData p ⥤ F.DescentData p where
  obj D :=
    { obj i := (D.obj i).fst
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := (D.hom q f₁ f₂ hf₁ hf₂).fst
      pullHom_hom := by
        intro Y' Y s q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ sf₁ sf₂ hsf₁ hsf₂
        exact (twoFibreProduct_pullHom_fst f g _ _ _ _ _ _).symm.trans
          (congrArg CategoricalPullback.Hom.fst
            (D.pullHom_hom s q q' hq f₁ f₂ hf₁ hf₂ sf₁ sf₂ hsf₁ hsf₂))
      hom_self := by
        intro Y q i s hs
        exact congrArg CategoricalPullback.Hom.fst (D.hom_self q s hs)
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        exact congrArg CategoricalPullback.Hom.fst (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃) }
  map {D₁ D₂} φ :=
    { hom i := (φ.hom i).fst
      comm := by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        exact congrArg CategoricalPullback.Hom.fst (φ.comm q f₁ f₂ hf₁ hf₂) }

/-- For a descent datum of the 2-fibre product, the isomorphisms `f(x_i) ≅ g(y_i)` form an
isomorphism between the pushed-forward projections. -/
@[no_expose] def twoFibreProductCrossIso (D : (TauCeti.Stack.twoFiberProduct f g).DescentData p) :
    (f.mapDescentData p).obj ((twoFibreProductFstDescentData f g p).obj D) ≅
      (g.mapDescentData p).obj ((TauCeti.Stack.twoFiberProduct.descentDataSnd f g p).obj D) :=
  Pseudofunctor.DescentData.isoMk (fun i => (D.obj i).iso) (by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
    exact conj_square_comm ((f.app ⟨op Y⟩).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂).fst)
      ((g.app ⟨op Y⟩).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂).snd)
      ((Cat.Hom.toNatIso (f.naturality f₁.op.toLoc)).app (D.obj i₁).fst)
      ((Cat.Hom.toNatIso (f.naturality f₂.op.toLoc)).app (D.obj i₂).fst)
      ((Cat.Hom.toNatIso (g.naturality f₁.op.toLoc)).app (D.obj i₁).snd)
      ((Cat.Hom.toNatIso (g.naturality f₂.op.toLoc)).app (D.obj i₂).snd)
      _ _ (by
        have hw := (D.hom q f₁ f₂ hf₁ hf₂).w
        erw [twoFibreProduct_map_obj_iso_hom f g f₂.op (D.obj i₂),
          twoFibreProduct_map_obj_iso_hom f g f₁.op (D.obj i₁)] at hw
        exact hw))

lemma twoFibreProduct_toDescentData_hom_fst
    (x : CategoricalPullback (f.app ⟨op S⟩).toFunctor (g.app ⟨op S⟩).toFunctor)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ p i₁ = q) (hf₂ : f₂ ≫ p i₂ = q) :
    ((((TauCeti.Stack.twoFiberProduct f g).toDescentData p).obj x).hom q f₁ f₂ hf₁ hf₂).fst =
      ((F.toDescentData p).obj x.fst).hom q f₁ f₂ hf₁ hf₂ := by
  have e₁ := twoFibreProduct_mapComp'_inv_fst f g (p i₁).op f₁.op q.op
    (by rw [← hf₁]; rfl) x
  have e₂ := twoFibreProduct_mapComp'_hom_fst f g (p i₂).op f₂.op q.op
    (by rw [← hf₂]; rfl) x
  exact congrArg₂ (· ≫ ·) e₁ e₂

lemma twoFibreProduct_toDescentData_hom_snd
    (x : CategoricalPullback (f.app ⟨op S⟩).toFunctor (g.app ⟨op S⟩).toFunctor)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ p i₁ = q) (hf₂ : f₂ ≫ p i₂ = q) :
    ((((TauCeti.Stack.twoFiberProduct f g).toDescentData p).obj x).hom q f₁ f₂ hf₁ hf₂).snd =
      ((H.toDescentData p).obj x.snd).hom q f₁ f₂ hf₁ hf₂ := by
  have e₁ := twoFibreProduct_mapComp'_inv_snd f g (p i₁).op f₁.op q.op
    (by rw [← hf₁]; rfl) x
  have e₂ := twoFibreProduct_mapComp'_hom_snd f g (p i₂).op f₂.op q.op
    (by rw [← hf₂]; rfl) x
  exact congrArg₂ (· ≫ ·) e₁ e₂

/-- If the descent functors of `F` and `H` for a family `p` are equivalences and that of `G` is
fully faithful, then the descent functor of the 2-fibre product `F ×_G H` is an equivalence. -/
lemma twoFibreProduct_isEquivalence_toDescentData
    (hF : (F.toDescentData p).IsEquivalence) (hH : (H.toDescentData p).IsEquivalence)
    (hG : (G.toDescentData p).FullyFaithful) :
    ((TauCeti.Stack.twoFiberProduct f g).toDescentData p).IsEquivalence := by
  have := hF
  have := hH
  have hfaith : ((TauCeti.Stack.twoFiberProduct f g).toDescentData p).Faithful := by
    refine ⟨fun {x y} a b h => ?_⟩
    apply CategoricalPullback.hom_ext
    · apply (F.toDescentData p).map_injective
      ext i
      exact congrArg CategoricalPullback.Hom.fst
        (congrFun (congrArg Pseudofunctor.DescentData.Hom.hom h) i)
    · apply (H.toDescentData p).map_injective
      ext i
      exact congrArg CategoricalPullback.Hom.snd
        (congrFun (congrArg Pseudofunctor.DescentData.Hom.hom h) i)
  have hfull : ((TauCeti.Stack.twoFiberProduct f g).toDescentData p).Full := by
    refine ⟨fun {x y} Φ => ?_⟩
    let Φ₁ : (F.toDescentData p).obj x.fst ⟶ (F.toDescentData p).obj y.fst :=
      { hom i := (Φ.hom i).fst
        comm := by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          have c := congrArg CategoricalPullback.Hom.fst (Φ.comm q f₁ f₂ hf₁ hf₂)
          exact (congrArg (fun t => (F.map f₁.op.toLoc).toFunctor.map (Φ.hom i₁).fst ≫ t)
            (twoFibreProduct_toDescentData_hom_fst f g p y q f₁ f₂ hf₁ hf₂)).symm.trans
            (c.trans (congrArg (fun t => t ≫ (F.map f₂.op.toLoc).toFunctor.map (Φ.hom i₂).fst)
              (twoFibreProduct_toDescentData_hom_fst f g p x q f₁ f₂ hf₁ hf₂))) }
    let Φ₂ : (H.toDescentData p).obj x.snd ⟶ (H.toDescentData p).obj y.snd :=
      { hom i := (Φ.hom i).snd
        comm := by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          have c := congrArg CategoricalPullback.Hom.snd (Φ.comm q f₁ f₂ hf₁ hf₂)
          exact (congrArg (fun t => (H.map f₁.op.toLoc).toFunctor.map (Φ.hom i₁).snd ≫ t)
            (twoFibreProduct_toDescentData_hom_snd f g p y q f₁ f₂ hf₁ hf₂)).symm.trans
            (c.trans (congrArg (fun t => t ≫ (H.map f₂.op.toLoc).toFunctor.map (Φ.hom i₂).snd)
              (twoFibreProduct_toDescentData_hom_snd f g p x q f₁ f₂ hf₁ hf₂))) }
    let a := (F.toDescentData p).preimage Φ₁
    let b := (H.toDescentData p).preimage Φ₂
    have ha : ∀ i, (F.map (p i).op.toLoc).toFunctor.map a = (Φ.hom i).fst := fun i =>
      congrFun (congrArg Pseudofunctor.DescentData.Hom.hom
        ((F.toDescentData p).map_preimage Φ₁)) i
    have hb : ∀ i, (H.map (p i).op.toLoc).toFunctor.map b = (Φ.hom i).snd := fun i =>
      congrFun (congrArg Pseudofunctor.DescentData.Hom.hom
        ((H.toDescentData p).map_preimage Φ₂)) i
    have w : (f.app ⟨op S⟩).toFunctor.map a ≫ y.iso.hom =
        x.iso.hom ≫ (g.app ⟨op S⟩).toFunctor.map b := by
      apply hG.map_injective
      ext i
      simp only [Functor.map_comp, Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.toDescentData_map_hom]
      refine square_of_naturality ((f.app _).toFunctor.map (Φ.hom i).fst)
        ((g.app _).toFunctor.map (Φ.hom i).snd) _ _
        ((Cat.Hom.toNatIso (f.naturality (p i).op.toLoc)).app x.fst)
        ((Cat.Hom.toNatIso (f.naturality (p i).op.toLoc)).app y.fst)
        ((Cat.Hom.toNatIso (g.naturality (p i).op.toLoc)).app x.snd)
        ((Cat.Hom.toNatIso (g.naturality (p i).op.toLoc)).app y.snd) _ _ ?_ ?_ (by
          have hw := (Φ.hom i).w
          erw [twoFibreProduct_map_obj_iso_hom f g (p i).op y,
            twoFibreProduct_map_obj_iso_hom f g (p i).op x] at hw
          exact hw)
      · rw [← ha i]
        exact (f.naturality (p i).op.toLoc).hom.toNatTrans.naturality a
      · rw [← hb i]
        exact (g.naturality (p i).op.toLoc).hom.toNatTrans.naturality b
    refine ⟨⟨a, b, w⟩, ?_⟩
    ext i
    apply CategoricalPullback.hom_ext
    · exact ha i
    · exact hb i
  have hess : ((TauCeti.Stack.twoFiberProduct f g).toDescentData p).EssSurj := by
    refine ⟨fun D => ?_⟩
    let D₁ := (twoFibreProductFstDescentData f g p).obj D
    let D₂ := (TauCeti.Stack.twoFiberProduct.descentDataSnd f g p).obj D
    let M₁ := (F.toDescentData p).objPreimage D₁
    let M₂ := (H.toDescentData p).objPreimage D₂
    let α₁ := (F.toDescentData p).objObjPreimageIso D₁
    let α₂ := (H.toDescentData p).objObjPreimageIso D₂
    let E := ((Pseudofunctor.StrongTrans.toDescentDataCompMapDescentDataIso f p).app M₁).symm ≪≫ (f.mapDescentData p).mapIso α₁ ≪≫
      twoFibreProductCrossIso f g p D ≪≫ (g.mapDescentData p).mapIso α₂.symm ≪≫
      (Pseudofunctor.StrongTrans.toDescentDataCompMapDescentDataIso g p).app M₂
    let e := hG.preimageIso E
    let x : CategoricalPullback (f.app ⟨op S⟩).toFunctor (g.app ⟨op S⟩).toFunctor :=
      ⟨M₁, M₂, e⟩
    have he : ∀ i, (G.map (p i).op.toLoc).toFunctor.map e.hom =
        (f.naturality (p i).op.toLoc).inv.toNatTrans.app M₁ ≫
          (f.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₁ i).hom ≫ (D.obj i).iso.hom ≫
            (g.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₂ i).inv ≫
              (g.naturality (p i).op.toLoc).hom.toNatTrans.app M₂ := fun i => by
      rw [Pseudofunctor.DescentData.isoApp_hom, Pseudofunctor.DescentData.isoApp_inv]
      exact congrFun (congrArg Pseudofunctor.DescentData.Hom.hom (hG.map_preimage E.hom)) i
    refine ⟨x, ⟨Pseudofunctor.DescentData.isoMk (fun i => CategoricalPullback.mkIso
      (Pseudofunctor.DescentData.isoApp α₁ i) (Pseudofunctor.DescentData.isoApp α₂ i) ?_) ?_⟩⟩
    · have key : (((TauCeti.Stack.twoFiberProduct f g).map (p i).op.toLoc).toFunctor.obj x).iso.hom =
          (f.naturality (p i).op.toLoc).hom.toNatTrans.app M₁ ≫
            ((f.naturality (p i).op.toLoc).inv.toNatTrans.app M₁ ≫
              (f.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₁ i).hom ≫ (D.obj i).iso.hom ≫
                (g.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₂ i).inv ≫
                  (g.naturality (p i).op.toLoc).hom.toNatTrans.app M₂) ≫
              (g.naturality (p i).op.toLoc).inv.toNatTrans.app M₂ :=
        (twoFibreProduct_map_obj_iso_hom f g (p i).op x).trans (by rw [he i])
      refine Eq.trans ?_ (congrArg
        (· ≫ (g.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₂ i).hom) key).symm
      exact comp_eq_conj_cancel ((f.app _).toFunctor.map (Pseudofunctor.DescentData.isoApp α₁ i).hom)
        (D.obj i).iso.hom ((g.app _).toFunctor.mapIso (Pseudofunctor.DescentData.isoApp α₂ i))
        ((Cat.Hom.toNatIso (g.naturality (p i).op.toLoc)).app M₂)
        ((Cat.Hom.toNatIso (f.naturality (p i).op.toLoc)).app M₁)
    · intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
      apply CategoricalPullback.hom_ext
      · have h := (α₁.hom.comm q f₁ f₂ hf₁ hf₂).trans
          (congrArg (· ≫ (F.map f₂.op.toLoc).toFunctor.map (α₁.hom.hom i₂))
            (twoFibreProduct_toDescentData_hom_fst f g p x q f₁ f₂ hf₁ hf₂).symm)
        rw [← Pseudofunctor.DescentData.isoApp_hom α₁ i₁,
          ← Pseudofunctor.DescentData.isoApp_hom α₁ i₂] at h
        exact h
      · have h := (α₂.hom.comm q f₁ f₂ hf₁ hf₂).trans
          (congrArg (· ≫ (H.map f₂.op.toLoc).toFunctor.map (α₂.hom.hom i₂))
            (twoFibreProduct_toDescentData_hom_snd f g p x q f₁ f₂ hf₁ hf₂).symm)
        rw [← Pseudofunctor.DescentData.isoApp_hom α₂ i₁,
          ← Pseudofunctor.DescentData.isoApp_hom α₂ i₂] at h
        exact h
  exact { }

end Descent


end HodgeAtoms.Stack
