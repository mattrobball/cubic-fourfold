module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.MorphismProperty.Representable

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square `a : h_V ⟶ Y`, `g : V ⟶ U` over `φ : Y ⟶ X` and `t : h_U ⟶ X` with
`g` separated, the isomorphisms of two objects of `Y` pulled back from `V` form a closed subspace
of the isomorphisms of their images in `X`. -/
@[blueprint "isom_closed_immersion_of_atlas_square"]
theorem exists_isClosedImmersion_isomSpace_of_square {Y X : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y X) {U V W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X) (g : V ⟶ U) [IsSeparated g]
    (a : StackInGroupoids.Hom (schemeStack V) Y)
    (hsq : IsTwoCartesian a (schemeStackMap g) φ t)
    (α : StackInGroupoids.Hom (schemeStack W) Y) (v : W ⟶ V)
    (R₀ : SpaceRep α ((schemeStackMap v).vcomp a))
    (R' : SpaceRep (α.vcomp φ) (((schemeStackMap v).vcomp a).vcomp φ)) :
    ∃ i : R₀.isomSpace ⟶ R'.isomSpace,
      MorphismProperty.presheaf @IsClosedImmersion i ∧ i ≫ R'.isomToBase = R₀.isomToBase := by
  -- restriction of isomorphisms commutes with `φ`
  have hflat : ∀ {C : Type (u + 1)} [Category.{u} C] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : C}
      (e₁ : A₁ ⟶ A₂) (n₁ : A₂ ⟶ A₃) (m : A₃ ⟶ A₄) (z : A₄ ⟶ A₅) (mi : A₅ ⟶ A₆)
      (n₂ : A₆ ⟶ A₇) (e₂ : A₇ ⟶ A₈),
      e₁ ≫ n₁ ≫ m ≫ z ≫ mi ≫ n₂ ≫ e₂ = (e₁ ≫ n₁ ≫ m) ≫ z ≫ (mi ≫ n₂) ≫ e₂ := by
    intro C _ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ e₁ n₁ m z mi n₂ e₂
    simp only [Category.assoc]
  have hmapTr : ∀ {S Z W₁ W₂ : Scheme.{u}} (β : StackInGroupoids.Hom (schemeStack W₁) Y)
      (γ : StackInGroupoids.Hom (schemeStack W₂) Y)
      (σ : Z ⟶ S) {p : S ⟶ W₁} {q : S ⟶ W₂}
      (θ : (β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj p) ≅
        (γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)),
      (φ.app (.mk (op Z))).toFunctor.mapIso (StacksBridge.transpIso σ θ) =
        StacksBridge.transpIso (α := β.vcomp φ) (β := γ.vcomp φ) σ
          ((φ.app (.mk (op S))).toFunctor.mapIso θ) := by
    intro S Z W₁ W₂ β γ σ p q θ
    apply Iso.ext
    rw [Functor.mapIso_hom, StacksBridge.transpIso_hom]
    erw [StacksBridge.transpIso_hom]
    rw [StacksBridge.appCompIso_hom, StacksBridge.appCompIso_inv,
      StacksBridge.appCompIso_hom, StacksBridge.appCompIso_inv]
    have hnat : (φ.naturality σ.op.toLoc).hom.toNatTrans.app
          ((β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj p)) ≫
        (X.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
          ((φ.app (.mk (op S))).toFunctor.map θ.hom) =
        (φ.app (.mk (op Z))).toFunctor.map
          ((Y.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map θ.hom) ≫
        (φ.naturality σ.op.toLoc).hom.toNatTrans.app
          ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)) :=
      ((Cat.Hom.toNatIso (φ.naturality σ.op.toLoc)).hom.naturality θ.hom).symm
    have hinv : (φ.naturality σ.op.toLoc).hom.toNatTrans.app
          ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)) ≫
        (φ.naturality σ.op.toLoc).inv.toNatTrans.app
          ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app
        ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)))
        (φ.naturality σ.op.toLoc).hom_inv_id
    have hn1 : ((β.vcomp φ).naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) =
        (φ.app (.mk (op Z))).toFunctor.map
            ((β.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) ≫
          (φ.naturality σ.op.toLoc).hom.toNatTrans.app
            ((β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj p)) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app β φ σ.op.toLoc _
    have hn2 : ((γ.vcomp φ).naturality σ.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj q) =
        (φ.naturality σ.op.toLoc).inv.toNatTrans.app
            ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)) ≫
          (φ.app (.mk (op Z))).toFunctor.map
            ((γ.naturality σ.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj q)) :=
      Pseudofunctor.StrongTrans.comp_naturality_inv_app γ φ σ.op.toLoc _
    erw [hn1, hn2]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    have hmid : (φ.naturality σ.op.toLoc).hom.toNatTrans.app
          ((β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj p)) ≫
        (X.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
          ((φ.app (.mk (op S))).toFunctor.map θ.hom) ≫
        (φ.naturality σ.op.toLoc).inv.toNatTrans.app
          ((γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q)) =
        (φ.app (.mk (op Z))).toFunctor.map
          ((Y.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map θ.hom) := by
      rw [reassoc_of% hnat]
      exact (congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)
    rw [← hmid]
    simp only [Category.assoc]
    exact hflat _ _ _ _ _ _ _
  have htrans : ∀ {S₁ S₂ S₃ S Z : Scheme.{u}}
      (β : StackInGroupoids.Hom (schemeStack S₁) X) (γ : StackInGroupoids.Hom (schemeStack S₂) X)
      (δ : StackInGroupoids.Hom (schemeStack S₃) X) (σ : Z ⟶ S)
      {p : S ⟶ S₁} {q : S ⟶ S₂} {r : S ⟶ S₃}
      (i : (β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj p) ≅
        (γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q))
      (j : (γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj q) ≅
        (δ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj r)),
      StacksBridge.transpIso (α := β) (β := δ) σ (i ≪≫ j) =
        StacksBridge.transpIso (α := β) (β := γ) σ i ≪≫
          StacksBridge.transpIso (α := γ) (β := δ) σ j := by
    intro S₁ S₂ S₃ S Z β γ δ σ p q r i j
    rw [StacksBridge.transpIso_eq, StacksBridge.transpIso_eq, StacksBridge.transpIso_eq]
    ext
    simp
  obtain ⟨cell, hlift⟩ := hsq.exists_lift_isEquivalence
  have hsm : ∀ {S T T' : Scheme.{u}} (h : T ⟶ T') (x : S ⟶ T),
      ((schemeStackMap h).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) =
        StacksBridge.mapObj (x ≫ h) := by
    intro S T T' h x
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq]
    rfl
  have hdisc : ∀ {T : Scheme.{u}} (S : Scheme.{u})
      {o o' : (schemeStack T).toSchPseudofunctor.obj (.mk (op S))} (m n : o ⟶ o'), m = n := by
    intro T S o o' m n
    exact @Subsingleton.elim (o.down ⟶ o'.down) _ m n
  have hκ : ∀ {T S Z : Scheme.{u}} {F : StackInGroupoids.{u}}
      (β γ : StackInGroupoids.Hom (schemeStack T) F) (κ : @Iso ((schemeStack T).toSchPseudofunctor ⟶ F.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory β γ) (σ : Z ⟶ S) (x : S ⟶ T)
      (i : ∀ (S : Scheme.{u}) (x : S ⟶ T),
        (β.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) ≅
          (γ.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x))
      (hi : ∀ (S : Scheme.{u}) (x : S ⟶ T),
        (i S x).hom = (κ.hom.as.app (.mk (op S))).toNatTrans.app (StacksBridge.mapObj x)),
      StacksBridge.transpIso (α := β) (β := γ) σ (i S x) = i Z (σ ≫ x) := by
    intro T S Z F β γ κ σ x i hi
    apply Iso.ext
    rw [StacksBridge.transpIso_hom, StacksBridge.appCompIso_hom, StacksBridge.appCompIso_inv,
      hi, hi]
    have hn : (κ.hom.as.app (.mk (op Z))).toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map σ.op.toLoc).toFunctor.obj
            (StacksBridge.mapObj x)) ≫
        (γ.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj x) =
        (β.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj x) ≫
        (F.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
          ((κ.hom.as.app (.mk (op S))).toNatTrans.app (StacksBridge.mapObj x)) :=
      congrArg (fun m => m.toNatTrans.app (StacksBridge.mapObj x))
        (κ.hom.as.naturality σ.op.toLoc)
    have hinv : (γ.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj x) ≫
        (γ.naturality σ.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj x) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (StacksBridge.mapObj x))
        (γ.naturality σ.op.toLoc).hom_inv_id
    have hsub : ∀ (o o' : (schemeStack T).toSchPseudofunctor.obj (.mk (op Z))) (E : o = o'),
        eqToHom (congrArg (β.app (.mk (op Z))).toFunctor.obj E) ≫
          (κ.hom.as.app (.mk (op Z))).toNatTrans.app o' ≫
          eqToHom (congrArg (γ.app (.mk (op Z))).toFunctor.obj E).symm =
        (κ.hom.as.app (.mk (op Z))).toNatTrans.app o := by
      intro o o' E
      subst E
      simp
    simp only [Category.assoc]
    erw [← reassoc_of% hn, reassoc_of% hinv]
    exact hsub _ _ (StacksBridge.schemeStack_map_toLoc_mapObj σ.op x).symm
  have hstrict : ∀ {T T' S Z : Scheme.{u}} {F : StackInGroupoids.{u}} (h : T ⟶ T')
      (r : StackInGroupoids.Hom (schemeStack T') F) (σ : Z ⟶ S) (x : S ⟶ T) (y : S ⟶ T')
      (c : (((schemeStackMap h).vcomp r).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) =
        (r.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj y))
      (c' : (((schemeStackMap h).vcomp r).app (.mk (op Z))).toFunctor.obj
          (StacksBridge.mapObj (σ ≫ x)) =
        (r.app (.mk (op Z))).toFunctor.obj (StacksBridge.mapObj (σ ≫ y)))
      (hy : x ≫ h = y),
      StacksBridge.transpIso (α := (schemeStackMap h).vcomp r) (β := r) σ (eqToIso c) =
        eqToIso c' := by
    intro T T' S Z F h r σ x y c c' hy
    subst hy
    apply Iso.ext
    rw [StacksBridge.transpIso_hom, StacksBridge.appCompIso_hom, StacksBridge.appCompIso_inv,
      eqToIso.hom, eqToIso.hom]
    have hn : (((schemeStackMap h).vcomp r).naturality σ.op.toLoc).hom.toNatTrans.app
          (StacksBridge.mapObj x) =
        (r.app (.mk (op Z))).toFunctor.map
            (((schemeStackMap h).naturality σ.op.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj x)) ≫
          (r.naturality σ.op.toLoc).hom.toNatTrans.app
            (((schemeStackMap h).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x)) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app (schemeStackMap h) r σ.op.toLoc _
    have hcast : eqToHom c =
        (r.app (.mk (op S))).toFunctor.map (eqToHom (hsm h x)) :=
      (eqToHom_map _ _).symm
    have hnat : (r.naturality σ.op.toLoc).hom.toNatTrans.app
          (((schemeStackMap h).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x)) ≫
        (F.toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
          ((r.app (.mk (op S))).toFunctor.map (eqToHom (hsm h x))) =
        (r.app (.mk (op Z))).toFunctor.map
          (((schemeStack T').toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
            (eqToHom (hsm h x))) ≫
        (r.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (x ≫ h)) :=
      ((Cat.Hom.toNatIso (r.naturality σ.op.toLoc)).hom.naturality (eqToHom (hsm h x))).symm
    have hinv : (r.naturality σ.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (x ≫ h)) ≫
        (r.naturality σ.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj (x ≫ h)) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (StacksBridge.mapObj (x ≫ h)))
        (r.naturality σ.op.toLoc).hom_inv_id
    have hE : ((schemeStackMap h).app (.mk (op Z))).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map σ.op.toLoc).toFunctor.obj
            (StacksBridge.mapObj x)) =
        ((schemeStack T').toSchPseudofunctor.map σ.op.toLoc).toFunctor.obj
          (StacksBridge.mapObj (x ≫ h)) := by
      rw [StacksBridge.schemeStack_map_toLoc_mapObj, StacksBridge.schemeStack_map_toLoc_mapObj,
        hsm]
      exact congrArg StacksBridge.mapObj (Category.assoc _ _ _)
    have hm : ((schemeStackMap h).naturality σ.op.toLoc).hom.toNatTrans.app
          (StacksBridge.mapObj x) ≫
        ((schemeStack T').toSchPseudofunctor.map σ.op.toLoc).toFunctor.map
          (eqToHom (hsm h x)) = eqToHom hE := hdisc _ _ _
    rw [hn, hcast]
    have hgen : ∀ {C : Type (u + 1)} [Category.{u} C] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ B : C}
        (e₁ : A₁ ⟶ A₂) (A : A₂ ⟶ A₃) (N : A₃ ⟶ A₄) (G : A₄ ⟶ A₅) (Ni : A₅ ⟶ A₆)
        (e₂ : A₆ ⟶ A₇) (R : A₃ ⟶ B) (N' : B ⟶ A₅) (R' : B ⟶ A₆) (_ : N ≫ G = R ≫ N')
        (_ : N' ≫ Ni = R'), (e₁ ≫ A ≫ N) ≫ G ≫ Ni ≫ e₂ = e₁ ≫ (A ≫ R) ≫ R' ≫ e₂ := by
      intro C _ A₁ A₂ A₃ A₄ A₅ A₆ A₇ B e₁ A N G Ni e₂ R N' R' h₁ h₂
      subst h₂
      simp only [Category.assoc]
      rw [reassoc_of% h₁]
    refine (hgen _ _ _ _ _ _ _ _ _ hnat hinv).trans ?_
    erw [← Functor.map_comp, hm, eqToHom_map, Category.id_comp, eqToHom_trans, eqToHom_trans]
  have hc : ∀ {S T T' : Scheme.{u}} {F : StackInGroupoids.{u}} (h : T ⟶ T')
      (r : StackInGroupoids.Hom (schemeStack T') F) (x : S ⟶ T) (y : S ⟶ T') (_ : x ≫ h = y),
      (((schemeStackMap h).vcomp r).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) =
        (r.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj y) := by
    intro S T T' F h r x y hy
    exact congrArg (r.app (.mk (op S))).toFunctor.obj
      ((hsm h x).trans (congrArg StacksBridge.mapObj hy))
  let cellAt : ∀ (S : Scheme.{u}) (x : S ⟶ V),
      ((a.vcomp φ).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) ≅
        (((schemeStackMap g).vcomp t).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) :=
    fun S x =>
    { hom := (cell.hom.as.app (.mk (op S))).toNatTrans.app (StacksBridge.mapObj x)
      inv := (cell.inv.as.app (.mk (op S))).toNatTrans.app (StacksBridge.mapObj x)
      hom_inv_id := congrArg (fun m => (m.as.app (.mk (op S))).toNatTrans.app
        (StacksBridge.mapObj x)) cell.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app (.mk (op S))).toNatTrans.app
        (StacksBridge.mapObj x)) cell.inv_hom_id }
  let cT : ∀ (S : Scheme.{u}) (x : S ⟶ V) (y : S ⟶ U) (_ : x ≫ g = y),
      ((a.vcomp φ).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj x) ≅
        (t.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj y) := fun S x y hy =>
    cellAt S x ≪≫ eqToIso (hc g t x y hy)
  have hmod : ∀ {S Z : Scheme.{u}} (σ : Z ⟶ S) (x : S ⟶ V) (y : S ⟶ U) (hy : x ≫ g = y),
      StacksBridge.transpIso (α := a.vcomp φ) (β := t) σ (cT S x y hy) =
        cT Z (σ ≫ x) (σ ≫ y) (by rw [Category.assoc, hy]) := by
    intro S Z σ x y hy
    dsimp only [cT]
    rw [htrans (a.vcomp φ) ((schemeStackMap g).vcomp t) t σ,
      hκ (a.vcomp φ) ((schemeStackMap g).vcomp t) cell σ x cellAt (fun _ _ => rfl),
      hstrict g t σ x y (hc g t x y hy) (hc g t (σ ≫ x) (σ ≫ y) (by rw [Category.assoc, hy])) hy]
  -- the lift to the fibre product is an equivalence
  have hP1 : ∀ (S : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op S))) (z : S ⟶ U)
      (ψ : (φ.app (.mk (op S))).toFunctor.obj y ≅
        (t.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj z)),
      ∃ (w : S ⟶ V) (e : (a.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ≅ y)
        (hw : w ≫ g = z),
        (φ.app (.mk (op S))).toFunctor.mapIso e ≪≫ ψ = cT S w z hw := by
    intro S y z ψ
    have := hlift (op S)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} φ t a (schemeStackMap g) cell
    let Q : Limits.CategoricalPullback (φ.app (.mk (op S))).toFunctor
        (t.app (.mk (op S))).toFunctor := ⟨y, StacksBridge.mapObj z, ψ⟩
    let w' := (L.app (.mk (op S))).toFunctor.objPreimage Q
    let w : S ⟶ V := w'.down.as
    have hw' : StacksBridge.mapObj w = w' := by
      rw [StacksBridge.mapObj_eq]
      rfl
    have i : (L.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ≅ Q :=
      eqToIso (congrArg (L.app (.mk (op S))).toFunctor.obj hw') ≪≫
        (L.app (.mk (op S))).toFunctor.objObjPreimageIso Q
    have hw : w ≫ g = z := by
      have m : (StacksBridge.mapObj (w ≫ g) :
          (schemeStack U).toSchPseudofunctor.obj (.mk (op S))) ⟶ StacksBridge.mapObj z :=
        eqToHom (hsm g w).symm ≫ i.hom.snd
      rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq] at m
      exact Discrete.eq_of_hom m
    refine ⟨w, (Limits.CategoricalPullback.π₁ _ _).mapIso i, hw, ?_⟩
    apply Iso.ext
    have hsnd : i.hom.snd = eqToHom ((hsm g w).trans (congrArg StacksBridge.mapObj hw)) :=
      hdisc S _ _
    have h := i.hom.w
    rw [hsnd] at h
    erw [eqToHom_map] at h
    exact h
  have hP2 : ∀ (S : Scheme.{u}) (w w' : S ⟶ V) (y : S ⟶ U) (hw : w ≫ g = y) (hw' : w' ≫ g = y)
      (e : (a.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ≅
        (a.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w')),
      (φ.app (.mk (op S))).toFunctor.mapIso e ≪≫ cT S w' y hw' = cT S w y hw → w = w' := by
    intro S w w' y hw hw' e h
    have := hlift (op S)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} φ t a (schemeStackMap g) cell
    have c : ((schemeStackMap g).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) =
        ((schemeStackMap g).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w') := by
      rw [hsm, hsm, hw, hw']
    let m : (L.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ⟶
        (L.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w') :=
      { fst := e.hom
        snd := eqToHom c
        w := by
          have h' := congrArg Iso.hom h
          change (φ.app (.mk (op S))).toFunctor.map e.hom ≫ (cellAt S w').hom ≫
              eqToHom (hc g t w' y hw') = (cellAt S w).hom ≫ eqToHom (hc g t w y hw) at h'
          change (φ.app (.mk (op S))).toFunctor.map e.hom ≫ (cellAt S w').hom =
              (cellAt S w).hom ≫ (t.app (.mk (op S))).toFunctor.map (eqToHom c)
          erw [eqToHom_map]
          apply (cancel_mono (eqToHom (hc g t w' y hw'))).mp
          refine (Category.assoc _ _ _).trans (h'.trans ?_)
          exact ((Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))).symm }
    have k := (L.app (.mk (op S))).toFunctor.preimage m
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq] at k
    exact Discrete.eq_of_hom k
  have hP3 : ∀ (S : Scheme.{u}) (w : S ⟶ V)
      (ψ : (a.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ≅
        (a.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w)),
      (φ.app (.mk (op S))).toFunctor.mapIso ψ = Iso.refl _ → ψ = Iso.refl _ := by
    intro S w ψ h
    have := hlift (op S)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} φ t a (schemeStackMap g) cell
    let m : (L.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) ⟶
        (L.app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj w) :=
      { fst := ψ.hom
        snd := 𝟙 _
        w := by
          have h' : (φ.app (.mk (op S))).toFunctor.map ψ.hom = 𝟙 _ := congrArg Iso.hom h
          change (φ.app (.mk (op S))).toFunctor.map ψ.hom ≫ (cellAt S w).hom =
              (cellAt S w).hom ≫ (t.app (.mk (op S))).toFunctor.map (𝟙 _)
          rw [h', CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
    obtain ⟨k, hk⟩ := (L.app (.mk (op S))).toFunctor.map_surjective m
    have hk1 : k = 𝟙 _ := hdisc S _ _
    rw [hk1, CategoryTheory.Functor.map_id] at hk
    apply Iso.ext
    exact (congrArg (fun f => f.fst) hk).symm
  obtain ⟨iso1, h1, h1'⟩ := StacksBridge.isomSpace_iso_isomPointwise R₀
  obtain ⟨iso2, h2, h2'⟩ := StacksBridge.isomSpace_iso_isomPointwise R'
  let J : StacksBridge.isomPointwise α ((schemeStackMap v).vcomp a) ⟶
      StacksBridge.isomPointwise (α.vcomp φ) (((schemeStackMap v).vcomp a).vcomp φ) :=
    { app := fun S => TypeCat.ofHom fun x => ⟨x.1, (φ.app ⟨S.unop |> op⟩).toFunctor.mapIso x.2⟩
      naturality := fun S S' f => by
        refine ConcreteCategory.ext_apply fun ⟨p, θ⟩ => ?_
        simp only [ConcreteCategory.comp_apply]
        erw [StacksBridge.isomPointwise_map_apply, StacksBridge.isomPointwise_map_apply]
        exact Sigma.ext rfl (heq_of_eq (hmapTr _ _ _ _)) }
  have hβ : ∀ {S' : Scheme.{u}} (x : S' ⟶ W),
      (((schemeStackMap v).vcomp a).app (.mk (op S'))).toFunctor.obj (StacksBridge.mapObj x) =
        (a.app (.mk (op S'))).toFunctor.obj (StacksBridge.mapObj (x ≫ v)) := fun x =>
    hc v a x (x ≫ v) rfl
  have hJinj : ∀ (S : Scheme.{u}ᵒᵖ), Function.Injective (J.app S) := by
    rintro S ⟨p, θ⟩ ⟨p', θ'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1
    have h3 := eq_of_heq h2
    obtain ⟨χ, rfl⟩ : ∃ χ : _ ≅ (a.app (.mk (op S.unop))).toFunctor.obj
        (StacksBridge.mapObj (p ≫ v)), θ = χ ≪≫ eqToIso (hβ p).symm :=
      ⟨θ ≪≫ eqToIso (hβ p), by ext; simp⟩
    obtain ⟨χ', rfl⟩ : ∃ χ' : _ ≅ (a.app (.mk (op S.unop))).toFunctor.obj
        (StacksBridge.mapObj (p ≫ v)), θ' = χ' ≪≫ eqToIso (hβ p).symm :=
      ⟨θ' ≪≫ eqToIso (hβ p), by ext; simp⟩
    have h4 : (φ.app (.mk (op S.unop))).toFunctor.mapIso χ =
        (φ.app (.mk (op S.unop))).toFunctor.mapIso χ' := by
      erw [Functor.mapIso_trans, Functor.mapIso_trans] at h3
      exact Iso.ext ((cancel_mono
        ((φ.app (.mk (op S.unop))).toFunctor.mapIso (eqToIso (hβ p).symm)).hom).mp
        (congrArg Iso.hom h3))
    have h5 : χ.symm ≪≫ χ' = Iso.refl _ := by
      apply hP3 S.unop (p ≫ v)
      rw [Functor.mapIso_trans, Functor.mapIso_symm, h4, Iso.symm_self_id]
    have h6 : χ' = χ := by
      have := congrArg (fun i => χ ≪≫ i) h5
      simp only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans, Iso.trans_refl] at this
      exact this
    rw [h6]
  have hJ : MorphismProperty.presheaf @IsClosedImmersion J := by
    refine MorphismProperty.relative.of_exists fun S s => ?_
    obtain ⟨τ, θ', hy⟩ : ∃ (τ : S ⟶ W) (θ' : _), yonedaEquiv s = ⟨τ, θ'⟩ :=
      ⟨(yonedaEquiv s).1, (yonedaEquiv s).2, rfl⟩
    have hβ' : ∀ {S' : Scheme.{u}} (σ : S' ⟶ S),
        (((schemeStackMap v).vcomp a).app (.mk (op S'))).toFunctor.obj
            (StacksBridge.mapObj (σ ≫ τ)) =
          (a.app (.mk (op S'))).toFunctor.obj (StacksBridge.mapObj (σ ≫ (τ ≫ v))) := fun σ =>
      hc v a (σ ≫ τ) (σ ≫ (τ ≫ v)) (Category.assoc _ _ _)
    let θa : ((α.vcomp φ).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj τ) ≅
        ((a.vcomp φ).app (.mk (op S))).toFunctor.obj (StacksBridge.mapObj (τ ≫ v)) :=
      θ' ≪≫ (φ.app (.mk (op S))).toFunctor.mapIso (eqToIso (hβ τ))
    obtain ⟨w, e, hw, hcomp⟩ := hP1 S _ ((τ ≫ v) ≫ g) (θa ≪≫ cT S (τ ≫ v) _ rfl)
    let k : S ⟶ Limits.pullback g g := Limits.pullback.lift w (τ ≫ v) hw
    let j : Limits.pullback (Limits.pullback.diagonal g) k ⟶ S := Limits.pullback.snd _ _
    have hfac : ∀ {S' : Scheme.{u}} (σ : S' ⟶ S), σ ≫ w = σ ≫ (τ ≫ v) →
        ∃ z : S' ⟶ Limits.pullback (Limits.pullback.diagonal g) k, z ≫ j = σ := by
      intro S' σ h
      refine ⟨Limits.pullback.lift (σ ≫ w) σ ?_, Limits.pullback.lift_snd _ _ _⟩
      apply Limits.pullback.hom_ext
      · simp [k]
      · simp [k, h]
    have hj : j ≫ w = j ≫ (τ ≫ v) := by
      have h0 := Limits.pullback.condition (f := Limits.pullback.diagonal g) (g := k)
      have h1 := congrArg (· ≫ Limits.pullback.fst g g) h0
      have h2 := congrArg (· ≫ Limits.pullback.snd g g) h0
      simp only [Category.assoc, k, Limits.pullback.diagonal_fst, Limits.pullback.diagonal_snd,
        Limits.pullback.lift_fst, Limits.pullback.lift_snd, Category.comp_id] at h1 h2
      exact h1.symm.trans h2
    have hbeta : ∀ {S' : Scheme.{u}} (σ : S' ⟶ S),
        StacksBridge.transpIso (α := α.vcomp φ) (β := ((schemeStackMap v).vcomp a).vcomp φ)
            σ θ' ≪≫ (φ.app (.mk (op S'))).toFunctor.mapIso (eqToIso (hβ' σ)) =
          StacksBridge.transpIso (α := α.vcomp φ) (β := a.vcomp φ) σ θa := by
      intro S' σ
      dsimp only [θa]
      erw [htrans (α.vcomp φ) (((schemeStackMap v).vcomp a).vcomp φ) (a.vcomp φ) σ,
        ← hmapTr ((schemeStackMap v).vcomp a) a σ (eqToIso (hβ τ)),
        hstrict v a σ τ (τ ≫ v) (hβ τ) (hβ' σ) rfl]
      exact rfl
    have hlifts : ∀ {S' : Scheme.{u}} (σ : S' ⟶ S),
        (∃ θ : (α.app (.mk (op S'))).toFunctor.obj (StacksBridge.mapObj (σ ≫ τ)) ≅
            (a.app (.mk (op S'))).toFunctor.obj (StacksBridge.mapObj (σ ≫ (τ ≫ v))),
          (φ.app (.mk (op S'))).toFunctor.mapIso θ =
            StacksBridge.transpIso (α := α.vcomp φ) (β := a.vcomp φ) σ θa) ↔
          σ ≫ w = σ ≫ (τ ≫ v) := by
      intro S' σ
      let E := StacksBridge.transpIso (α := a) (β := α) σ e
      have key : (φ.app (.mk (op S'))).toFunctor.mapIso E ≪≫
          StacksBridge.transpIso (α := α.vcomp φ) (β := a.vcomp φ) σ θa ≪≫
            cT S' (σ ≫ (τ ≫ v)) (σ ≫ ((τ ≫ v) ≫ g)) (Category.assoc _ _ _) =
          cT S' (σ ≫ w) (σ ≫ ((τ ≫ v) ≫ g)) (by rw [Category.assoc, hw]) := by
        have h0 := congrArg (StacksBridge.transpIso (α := a.vcomp φ) (β := t) σ) hcomp
        erw [htrans (a.vcomp φ) (α.vcomp φ) t σ,
          htrans (α.vcomp φ) (a.vcomp φ) t σ, hmod, hmod] at h0
        exact (congrArg (fun i => i ≪≫
          StacksBridge.transpIso (α := α.vcomp φ) (β := a.vcomp φ) σ θa ≪≫
          cT S' (σ ≫ (τ ≫ v)) (σ ≫ ((τ ≫ v) ≫ g)) (Category.assoc _ _ _))
          (hmapTr a α σ e)).trans h0
        all_goals first | exact hw | rfl
      constructor
      · rintro ⟨θ, hθ⟩
        refine hP2 S' (σ ≫ w) (σ ≫ (τ ≫ v)) (σ ≫ ((τ ≫ v) ≫ g)) (by rw [Category.assoc, hw])
          (Category.assoc _ _ _) (E ≪≫ θ) ?_
        erw [Functor.mapIso_trans, hθ, Iso.trans_assoc]
        exact key
      · intro h
        refine ⟨E.symm ≪≫ eqToIso (congrArg (fun x => (a.app (.mk (op S'))).toFunctor.obj
          (StacksBridge.mapObj x)) h), ?_⟩
        have hsubst : ∀ (x x' : S' ⟶ V) (y : S' ⟶ U) (hx : x ≫ g = y) (hx' : x' ≫ g = y)
            (h : x = x'), cT S' x y hx = (φ.app (.mk (op S'))).toFunctor.mapIso
              (eqToIso (congrArg (fun x => (a.app (.mk (op S'))).toFunctor.obj
                (StacksBridge.mapObj x)) h)) ≪≫ cT S' x' y hx' := by
          intro x x' y hx hx' h
          subst h
          apply Iso.ext
          change _ = (φ.app (.mk (op S'))).toFunctor.map (𝟙 _) ≫ (cT S' x y hx').hom
          rw [CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).symm
        have hcancel : ∀ {C : Type (u + 1)} [Category.{u} C] {A₁ A₂ A₃ A₄ : C}
            (i : A₁ ≅ A₂) (j : A₂ ≅ A₃) (l : A₁ ≅ A₃) (k : A₃ ≅ A₄),
            i ≪≫ j ≪≫ k = l ≪≫ k → j = i.symm ≪≫ l := by
          intro C _ A₁ A₂ A₃ A₄ i j l k h
          have h' := congrArg Iso.hom h
          simp only [Iso.trans_hom] at h'
          rw [← Category.assoc] at h'
          have h'' := (cancel_mono k.hom).mp h'
          apply Iso.ext
          rw [Iso.trans_hom, Iso.symm_hom, ← h'', Iso.inv_hom_id_assoc]
        have hk := key.trans (hsubst (σ ≫ w) (σ ≫ (τ ≫ v)) _ (by rw [Category.assoc, hw])
          (Category.assoc _ _ _) h)
        exact (Functor.mapIso_trans _ _ _).trans (hcancel _ _ _ _ hk).symm
    have hyv : ∀ {S' : Scheme.{u}} (σ : S' ⟶ S), s.app (op S') σ =
        (⟨σ ≫ τ, StacksBridge.transpIso (α := α.vcomp φ)
            (β := ((schemeStackMap v).vcomp a).vcomp φ) σ θ'⟩ :
          StacksBridge.isomPointwiseObj (α.vcomp φ)
            (((schemeStackMap v).vcomp a).vcomp φ) (op S')) := by
      intro S' σ
      have h0 := ConcreteCategory.congr_hom (s.naturality σ.op) (𝟙 S)
      simp only [ConcreteCategory.comp_apply] at h0
      have h1 : (yoneda.obj S).map σ.op (𝟙 S) = σ := Category.comp_id σ
      rw [h1, show s.app (op S) (𝟙 S) = yonedaEquiv s from rfl, hy] at h0
      rw [h0]
      exact StacksBridge.isomPointwise_map_apply _ _
    obtain ⟨θj, hθj⟩ := (hlifts j).mpr hj
    let r : (StacksBridge.isomPointwise α ((schemeStackMap v).vcomp a)).obj
        (op (Limits.pullback (Limits.pullback.diagonal g) k)) :=
      ⟨j ≫ τ, θj ≪≫ eqToIso (hβ' j).symm⟩
    have hr : J.app _ r = s.app _ j := by
      rw [hyv j]
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (φ.app _).toFunctor.mapIso (θj ≪≫ eqToIso (hβ' j).symm) = _
      have hcast2 : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
          {A : D} {B B' : C} (i : A ≅ F.obj B) (e : B = B'),
          (i ≪≫ F.mapIso (eqToIso e)) ≪≫ F.mapIso (eqToIso e.symm) = i := by
        intro C D _ _ F A B B' i e
        subst e
        apply Iso.ext
        simp
      erw [Functor.mapIso_trans, hθj, ← hbeta j]
      exact hcast2 (φ.app _).toFunctor _ (hβ' j)
    let fst := yonedaEquiv.symm r
    have hcomm : fst ≫ J = yoneda.map j ≫ s := by
      apply yonedaEquiv.injective
      refine (yonedaEquiv_comp _ _).trans ?_
      rw [show yonedaEquiv fst = r from Equiv.apply_symm_apply _ _, hr]
      exact (congrArg (s.app _) (Category.id_comp j)).symm
    refine ⟨_, fst, j, ?_, inferInstance⟩
    refine IsPullback.of_forall_isPullback_app fun S' => ?_
    refine (Limits.Types.isPullback_iff _ _ _ _).mpr
      ⟨congrArg (fun η => η.app S') hcomm, ?_, ?_⟩
    · rintro x x' ⟨-, h⟩
      exact (cancel_mono j).mp h
    · rintro ⟨p, θ⟩ σ h
      change S'.unop ⟶ S at σ
      have h' := h.trans (hyv σ)
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h'
      subst h1
      have h3 := eq_of_heq h2
      change (φ.app (.mk (op S'.unop))).toFunctor.mapIso θ = _ at h3
      have hσ : σ ≫ w = σ ≫ (τ ≫ v) := by
        refine (hlifts σ).mp ⟨θ ≪≫ eqToIso (hβ' σ), ?_⟩
        erw [Functor.mapIso_trans, h3]
        exact hbeta σ
      obtain ⟨z, hz⟩ := hfac σ hσ
      refine ⟨z, hJinj S' ?_, hz⟩
      have h4 := congrArg (fun η : yoneda.obj (Limits.pullback (Limits.pullback.diagonal g) k) ⟶
        StacksBridge.isomPointwise (α.vcomp φ) (((schemeStackMap v).vcomp a).vcomp φ) =>
          η.app S' z) hcomm
      exact h4.trans ((congrArg (s.app S') hz).trans h.symm)
  have hJbase : J ≫ StacksBridge.isomPointwiseToBase _ _ =
      StacksBridge.isomPointwiseToBase _ _ := by
    apply NatTrans.ext
    funext S
    refine ConcreteCategory.ext_apply fun x => ?_
    change (StacksBridge.isomPointwiseToBase _ _).app S (J.app S x) = _
    rw [StacksBridge.isomPointwiseToBase_app, StacksBridge.isomPointwiseToBase_app]
    rfl
  have h1base : iso1.hom ≫ StacksBridge.isomPointwiseToBase _ _ = R₀.isomToBase := by
    apply NatTrans.ext
    funext S
    refine ConcreteCategory.ext_apply fun x => ?_
    obtain ⟨i, hi⟩ := h1 S x
    change (StacksBridge.isomPointwiseToBase _ _).app S (iso1.hom.app S x) = _
    rw [hi]
    exact StacksBridge.isomPointwiseToBase_app _ _ _ _
  have h2base : iso2.hom ≫ StacksBridge.isomPointwiseToBase _ _ = R'.isomToBase := by
    apply NatTrans.ext
    funext S
    refine ConcreteCategory.ext_apply fun x => ?_
    obtain ⟨i, hi⟩ := h2 S x
    change (StacksBridge.isomPointwiseToBase _ _).app S (iso2.hom.app S x) = _
    rw [hi]
    exact StacksBridge.isomPointwiseToBase_app _ _ _ _
  have : (MorphismProperty.presheaf @IsClosedImmersion :
      MorphismProperty SchemePresheaf.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  refine ⟨iso1.hom ≫ J ≫ iso2.inv, ?_, ?_⟩
  · exact (MorphismProperty.cancel_left_of_respectsIso _ iso1.hom _).mpr
      ((MorphismProperty.cancel_right_of_respectsIso _ J iso2.inv).mpr hJ)
  · rw [Category.assoc, Category.assoc, ← h2base, Iso.inv_hom_id_assoc, hJbase, h1base]

end HodgeAtoms.Stack
