module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_classification

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack.StacksBridge
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {G : SchPseudofunctor.{u}}

private theorem precomp_naturality_hom {N P : Scheme.{u}} (g : P ⟶ N)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G)
    {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z') (x : (schemeStack P).toSchPseudofunctor.obj ⟨Z⟩)
    (h : ((ofPresheafHom (yoneda.map g)).app ⟨Z'⟩).toFunctor.obj
        (((schemeStack P).toSchPseudofunctor.map w.toLoc).toFunctor.obj x) ⟶
      ((schemeStack N).toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj x)) :
    ((ofPresheafHom (yoneda.map g) ≫ f :
        (schemeStack P).toSchPseudofunctor ⟶ G).naturality w.toLoc).hom.toNatTrans.app x =
      (f.app ⟨Z'⟩).toFunctor.map h ≫ (f.naturality w.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj x) := by
  have hd : h = ((ofPresheafHom (yoneda.map g)).naturality w.toLoc).hom.toNatTrans.app x :=
    Discrete.hom_eq
  subst hd
  change (𝟙 _ ≫ (f.app ⟨Z'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map g)).naturality w.toLoc).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (f.naturality w.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj x) ≫ 𝟙 _) = _
  simp only [Category.id_comp]
  exact congrArg (fun z => _ ≫ z) (Category.comp_id _)

private theorem eqToHom_comp_map {D C : Type*} [Category D] [Category C]
    [∀ x y : D, Subsingleton (x ⟶ y)] (F : D ⥤ C) {x x' y : D} (e : x = x') (k : x' ⟶ y)
    (k' : x ⟶ y) : eqToHom (congrArg F.obj e) ≫ F.map k = F.map k' := by
  subst e
  rw [eqToHom_refl, Category.id_comp, Subsingleton.elim k k']

private theorem appCompIso_precomp_hom {N P : Scheme.{u}} (g : P ⟶ N)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G)
    {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z') (r : Z.unop ⟶ P)
    (h : ((ofPresheafHom (yoneda.map g)).app ⟨Z'⟩).toFunctor.obj (mapObj (w.unop ≫ r)) ⟶
      ((schemeStack N).toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj (mapObj r))) :
    (appCompIso (ofPresheafHom (yoneda.map g) ≫ f :
        (schemeStack P).toSchPseudofunctor ⟶ G) w.unop r).hom =
      (f.app ⟨Z'⟩).toFunctor.map h ≫ (f.naturality w.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj (mapObj r)) := by
  have e0 := congrArg ((ofPresheafHom (yoneda.map g)).app ⟨Z'⟩).toFunctor.obj
    (schemeStack_map_toLoc_mapObj w r)
  have : ∀ x y : (schemeStack N).toSchPseudofunctor.obj ⟨Z'⟩, Subsingleton (x ⟶ y) :=
    (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj N) ⟨Z'⟩).subsingleton
  rw [appCompIso_hom]
  refine (congrArg (fun z => eqToHom _ ≫ z)
    (precomp_naturality_hom g f w (mapObj r) (eqToHom e0 ≫ h))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ _)
    (eqToHom_comp_map (f.app ⟨Z'⟩).toFunctor e0.symm (eqToHom e0 ≫ h) h))

private theorem appCompIso_precomp_inv {N P : Scheme.{u}} (g : P ⟶ N)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G)
    {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z') (r : Z.unop ⟶ P)
    (h : ((ofPresheafHom (yoneda.map g)).app ⟨Z'⟩).toFunctor.obj (mapObj (w.unop ≫ r)) ⟶
      ((schemeStack N).toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj (mapObj r))) :
    (appCompIso (ofPresheafHom (yoneda.map g) ≫ f :
        (schemeStack P).toSchPseudofunctor ⟶ G) w.unop r).inv ≫ (f.app ⟨Z'⟩).toFunctor.map h =
      (f.naturality w.toLoc).inv.toNatTrans.app
        (((ofPresheafHom (yoneda.map g)).app ⟨Z⟩).toFunctor.obj (mapObj r)) := by
  refine (Iso.inv_comp_eq _).2 ?_
  refine ((congrArg (fun z => z ≫ _) (appCompIso_precomp_hom g f w r h)).trans ?_).symm
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun z => (f.app ⟨Z'⟩).toFunctor.map h ≫ z)
    (((Cat.Hom.toNatIso (f.naturality w.toLoc)).app _).hom_inv_id)).trans (Category.comp_id _)

private theorem restrict_square {N T P : Scheme.{u}} (gN : P ⟶ N) (gT : P ⟶ T)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G) (t : (schemeStack T).toSchPseudofunctor ⟶ G)
    {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z') (r : Z.unop ⟶ P)
    (i : ((ofPresheafHom (yoneda.map gN) ≫ f :
        (schemeStack P).toSchPseudofunctor ⟶ G).app ⟨Z⟩).toFunctor.obj (mapObj r) ≅
      ((ofPresheafHom (yoneda.map gT) ≫ t :
        (schemeStack P).toSchPseudofunctor ⟶ G).app ⟨Z⟩).toFunctor.obj (mapObj r))
    (hN : ((ofPresheafHom (yoneda.map gN)).app ⟨Z'⟩).toFunctor.obj (mapObj (w.unop ≫ r)) ⟶
      ((schemeStack N).toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (((ofPresheafHom (yoneda.map gN)).app ⟨Z⟩).toFunctor.obj (mapObj r)))
    (hT : ((ofPresheafHom (yoneda.map gT)).app ⟨Z'⟩).toFunctor.obj (mapObj (w.unop ≫ r)) ⟶
      ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj
        (((ofPresheafHom (yoneda.map gT)).app ⟨Z⟩).toFunctor.obj (mapObj r))) :
    (f.app ⟨Z'⟩).toFunctor.map hN ≫ (f.naturality w.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map gN)).app ⟨Z⟩).toFunctor.obj (mapObj r)) ≫
      (G.map w.toLoc).toFunctor.map i.hom ≫ (t.naturality w.toLoc).inv.toNatTrans.app
        (((ofPresheafHom (yoneda.map gT)).app ⟨Z⟩).toFunctor.obj (mapObj r)) =
      (transpIso (α := ofPresheafHom (yoneda.map gN) ≫ f)
        (β := ofPresheafHom (yoneda.map gT) ≫ t) w.unop i).hom ≫
        (t.app ⟨Z'⟩).toFunctor.map hT := by
  have h₁ := appCompIso_precomp_hom gN f w r hN
  have h₂ := appCompIso_precomp_inv gT t w r hT
  refine Eq.trans ?_ (congrArg (fun z => z ≫ (t.app ⟨Z'⟩).toFunctor.map hT)
    (transpIso_hom w.unop i)).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (fun z => _ ≫ z) (Category.assoc _ _ _))).symm
  refine Eq.trans ?_ (congrArg₂ (fun z z' => z ≫ (G.map w.toLoc).toFunctor.map i.hom ≫ z')
    h₁ h₂).symm
  exact (Category.assoc _ _ _).symm

private theorem nonempty_iso_restrict {F F' : SchPseudofunctor.{u}} (f : F ⟶ G) (t : F' ⟶ G)
    {Z Z' : Scheme.{u}ᵒᵖ} (w : Z ⟶ Z')
    (x : CategoricalPullback (f.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor)
    (y : CategoricalPullback (f.app ⟨Z'⟩).toFunctor (t.app ⟨Z'⟩).toFunctor)
    (h₁ : y.fst ≅ (F.map w.toLoc).toFunctor.obj x.fst)
    (h₂ : y.snd ≅ (F'.map w.toLoc).toFunctor.obj x.snd)
    (hsq : (f.app ⟨Z'⟩).toFunctor.map h₁.hom ≫
        (f.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
        (G.map w.toLoc).toFunctor.map x.iso.hom ≫
        (t.naturality w.toLoc).inv.toNatTrans.app x.snd =
      y.iso.hom ≫ (t.app ⟨Z'⟩).toFunctor.map h₂.hom) :
    Nonempty (y ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj x) :=
  ⟨CategoricalPullback.mkIso h₁ h₂
    ((congrArg (fun z => (f.app ⟨Z'⟩).toFunctor.map h₁.hom ≫ z)
      (TauCeti.Stack.twoFiberProduct.mapIso_hom f t w x)).trans hsq)⟩

/-- Let `f : h_N ⟶ G` and `t : h_T ⟶ G`, and let `P` be a scheme over `N` and `T` through which
every pair of points of `N` and `T` with isomorphic images factors uniquely. Then the 2-fibre
product of `f` and `t` is the presheaf of isomorphisms over `P` between the two pullbacks. -/
theorem spaceRep_of_isomPointwise {N T P : Scheme.{u}} (gN : P ⟶ N) (gT : P ⟶ T)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G) (t : (schemeStack T).toSchPseudofunctor ⟶ G)
    (hmono : ∀ {Q : Scheme.{u}} (r r' : Q ⟶ P), r ≫ gN = r' ≫ gN → r ≫ gT = r' ≫ gT → r = r')
    (hlift : ∀ {Q : Scheme.{u}} (n : Q ⟶ N) (q : Q ⟶ T),
      Nonempty ((f.app ⟨op Q⟩).toFunctor.obj (mapObj n) ≅
        (t.app ⟨op Q⟩).toFunctor.obj (mapObj q)) → ∃ r : Q ⟶ P, r ≫ gN = n ∧ r ≫ gT = q)
    (hI : Spaces.IsAlgebraicSpace (isomPointwise (ofPresheafHom (yoneda.map gN) ≫ f)
      (ofPresheafHom (yoneda.map gT) ≫ t))) :
    ∃ (R : SpaceRep f t) (e : R.space ≅ isomPointwise (ofPresheafHom (yoneda.map gN) ≫ f)
        (ofPresheafHom (yoneda.map gT) ≫ t)),
      R.toBase = e.hom ≫ isomPointwiseToBase _ _ ≫ yoneda.map gT := by
  have hval : ∀ {A : Scheme.{u}} (g : P ⟶ A) {b : Scheme.{u}ᵒᵖ} (r : b.unop ⟶ P),
      ((ofPresheafHom (yoneda.map g)).app ⟨b⟩).toFunctor.obj (mapObj r) = mapObj (r ≫ g) := by
    intro A g b r
    rw [mapObj_eq, mapObj_eq]; rfl
  have hinj : ∀ {A : Scheme.{u}} {b : Scheme.{u}ᵒᵖ} {r r' : b.unop ⟶ A},
      Nonempty (mapObj r ⟶ mapObj r') → r = r' := by
    rintro A b r r' ⟨h⟩
    rw [mapObj_eq, mapObj_eq] at h
    exact Pseudofunctor.ofPresheaf.eq_of_hom h
  refine spaceRep_of_pointClassification f t _ hI (isomPointwiseToBase _ _ ≫ yoneda.map gT)
    (fun b x => ⟨((ofPresheafHom (yoneda.map gN)).app ⟨b⟩).toFunctor.obj (mapObj x.1),
      ((ofPresheafHom (yoneda.map gT)).app ⟨b⟩).toFunctor.obj (mapObj x.1), x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro b ⟨n', q', i⟩
    obtain ⟨n, rfl⟩ : ∃ n : b.unop ⟶ N, mapObj n = n' :=
      ⟨n'.down.as, by rw [mapObj_eq]; rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : b.unop ⟶ T, mapObj q = q' :=
      ⟨q'.down.as, by rw [mapObj_eq]; rfl⟩
    obtain ⟨r, rfl, rfl⟩ := hlift (Q := b.unop) n q ⟨i⟩
    revert i
    rw [← hval gN r, ← hval gT r]
    intro i
    exact ⟨⟨r, i⟩, ⟨Iso.refl _⟩⟩
  · rintro b ⟨r, i⟩ ⟨r', i'⟩ ⟨φ⟩
    obtain rfl : r = r' := by
      refine hmono (Q := b.unop) r r' (hinj ⟨?_⟩) (hinj ⟨?_⟩)
      · exact eqToHom (hval gN r).symm ≫ φ.fst ≫ eqToHom (hval gN r')
      · exact eqToHom (hval gT r).symm ≫ φ.snd ≫ eqToHom (hval gT r')
    have h₁ : φ.fst = 𝟙 _ := Discrete.hom_eq
    have h₂ : φ.snd = 𝟙 _ := Discrete.hom_eq
    have hw := φ.w
    rw [h₁, h₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hw
    exact congrArg _ (Iso.ext hw.symm)
  · rintro b ⟨r, i⟩
    exact ⟨fun φ ψ => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq⟩
  · rintro b b' v ⟨r, i⟩
    have hN : ((ofPresheafHom (yoneda.map gN)).app ⟨b'⟩).toFunctor.obj (mapObj (v.unop ≫ r)) =
        ((schemeStack N).toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (((ofPresheafHom (yoneda.map gN)).app ⟨b⟩).toFunctor.obj (mapObj r)) := by
      rw [mapObj_eq, mapObj_eq]
      exact ULift.ext (Discrete.ext (Category.assoc v.unop r gN))
    have hT : ((ofPresheafHom (yoneda.map gT)).app ⟨b'⟩).toFunctor.obj (mapObj (v.unop ≫ r)) =
        ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj
          (((ofPresheafHom (yoneda.map gT)).app ⟨b⟩).toFunctor.obj (mapObj r)) := by
      rw [mapObj_eq, mapObj_eq]
      exact ULift.ext (Discrete.ext (Category.assoc v.unop r gT))
    have hm := isomPointwise_map_apply (a := (ofPresheafHom (yoneda.map gN) ≫ f))
      (b := (ofPresheafHom (yoneda.map gT) ≫ t)) v ⟨r, i⟩
    have key := nonempty_iso_restrict f t v
      ⟨((ofPresheafHom (yoneda.map gN)).app ⟨b⟩).toFunctor.obj (mapObj r),
        ((ofPresheafHom (yoneda.map gT)).app ⟨b⟩).toFunctor.obj (mapObj r), i⟩
      ⟨((ofPresheafHom (yoneda.map gN)).app ⟨b'⟩).toFunctor.obj (mapObj (v.unop ≫ r)),
        ((ofPresheafHom (yoneda.map gT)).app ⟨b'⟩).toFunctor.obj (mapObj (v.unop ≫ r)),
        transpIso (α := ofPresheafHom (yoneda.map gN) ≫ f)
          (β := ofPresheafHom (yoneda.map gT) ≫ t) v.unop i⟩
      (eqToIso hN) (eqToIso hT) (restrict_square gN gT f t v r i (eqToHom hN) (eqToHom hT))
    exact hm ▸ key
  · rintro b ⟨r, i⟩
    refine (congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b)
      (hval gT r)).trans ?_
    rw [mapObj_eq]
    exact (congrArg (fun z : b.unop ⟶ P => z ≫ gT)
      (isomPointwiseToBase_app _ _ b ⟨r, i⟩)).symm

end HodgeAtoms.Stack
