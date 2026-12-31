module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- A map of stacks out of `F` that is given by a scalar family on the total category has values at
sections of `F` given by that family, naturally and compatibly with restriction. -/
theorem exists_sectionComparison_of_scalarFamily
    (F G : SchPseudofunctor.{0}) (α σ : F ⟶ G)
    (sec : ∀ (T : Scheme.{0}), Γ(T, ⊤) → G.obj ⟨op T⟩ ⥤ F.obj ⟨op T⟩)
    (rs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)),
      (G.map f.op.toLoc).toFunctor ⋙ sec R (f.appTop s) ⟶
        sec T s ⋙ (F.map f.op.toLoc).toFunctor)
    (c : ∀ d : F.CoGrothendieck, Γ(d.base, ⊤))
    (m : ∀ z : G.CoGrothendieck, Γ(z.base, ⊤) → G.obj ⟨op z.base⟩)
    (M : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : G.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
    (mF : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z z' : G.obj ⟨op T⟩), (z ⟶ z') →
      (m ⟨T, z⟩ s ⟶ m ⟨T, z'⟩ s))
    (mFs : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z')
      (hs : ((ι G T).map f).base.appTop s = s),
      (ι G T).map (mF T s z z' f) = M ((ι G T).map f) s s hs)
    (mres : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)), f.appTop s = s' →
      ∀ z : G.obj ⟨op T⟩, m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ s' ⟶
        (G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ s))
    (mress : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)) (e : f.appTop s = s')
      (z : G.obj ⟨op T⟩),
      (ι G R).map (mres f s s' e z) ≫ cartesianLift (m ⟨T, z⟩ s) f =
        M (cartesianLift z f) s s' e)
    (η : ∀ d : F.CoGrothendieck, (α.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
      m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).obj d) (c d))
    (ηnat : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d)
      (hk : ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map k).base.appTop (c d) = c d'),
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k ≫ (ι G d.base).map (η d).hom =
        (ι G d'.base).map (η d').hom ≫
          M ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map k) (c d) (c d') hk)
    (hobj : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (σ.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) = z)
    (hc : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩), c ⟨T, (sec T s).obj z⟩ = s)
    (hmap : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
      (σ.app ⟨op T⟩).toFunctor.map ((sec T s).map f) =
        eqToHom (hobj T s z) ≫ f ≫ eqToHom (hobj T s z').symm)
    (hrs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (σ.app ⟨op R⟩).toFunctor.map ((rs f s).app z) ≫
          (σ.naturality f.op.toLoc).hom.toNatTrans.app ((sec T s).obj z) =
        eqToHom (hobj R (f.appTop s) ((G.map f.op.toLoc).toFunctor.obj z)) ≫
          (G.map f.op.toLoc).toFunctor.map (eqToHom (hobj T s z).symm)) :
    ∃ θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        (α.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) ≅ m ⟨T, z⟩ s,
      (∀ T s z, ∃ e, (θ T s z).hom = (η ⟨T, (sec T s).obj z⟩).hom ≫ eqToHom e) ∧
      (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
        (α.app ⟨op T⟩).toFunctor.map ((sec T s).map f) ≫ (θ T s z').hom =
          (θ T s z).hom ≫ mF T s z z' f) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        ((α.app ⟨op R⟩).toFunctor.map ((rs f s).app z) ≫
            (α.naturality f.op.toLoc).hom.toNatTrans.app ((sec T s).obj z)) ≫
            (G.map f.op.toLoc).toFunctor.map (θ T s z).hom =
          (θ R (f.appTop s) ((G.map f.op.toLoc).toFunctor.obj z)).hom ≫
            mres f s (f.appTop s) rfl z) := by
  have hfaith : ∀ (T : Scheme.{0}) {a b : G.obj ⟨op T⟩} (p q : a ⟶ b),
      (ι G T).map p = (ι G T).map q → p = q := by
    intro T a b p q e
    have e' := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
    have e'' := congrArg (· ≫ (G.mapId ⟨op T⟩).hom.toNatTrans.app b) e'
    simpa using e''
  have hinj : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {a : G.obj ⟨op R⟩} {b : G.obj ⟨op T⟩}
      (p q : a ⟶ (G.map f.op.toLoc).toFunctor.obj b),
      (ι G R).map p ≫ cartesianLift b f = (ι G R).map q ≫ cartesianLift b f → p = q := by
    intro R T f a b p q e
    rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at e
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  have mT : ∀ (T : Scheme.{0}) {a b : G.obj ⟨op T⟩} {s t : Γ(T, ⊤)}, a = b → s = t →
      m ⟨T, a⟩ s = m ⟨T, b⟩ t := by
    intro T a b s t h1 h2
    subst h1 h2
    rfl
  -- transport of the family along equal names, for arrows of a fibre
  have trF : ∀ (T : Scheme.{0}) {a a' b b' : G.obj ⟨op T⟩} (ha : a = a') (hb : b = b')
      (g : a' ⟶ b') {s s1 s2 : Γ(T, ⊤)} (h1 : s1 = s) (h2 : s2 = s)
      (k : (⟨T, a⟩ : G.CoGrothendieck) ⟶ ⟨T, b⟩)
      (_ : k = (ι G T).map (eqToHom ha ≫ g ≫ eqToHom hb.symm))
      (p : k.base.appTop s2 = s1) (q : ((ι G T).map g).base.appTop s = s),
      M k s2 s1 p ≫ (ι G T).map (eqToHom (mT T hb h2)) =
        (ι G T).map (eqToHom (mT T ha h1)) ≫ M ((ι G T).map g) s s q := by
    intro T a a' b b' ha hb g s s1 s2 h1 h2 k hk p q
    subst ha hb h1 h2
    have hk' : k = (ι G T).map g := by
      refine hk.trans (congrArg (ι G T).map ?_)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    subst hk'
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- the same for cartesian lifts
  have trL : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {a : G.obj ⟨op R⟩} {b b' : G.obj ⟨op T⟩}
      (ha : a = (G.map f.op.toLoc).toFunctor.obj b') (hb : b = b') {s s2 : Γ(T, ⊤)}
      {s1 : Γ(R, ⊤)} (h1 : s1 = f.appTop s) (h2 : s2 = s)
      (k : (⟨R, a⟩ : G.CoGrothendieck) ⟶ ⟨T, b⟩)
      (_ : k = (ι G R).map (eqToHom ha ≫ (G.map f.op.toLoc).toFunctor.map (eqToHom hb.symm)) ≫
        cartesianLift b f)
      (p : k.base.appTop s2 = s1),
      M k s2 s1 p ≫ (ι G T).map (eqToHom (mT T hb h2)) =
        (ι G R).map (eqToHom (mT R ha h1)) ≫ M (cartesianLift b' f) s (f.appTop s) rfl := by
    intro R T f a b b' ha hb s s2 s1 h1 h2 k hk p
    subst ha hb h1 h2
    have hk' : k = cartesianLift b f := by
      refine hk.trans ((congrArg (fun q => q ≫ _) ?_).trans (Category.id_comp _))
      rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      exact CategoryTheory.Functor.map_id _ _
    subst hk'
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (α.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) ≅ m ⟨T, z⟩ s := fun T s z =>
    η ⟨T, (sec T s).obj z⟩ ≪≫ eqToIso (mT T (hobj T s z) (hc T s z))
  have θmap : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (ι G T).map (θ T s z).hom = (ι G T).map (η ⟨T, (sec T s).obj z⟩).hom ≫
        (ι G T).map (eqToHom (mT T (hobj T s z) (hc T s z))) := fun T s z =>
    CategoryTheory.Functor.map_comp _ _ _
  refine ⟨θ, fun T s z => ⟨mT T (hobj T s z) (hc T s z), rfl⟩, ?_, ?_⟩
  · intro T s z z' f
    apply hfaith
    let g := (sec T s).map f
    have e1 : (CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map ((ι F T).map g) =
        (ι G T).map (eqToHom (hobj T s z) ≫ f ≫ eqToHom (hobj T s z').symm) :=
      (coGrothendieckMap_map_ι σ T g).trans (congrArg (ι G T).map (hmap T s f))
    have hk : ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map ((ι F T).map g)).base.appTop
        (c ⟨T, (sec T s).obj z'⟩) = c ⟨T, (sec T s).obj z⟩ :=
      (hc T s z').trans (hc T s z).symm
    have e2 := ηnat ((ι F T).map g) hk
    rw [coGrothendieckMap_map_ι α] at e2
    have hq : ((ι G T).map f).base.appTop s = s := rfl
    have t := trF T (hobj T s z) (hobj T s z') f (hc T s z) (hc T s z') _ e1 hk hq
    refine (CategoryTheory.Functor.map_comp _ _ _).trans
      (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    refine (congrArg (fun q => _ ≫ q) (θmap T s z')).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun q => q ≫ _) e2).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fun q => _ ≫ q) t).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg₂ (fun p q => p ≫ q) (θmap T s z).symm (mFs T s f hq).symm
  · intro R T f s z
    apply hinj f
    let y := (sec T s).obj z
    let κ := (ι F R).map ((rs f s).app z) ≫ cartesianLift y f
    have lift : ∀ (β : F ⟶ G),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map κ =
          (ι G R).map ((β.app ⟨op R⟩).toFunctor.map ((rs f s).app z) ≫
            (β.naturality f.op.toLoc).hom.toNatTrans.app y) ≫
            cartesianLift ((β.app ⟨op T⟩).toFunctor.obj y) f := by
      intro β
      have a : (CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map (cartesianLift y f) =
          (ι G R).map ((β.naturality f.op.toLoc).hom.toNatTrans.app y) ≫
            cartesianLift ((β.app ⟨op T⟩).toFunctor.obj y) f := by
        refine Eq.trans ?_ (ι_map_comp_cartesianLift (G := G) f _).symm
        fapply Pseudofunctor.CoGrothendieck.Hom.ext
        · rfl
        · change (β.app ⟨op R⟩).toFunctor.map (𝟙 _) ≫
              (β.naturality f.op.toLoc).hom.toNatTrans.app y =
            (β.naturality f.op.toLoc).hom.toNatTrans.app y ≫ 𝟙 _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      refine ((CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map_comp _ _).trans ?_
      refine (congrArg₂ (fun p q => p ≫ q) (coGrothendieckMap_map_ι β R _) a).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    have e1 : (CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map κ =
        (ι G R).map (eqToHom (hobj R (f.appTop s) ((G.map f.op.toLoc).toFunctor.obj z)) ≫
          (G.map f.op.toLoc).toFunctor.map (eqToHom (hobj T s z).symm)) ≫
          cartesianLift ((σ.app ⟨op T⟩).toFunctor.obj y) f :=
      (lift σ).trans (congrArg (fun q => (ι G R).map q ≫ _) (hrs f s z))
    have hk : ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map κ).base.appTop
        (c ⟨T, y⟩) = c ⟨R, (sec R (f.appTop s)).obj ((G.map f.op.toLoc).toFunctor.obj z)⟩ := by
      have b : ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map κ).base = f := by
        rw [e1]
        exact Category.id_comp f
      exact (congrArg (fun q : R ⟶ T => q.appTop (c ⟨T, y⟩)) b).trans
        ((congrArg f.appTop (hc T s z)).trans (hc _ _ _).symm)
    have e2 := ηnat κ hk
    rw [lift α] at e2
    have t := trL f (hobj R (f.appTop s) ((G.map f.op.toLoc).toFunctor.obj z)) (hobj T s z)
      (hc R (f.appTop s) _) (hc T s z) _ e1 hk
    let A0 := (α.app ⟨op R⟩).toFunctor.map ((rs f s).app z) ≫
      (α.naturality f.op.toLoc).hom.toNatTrans.app y
    have L : (ι G R).map (A0 ≫ (G.map f.op.toLoc).toFunctor.map (θ T s z).hom) ≫
          cartesianLift (m ⟨T, z⟩ s) f =
        ((ι G R).map A0 ≫ cartesianLift ((α.app ⟨op T⟩).toFunctor.obj y) f) ≫
          (ι G T).map (θ T s z).hom := by
      have a : cartesianLift ((α.app ⟨op T⟩).toFunctor.obj y) f ≫ (ι G T).map (θ T s z).hom =
          (ι G R).map ((G.map f.op.toLoc).toFunctor.map (θ T s z).hom) ≫
            cartesianLift (m ⟨T, z⟩ s) f := cartesianLift_comp_ι_map (G := G) f _
      refine (congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _)).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (fun q => _ ≫ q) a.symm
    refine L.trans ?_
    refine (congrArg (fun q => _ ≫ q) (θmap T s z)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun q => q ≫ _) e2).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fun q => _ ≫ q) t).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp (ι G R) _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg₂ (fun p q => p ≫ q) (θmap R (f.appTop s) _).symm (mress f s _ rfl z).symm

end HodgeAtoms.Stack
