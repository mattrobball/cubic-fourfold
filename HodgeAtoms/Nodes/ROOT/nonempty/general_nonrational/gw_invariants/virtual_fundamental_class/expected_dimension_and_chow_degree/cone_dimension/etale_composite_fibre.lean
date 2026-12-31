module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.composite_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.etale_map_dimension

/-! # Fibre dimension is unchanged by composing with an étale representable map -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `a : A ⟶ Y` be representable and `g : Y ⟶ Z` étale representable.  If the fibre of `a`
over a geometric point `y` of `Y` has dimension `n` at a point, then the fibre of `a ≫ g` over
`g y` has dimension `n` at the image point. -/
theorem hasSpaceDimensionAt_comp_etale_representable
    {A Y Z : StackInGroupoids.{0}}
    (a : A.toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (g : StackInGroupoids.Hom Y Z)
    {P : BaseHomProperty.{0}} (ha : IsRepresentableWith P a)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {K : Type} [Field K] [IsAlgClosed K]
    (y : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
      Y.toSchPseudofunctor)
    (Q : SpaceRep a y) (R : SpaceRep (a.vcomp g) (y.vcomp g))
    (d : CategoricalPullback (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    {n : ℕ} (h : HasSpaceDimensionAt Q.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), Q.pointOf d⟩) n) :
    HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      R.pointOf ⟨d.fst, d.snd, (g.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso d.iso⟩⟩)
      n := by
  classical
  have vhom : ∀ {F G H : SchPseudofunctor.{0}} (η : F.StrongTrans G) (θ : G.StrongTrans H)
      {W W' : Scheme.{0}ᵒᵖ} (u : W ⟶ W') (x : F.obj ⟨W⟩),
      (Cat.Hom.toNatIso ((η.vcomp θ).naturality u.toLoc)).hom.app x =
        (θ.app ⟨W'⟩).toFunctor.map ((Cat.Hom.toNatIso (η.naturality u.toLoc)).hom.app x) ≫
          (Cat.Hom.toNatIso (θ.naturality u.toLoc)).hom.app ((η.app ⟨W⟩).toFunctor.obj x) := by
    intro F G H η θ W W' u x
    change ((η.vcomp θ).naturality u.toLoc).hom.toNatTrans.app x =
      (θ.app ⟨W'⟩).toFunctor.map ((η.naturality u.toLoc).hom.toNatTrans.app x) ≫
        (θ.naturality u.toLoc).hom.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x)
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality,
      Oplax.StrongTrans.vcomp_naturality_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
      eqToHom_refl, Category.id_comp]
    rfl
  have vinv : ∀ {F G H : SchPseudofunctor.{0}} (η : F.StrongTrans G) (θ : G.StrongTrans H)
      {W W' : Scheme.{0}ᵒᵖ} (u : W ⟶ W') (x : F.obj ⟨W⟩),
      (Cat.Hom.toNatIso ((η.vcomp θ).naturality u.toLoc)).inv.app x =
        (Cat.Hom.toNatIso (θ.naturality u.toLoc)).inv.app ((η.app ⟨W⟩).toFunctor.obj x) ≫
          (θ.app ⟨W'⟩).toFunctor.map ((Cat.Hom.toNatIso (η.naturality u.toLoc)).inv.app x) := by
    intro F G H η θ W W' u x
    change ((η.vcomp θ).naturality u.toLoc).inv.toNatTrans.app x =
      (θ.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x) ≫
        (θ.app ⟨W'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x)
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality,
      Oplax.StrongTrans.vcomp_naturality_inv]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.associator_hom_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app]
    simp only [eqToHom_refl]
    exact (Category.id_comp _).trans ((congrArg _ (Category.id_comp _)).trans
      (congrArg _ (Category.comp_id _)))
  have htoBase : ∀ {F G : SchPseudofunctor.{0}} {f : F.StrongTrans G} {T : Scheme.{0}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (S : SpaceRep f t)
      (b : Scheme.{0}ᵒᵖ)
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      S.toBase.app b (S.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b c.snd := by
    intro F G f T t S b c
    rw [S.toBase_app]
    obtain ⟨e⟩ := S.objOf_pointOf_iso c
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
  -- the induced map on the fibres of the two fibre products
  let F : ∀ b : Scheme.{0}ᵒᵖ,
      CategoricalPullback (a.app ⟨b⟩).toFunctor (y.app ⟨b⟩).toFunctor →
      CategoricalPullback ((a.vcomp g).app ⟨b⟩).toFunctor ((y.vcomp g).app ⟨b⟩).toFunctor :=
    fun b c => ⟨c.fst, c.snd, (g.app ⟨b⟩).toFunctor.mapIso c.iso⟩
  have hFmap : ∀ (b : Scheme.{0}ᵒᵖ)
      (c c' : CategoricalPullback (a.app ⟨b⟩).toFunctor (y.app ⟨b⟩).toFunctor),
      Nonempty (c ≅ c') → Nonempty (F b c ≅ F b c') := by
    rintro b c c' ⟨e⟩
    refine ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso e)
      ((CategoricalPullback.π₂ _ _).mapIso e) ?_⟩
    change (g.app ⟨b⟩).toFunctor.map ((a.app ⟨b⟩).toFunctor.map e.hom.fst) ≫
        (g.app ⟨b⟩).toFunctor.map c'.iso.hom =
      (g.app ⟨b⟩).toFunctor.map c.iso.hom ≫
        (g.app ⟨b⟩).toFunctor.map ((y.app ⟨b⟩).toFunctor.map e.hom.snd)
    rw [← Functor.map_comp, ← Functor.map_comp, e.hom.w]
  have hFres : ∀ (b b' : Scheme.{0}ᵒᵖ) (v : b ⟶ b')
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (y.app ⟨b⟩).toFunctor),
      Nonempty (F b' ((TauCeti.Stack.twoFiberProduct.map.{1, 0} a y v).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{1, 0} (a.vcomp g) (y.vcomp g) v).obj (F b c)) := by
    intro b b' v c
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    have key : ((TauCeti.Stack.twoFiberProduct.map.{1, 0} (a.vcomp g) (y.vcomp g) v).obj
          (F b c)).iso.hom = (g.app ⟨b'⟩).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.map.{1, 0} a y v).obj c).iso.hom := by
      have nat := (Cat.Hom.toNatIso (g.naturality v.toLoc)).hom.naturality c.iso.hom
      simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] at nat
      change (Cat.Hom.toNatIso ((a.vcomp g).naturality v.toLoc)).hom.app c.fst ≫
          (Z.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((g.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
          (Cat.Hom.toNatIso ((y.vcomp g).naturality v.toLoc)).inv.app c.snd =
        (g.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (a.naturality v.toLoc)).hom.app c.fst ≫
          (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
          (Cat.Hom.toNatIso (y.naturality v.toLoc)).inv.app c.snd)
      rw [vhom, vinv, Functor.map_comp, Functor.map_comp]
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) nat.symm)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      exact Iso.hom_inv_id_app_assoc _ _ _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (key.trans (Category.comp_id _).symm)
  -- the map of representing spaces
  have hQ : ∀ (b b' : Scheme.{0}ᵒᵖ) (v : b ⟶ b') (x : Q.space.obj b),
      Nonempty (Q.objOf (Q.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{1, 0} a y v).obj (Q.objOf x)) := by
    intro b b' v x
    apply (Q.pointOf_eq_iff).1
    rw [Q.pointOf_restrict, Q.pointOf_objOf, Q.pointOf_objOf]
  let θ : Q.space ⟶ R.space :=
    { app := fun b => TypeCat.ofHom fun x => R.pointOf (F b (Q.objOf x))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro x
        change R.pointOf (F b' (Q.objOf (Q.space.map v x))) =
          R.space.map v (R.pointOf (F b (Q.objOf x)))
        rw [← R.pointOf_restrict]
        apply (R.pointOf_eq_iff).2
        obtain ⟨e₁⟩ := hFmap b' _ _ (hQ b b' v x)
        obtain ⟨e₂⟩ := hFres b b' v (Q.objOf x)
        exact ⟨e₁ ≪≫ e₂⟩ }
  have hθ : ∀ (b : Scheme.{0}ᵒᵖ) (x : Q.space.obj b),
      θ.app b x = R.pointOf (F b (Q.objOf x)) := fun _ _ => rfl
  -- the fibre of `g` over `g y`, étale over the point
  obtain ⟨E, hE⟩ := ((isRepresentableWith_iff _).1 hg).2.2 (Spec (CommRingCat.of K))
    (y.vcomp g)
  obtain ⟨θ₁, hθ₁, -⟩ := exists_compositeSpaceMap_of_representable a g (y.vcomp g) ha R E
  let κ : Scheme.{0}ᵒᵖ := op (Spec (CommRingCat.of K))
  let i : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨κ⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K))) κ).symm (𝟙 _)
  let c₀ : CategoricalPullback (g.app ⟨κ⟩).toFunctor ((y.vcomp g).app ⟨κ⟩).toFunctor :=
    ⟨(y.app ⟨κ⟩).toFunctor.obj i, i, Iso.refl _⟩
  let ε : E.space.obj κ := E.pointOf c₀
  let eY : yoneda.obj (Spec (CommRingCat.of K)) ⟶ E.space := yonedaEquiv.symm ε
  have heYapp : ∀ (b : Scheme.{0}ᵒᵖ) (s : b.unop ⟶ Spec (CommRingCat.of K)),
      eY.app b s = E.pointOf
        ((TauCeti.Stack.twoFiberProduct.map.{1, 0} g (y.vcomp g) s.op).obj c₀) := by
    intro b s
    rw [E.pointOf_restrict]
    rfl
  -- the restriction of the point of the fibre of `g`
  have hc₀ : ∀ (b : Scheme.{0}ᵒᵖ) (s : b.unop ⟶ Spec (CommRingCat.of K)),
      ((TauCeti.Stack.twoFiberProduct.map.{1, 0} g (y.vcomp g) s.op).obj c₀).iso.hom =
        (g.app ⟨b⟩).toFunctor.map ((Cat.Hom.toNatIso (y.naturality s.op.toLoc)).inv.app i) := by
    intro b s
    change (Cat.Hom.toNatIso (g.naturality s.op.toLoc)).hom.app ((y.app ⟨κ⟩).toFunctor.obj i) ≫
        (Z.toSchPseudofunctor.map s.op.toLoc).toFunctor.map (𝟙 _) ≫
        (Cat.Hom.toNatIso ((y.vcomp g).naturality s.op.toLoc)).inv.app i =
      (g.app ⟨b⟩).toFunctor.map ((Cat.Hom.toNatIso (y.naturality s.op.toLoc)).inv.app i)
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [vinv]
    exact Iso.hom_inv_id_app_assoc _ _ _
  have hsndmap : ∀ (b : Scheme.{0}ᵒᵖ) (s : b.unop ⟶ Spec (CommRingCat.of K)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K))) b
        (((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
          i) = s := by
    intro b s
    refine (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      (P := yoneda.obj (Spec (CommRingCat.of K))) s.op.toLoc _).trans ?_
    change s ≫ 𝟙 _ = s
    exact Category.comp_id s
  have hcomm : θ ≫ θ₁ = Q.toBase ≫ eY := by
    ext b x
    change θ₁.app b (θ.app b x) = eY.app b (Q.toBase.app b x)
    rw [hθ₁, hθ, heYapp]
    apply (E.pointOf_eq_iff).2
    obtain ⟨e⟩ := R.objOf_pointOf_iso (F b (Q.objOf x))
    refine ⟨(compFibreToBase a g (y.vcomp g) b).mapIso e ≪≫ ?_⟩
    have hσ : (Q.objOf x).snd =
        ((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map
          (Q.toBase.app b x).op.toLoc).toFunctor.obj i := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of K))) b).injective
      rw [hsndmap, Q.toBase_app]
    let σ := eqToIso hσ
    refine CategoricalPullback.mkIso ((Q.objOf x).iso ≪≫ (y.app ⟨b⟩).toFunctor.mapIso σ ≪≫
      (Cat.Hom.toNatIso (y.naturality (Q.toBase.app b x).op.toLoc)).app i) σ ?_
    rw [hc₀]
    change (g.app ⟨b⟩).toFunctor.map ((Q.objOf x).iso.hom ≫
          (y.app ⟨b⟩).toFunctor.map σ.hom ≫
          (Cat.Hom.toNatIso (y.naturality (Q.toBase.app b x).op.toLoc)).hom.app i) ≫
        (g.app ⟨b⟩).toFunctor.map
          ((Cat.Hom.toNatIso (y.naturality (Q.toBase.app b x).op.toLoc)).inv.app i) =
      (g.app ⟨b⟩).toFunctor.map (Q.objOf x).iso.hom ≫
        (g.app ⟨b⟩).toFunctor.map ((y.app ⟨b⟩).toFunctor.map σ.hom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  have hinj : ∀ (b : Scheme.{0}ᵒᵖ) (x x' : Q.space.obj b),
      θ.app b x = θ.app b x' → x = x' := by
    intro b x x' hx
    rw [hθ, hθ] at hx
    obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hx
    have hw : (Q.objOf x).iso.hom ≫ (y.app ⟨b⟩).toFunctor.map e.hom.snd =
        (a.app ⟨b⟩).toFunctor.map e.hom.fst ≫ (Q.objOf x').iso.hom := by
      apply faithful_of_representable hg
      have := e.hom.w
      change (g.app ⟨b⟩).toFunctor.map ((a.app ⟨b⟩).toFunctor.map e.hom.fst) ≫
          (g.app ⟨b⟩).toFunctor.map (Q.objOf x').iso.hom =
        (g.app ⟨b⟩).toFunctor.map (Q.objOf x).iso.hom ≫
          (g.app ⟨b⟩).toFunctor.map ((y.app ⟨b⟩).toFunctor.map e.hom.snd) at this
      rw [Functor.map_comp, Functor.map_comp, this]
    have e' : Q.objOf x ≅ Q.objOf x' :=
      CategoricalPullback.mkIso
        ((CategoricalPullback.π₁ ((a.vcomp g).app ⟨b⟩).toFunctor
          ((y.vcomp g).app ⟨b⟩).toFunctor).mapIso e)
        ((CategoricalPullback.π₂ ((a.vcomp g).app ⟨b⟩).toFunctor
          ((y.vcomp g).app ⟨b⟩).toFunctor).mapIso e) hw.symm
    have := (Q.pointOf_eq_iff).2 ⟨e'⟩
    rwa [Q.pointOf_objOf, Q.pointOf_objOf] at this
  have hsurj : ∀ (b : Scheme.{0}ᵒᵖ) (w : R.space.obj b) (s : b.unop ⟶ Spec (CommRingCat.of K)),
      θ₁.app b w = eY.app b s → ∃ x : Q.space.obj b, θ.app b x = w ∧ Q.toBase.app b x = s := by
    intro b w s hw
    rw [hθ₁, heYapp] at hw
    obtain ⟨f⟩ := (E.pointOf_eq_iff).1 hw
    let α : (a.app ⟨b⟩).toFunctor.obj (R.objOf w).fst ≅
        (y.app ⟨b⟩).toFunctor.obj (R.objOf w).snd :=
      (CategoricalPullback.π₁ _ _).mapIso f ≪≫
        ((Cat.Hom.toNatIso (y.naturality s.op.toLoc)).app i).symm ≪≫
        (y.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso f).symm
    have hα : (g.app ⟨b⟩).toFunctor.map α.hom = (R.objOf w).iso.hom := by
      have h1 := f.hom.w
      rw [hc₀] at h1
      change (g.app ⟨b⟩).toFunctor.map f.hom.fst ≫
          (g.app ⟨b⟩).toFunctor.map ((Cat.Hom.toNatIso (y.naturality s.op.toLoc)).inv.app i) =
        (R.objOf w).iso.hom ≫
          (g.app ⟨b⟩).toFunctor.map ((y.app ⟨b⟩).toFunctor.map f.hom.snd) at h1
      change (g.app ⟨b⟩).toFunctor.map (f.hom.fst ≫
        (Cat.Hom.toNatIso (y.naturality s.op.toLoc)).inv.app i ≫
        (y.app ⟨b⟩).toFunctor.map f.inv.snd) = (R.objOf w).iso.hom
      have h2 : f.hom.snd ≫ f.inv.snd = 𝟙 _ :=
        congrArg CategoricalPullback.Hom.snd f.hom_inv_id
      refine ((g.app ⟨b⟩).toFunctor.map_comp _ _).trans
        ((congrArg _ ((g.app ⟨b⟩).toFunctor.map_comp _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)))
      refine (Category.assoc _ _ _).trans
        ((congrArg _ (((g.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
          (congrArg _ (((y.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            (congrArg _ h2))))).trans ?_)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    let c : CategoricalPullback (a.app ⟨b⟩).toFunctor (y.app ⟨b⟩).toFunctor :=
      ⟨(R.objOf w).fst, (R.objOf w).snd, α⟩
    have hFc : F b c ≅ R.objOf w :=
      CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (g.app ⟨b⟩).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (𝟙 _)) ≫
            (R.objOf w).iso.hom =
          (g.app ⟨b⟩).toFunctor.map α.hom ≫
            (g.app ⟨b⟩).toFunctor.map ((y.app ⟨b⟩).toFunctor.map (𝟙 _))
        rw [hα, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    refine ⟨Q.pointOf c, ?_, ?_⟩
    · rw [hθ]
      obtain ⟨e₁⟩ := hFmap b _ _ (Q.objOf_pointOf_iso c)
      have := (R.pointOf_eq_iff).2 ⟨e₁ ≪≫ hFc⟩
      rwa [R.pointOf_objOf] at this
    · rw [htoBase]
      exact (Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj (Spec (CommRingCat.of K))) f.hom.snd).trans (hsndmap b s)
  have : (MorphismProperty.presheaf @Etale).IsStableUnderBaseChange := by
    unfold MorphismProperty.presheaf
    exact MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{0}) :=
    ⟨fun f g hf hg => by
      have : Etale f := hf
      have : Etale g := hg
      exact (inferInstance : Etale (f ≫ g))⟩
  have : (MorphismProperty.presheaf @Etale).IsStableUnderComposition := by
    unfold MorphismProperty.presheaf
    exact MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale)
  have hsq : IsPullback θ Q.toBase θ₁ eY := by
    refine IsPullback.of_forall_isPullback_app fun b => ?_
    rw [Types.isPullback_iff]
    refine ⟨congr_app hcomm b, fun x x' hx => hinj b x x' hx.1, fun w s hw => ?_⟩
    exact hsurj b w s hw
  -- the point of `E` is étale
  have heY : MorphismProperty.presheaf @Etale eY := by
    obtain ⟨π, hπ⟩ := hE
    obtain ⟨v₀, hv₀⟩ := algebraicallyClosedEtalePresentationPoint K π ε
    have hfac : yoneda.map v₀ ≫ π.a = eY := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      exact hv₀
    have hsec : v₀ ≫ yoneda.preimage (π.a ≫ E.toBase) = 𝟙 _ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hfac, CategoryTheory.Functor.map_id]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      change E.toBase.app κ ε = 𝟙 _
      rw [htoBase]
      simp [c₀, i]
    have hv₀et : Etale v₀ := by
      have : Etale (v₀ ≫ yoneda.preimage (π.a ≫ E.toBase)) := by rw [hsec]; infer_instance
      exact Etale.of_comp v₀ (yoneda.preimage (π.a ≫ E.toBase))
    rw [← hfac]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map (F := yoneda) hv₀et)
      π.isEtaleAtlas.etale
  have hθet : MorphismProperty.presheaf @Etale θ :=
    MorphismProperty.of_isPullback hsq.flip heY
  have := hasSpaceDimensionAt_of_etale_map_forward Q.isAlgebraicSpace R.isAlgebraicSpace hθet
    (K := K) (Q.pointOf d) h
  have hval : θ.app κ (Q.pointOf d) =
      R.pointOf ⟨d.fst, d.snd, (g.app ⟨κ⟩).toFunctor.mapIso d.iso⟩ := by
    rw [hθ]
    obtain ⟨e⟩ := hFmap κ _ _ (Q.objOf_pointOf_iso d)
    exact (R.pointOf_eq_iff).2 ⟨e⟩
  rw [hval] at this
  exact this

end HodgeAtoms.Stack
