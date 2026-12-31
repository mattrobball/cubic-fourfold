module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs

/-!
# The marked-curve stack reindexed by a permutation

`markedCurveStack n` is `Pseudofunctor.shrinkHoms` of `markedCurveFamilies n`. For a permutation
`σ` of the `n` markings, `markedCurveFamiliesReindex n σ` renumbers the markings and keeps the
curve; transporting it through the `ShrinkHoms` equivalence of the fibres, exactly as
`markedCurveStack` itself is transported, gives the strong self-transformation
`markedCurveStackReindex n σ` of `markedCurveStack n`.

The transport is carried out for an arbitrary strong self-transformation `t` of an arbitrary
pseudofunctor `F` with locally small fibres (`shrinkTransport`); the proofs only ever see `t` as an
opaque variable, so they never need to unfold `markedCurveFamiliesReindex`.
`markedCurveStackReindex n σ` is the specialization `F := markedCurveFamilies n`,
`t := markedCurveFamiliesReindex n σ`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u v u₁

variable {F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v, u₁}} [∀ d, LocallySmall.{w} (F.obj d)]

/-- The transport of a strong self-transformation `t` of a pseudofunctor `F` with locally small
fibres to `Pseudofunctor.shrinkHoms F`, exactly as `Pseudofunctor.shrinkHoms F` is built from
`F`: on each object the component is `t.app T` conjugated by the `ShrinkHoms` equivalence of the
fibre. -/
noncomputable abbrev shrinkTransport (t : F ⟶ F) :
    Pseudofunctor.shrinkHoms.{w} F ⟶ Pseudofunctor.shrinkHoms.{w} F := by
  classical
  let appFun : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ShrinkHoms.{u₁} (F.obj T) ⥤ ShrinkHoms.{u₁} (F.obj T) := fun T =>
    ShrinkHoms.inverse (F.obj T) ⋙ (t.app T).toFunctor ⋙ ShrinkHoms.functor (F.obj T)
  have happFun_obj : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : ShrinkHoms.{u₁} (F.obj T)),
      (appFun T).obj x =
        (ShrinkHoms.functor (F.obj T)).obj ((t.app T).toFunctor.obj
          ((ShrinkHoms.inverse (F.obj T)).obj x)) := by
    intro T x
    rfl
  have happFun_map : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : ShrinkHoms.{u₁} (F.obj T)}
      (f : x ⟶ y),
      (appFun T).map f =
        (ShrinkHoms.functor (F.obj T)).map ((t.app T).toFunctor.map
          ((ShrinkHoms.inverse (F.obj T)).map f)) := by
    intro T x y f
    rfl
  have hShrinkMap : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
      ((Pseudofunctor.shrinkHoms.{w} F).map f).toFunctor =
        ShrinkHoms.inverse (F.obj a) ⋙ (F.map f).toFunctor ⋙
          ShrinkHoms.functor (F.obj b) := by
    intro a b f
    rfl
  have hShrinkMap₂ : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g),
      (Pseudofunctor.shrinkHoms.{w} F).map₂ η =
        NatTrans.toCatHom₂ (Functor.whiskerLeft (ShrinkHoms.inverse (F.obj a))
          (Functor.whiskerRight (F.map₂ η).toNatTrans (ShrinkHoms.functor (F.obj b)))) := by
    intro a b f g η
    rfl
  have hShrink_map₂ : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} {f g : a ⟶ b}
      (η : f ⟶ g) (X : ShrinkHoms.{u₁} (F.obj a)),
      ((Pseudofunctor.shrinkHoms.{w} F).map₂ η).toNatTrans.app X =
        (ShrinkHoms.functor (F.obj b)).map
          ((F.map₂ η).toNatTrans.app ((ShrinkHoms.inverse (F.obj a)).obj X)) := by
    intro a b f g η X
    rfl
  have hShrink_mapId : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (X : ShrinkHoms.{u₁} (F.obj a)),
      ((Pseudofunctor.shrinkHoms.{w} F).mapId a).hom.toNatTrans.app X =
        (ShrinkHoms.functor (F.obj a)).map
          ((F.mapId a).hom.toNatTrans.app ((ShrinkHoms.inverse (F.obj a)).obj X)) := by
    intro a X
    rfl
  have hShrink_mapComp : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
      (X : ShrinkHoms.{u₁} (F.obj a)),
      ((Pseudofunctor.shrinkHoms.{w} F).mapComp f g).hom.toNatTrans.app X =
        (ShrinkHoms.functor (F.obj c)).map
          ((F.mapComp f g).hom.toNatTrans.app ((ShrinkHoms.inverse (F.obj a)).obj X)) := by
    intro a b c f g X
    rfl
  let natIso : ∀ {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T'),
      (Pseudofunctor.shrinkHoms.{w} F).map f ≫ (appFun T').toCatHom ≅
        (appFun T).toCatHom ≫ (Pseudofunctor.shrinkHoms.{w} F).map f := by
    intro T T' f
    let e0 := Cat.Hom.toNatIso (t.naturality f)
    let eL := Functor.isoWhiskerLeft (ShrinkHoms.inverse (F.obj T)) e0
    let eL' := Functor.isoWhiskerRight eL (ShrinkHoms.functor (F.obj T'))
    let c1 := (ShrinkHoms.equivalence (F.obj T')).unitIso.symm
    let e1 := Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (ShrinkHoms.inverse (F.obj T) ⋙ (F.map f).toFunctor)
        (Functor.isoWhiskerRight c1 (t.app T').toFunctor))
      (ShrinkHoms.functor (F.obj T'))
    let P := ShrinkHoms.inverse (F.obj T) ⋙ (t.app T).toFunctor
    let H : F.obj T ⥤ ShrinkHoms.{u₁} (F.obj T') :=
      (F.map f).toFunctor ⋙ ShrinkHoms.functor (F.obj T')
    let eUnit := (ShrinkHoms.equivalence (F.obj T)).unitIso
    let eR := Functor.isoWhiskerLeft P (Functor.isoWhiskerRight eUnit H)
    exact Cat.Hom.isoMk ((e1.trans eL').trans eR)
  set_option backward.isDefEq.respectTransparency false in
  have hnatIso_comp : ∀ {T T'} (f : T ⟶ T') (x : ShrinkHoms.{u₁} (F.obj T)),
      (natIso f).hom.toNatTrans.app x =
        (ShrinkHoms.functor (F.obj T')).map
          ((Cat.Hom.toNatIso (t.naturality f)).hom.app x) := by
    intro T T' f x
    dsimp (config := { instances := true }) only [natIso]
    simp (config := { instances := true, maxSteps := 100000 }) only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      ShrinkHoms.equivalence_unitIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Iso.refl_hom, Iso.refl_inv, Iso.symm_hom,
      Functor.comp_map, CategoryTheory.Functor.map_id, Functor.map_comp,
      Functor.id_obj, Functor.id_map, Functor.comp_obj,
      ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj, ShrinkHoms.to_from,
      Category.id_comp, Category.comp_id]
    have h1 : (t.app T').toFunctor.map (𝟙 ((F.map f).toFunctor.obj
          ((ShrinkHoms.inverse ↑(F.obj T)).obj x))) =
        𝟙 ((t.app T').toFunctor.obj ((F.map f).toFunctor.obj
          ((ShrinkHoms.inverse ↑(F.obj T)).obj x))) :=
      CategoryTheory.Functor.map_id _ _
    rw [h1]
    have h2 : (ShrinkHoms.functor ↑(F.obj T')).map
          (𝟙 ((t.app T').toFunctor.obj ((F.map f).toFunctor.obj
            ((ShrinkHoms.inverse ↑(F.obj T)).obj x)))) =
        𝟙 ((ShrinkHoms.functor ↑(F.obj T')).obj ((t.app T').toFunctor.obj
          ((F.map f).toFunctor.obj ((ShrinkHoms.inverse ↑(F.obj T)).obj x)))) :=
      CategoryTheory.Functor.map_id _ _
    rw [h2]
    exact (congrArg (· ≫ 𝟙 _) (Category.id_comp _)).trans
      ((Category.comp_id _).trans rfl)
  have hnatIso_comp' : ∀ {T T'} (f : T ⟶ T') (x : ShrinkHoms.{u₁} (F.obj T)),
      (natIso f).hom.toNatTrans.app x =
        (ShrinkHoms.functor (F.obj T')).map ((t.naturality f).hom.toNatTrans.app x) := by
    intro T T' f x
    rw [hnatIso_comp f x, Cat.Hom.toNatIso_hom]
  refine
    { app := fun T => (appFun T).toCatHom
      naturality := fun f => natIso f
      naturality_naturality := ?_
      naturality_id := ?_
      naturality_comp := ?_ }
  · set_option backward.isDefEq.respectTransparency false in
    intro a b f g η
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (F.obj b)).map_injective
    have hα := congrArg (fun β => β.toNatTrans.app ((ShrinkHoms.inverse (F.obj a)).obj x))
      (t.naturality_naturality η)
    simp only [NatTrans.toCatHom₂_toNatTrans, hShrinkMap₂, hShrink_map₂,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Cat.Hom.comp_map,
      Functor.comp_map, Functor.map_comp, CategoryTheory.Functor.map_id, Functor.comp_obj,
      Cat.Hom.id_map, Cat.Hom₂.id_app, eqToHom_refl,
      hnatIso_comp', happFun_obj, happFun_map,
      ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj, ShrinkHoms.to_from, ShrinkHoms.from_to,
      shrinkHoms_inverse_map_functor_map, Category.id_comp, Category.comp_id]
    repeat rw [Cat.Hom₂.comp_app] at hα
    repeat rw [Cat.whiskerLeft_app] at hα
    repeat rw [Cat.whiskerRight_app] at hα
    repeat rw [ShrinkHoms.inverse_obj] at hα
    exact hα
  · set_option backward.isDefEq.respectTransparency false in
    intro a
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (F.obj a)).map_injective
    have hα := congrArg (fun β => β.toNatTrans.app ((ShrinkHoms.inverse (F.obj a)).obj x))
      (t.naturality_id a)
    simp (config := { instances := true }) only [NatTrans.toCatHom₂_toNatTrans, hShrink_mapId,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Cat.Hom.comp_map,
      Functor.comp_map, Functor.map_comp, CategoryTheory.Functor.map_id, Functor.comp_obj,
      Cat.Hom.id_map, Cat.Hom₂.id_app, eqToHom_refl,
      hnatIso_comp', happFun_obj, happFun_map,
      ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj, ShrinkHoms.to_from, ShrinkHoms.from_to,
      shrinkHoms_inverse_map_functor_map, Category.id_comp, Category.comp_id] at hα ⊢
    exact hα
  · set_option backward.isDefEq.respectTransparency false in
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    apply (ShrinkHoms.inverse (F.obj c)).map_injective
    have hα := congrArg (fun β => β.toNatTrans.app x) (t.naturality_comp f g)
    simp (config := { instances := true, maxSteps := 100000 }) only [NatTrans.toCatHom₂_toNatTrans, hShrink_mapComp,
      Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Cat.Hom.comp_map,
      Functor.comp_map, Functor.map_comp, CategoryTheory.Functor.map_id, Functor.comp_obj,
      Cat.Hom.id_map, Cat.Hom₂.id_app, eqToHom_refl,
      hnatIso_comp', happFun_obj, happFun_map,
      ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj, ShrinkHoms.to_from, ShrinkHoms.from_to,
      shrinkHoms_inverse_map_functor_map, Category.id_comp, Category.comp_id] at hα ⊢
    have hfm : ((Pseudofunctor.shrinkHoms.{w} F).map f).toFunctor.obj x =
        (ShrinkHoms.functor ↑(F.obj b)).obj
          ((F.map f).toFunctor.obj ((ShrinkHoms.inverse ↑(F.obj a)).obj x)) := rfl
    have hfa : ∀ (y : ↑(F.obj a)), (ShrinkHoms.functor ↑(F.obj a)).obj y = y := fun y => rfl
    have hfb : ∀ (y : ↑(F.obj b)), (ShrinkHoms.functor ↑(F.obj b)).obj y = y := fun y => rfl
    have hfc : ∀ (y : ↑(F.obj c)), (ShrinkHoms.functor ↑(F.obj c)).obj y = y := fun y => rfl
    have hia : ∀ (y : ShrinkHoms.{u₁} ↑(F.obj a)),
        (ShrinkHoms.inverse ↑(F.obj a)).obj y = y := fun y => rfl
    have hib : ∀ (y : ShrinkHoms.{u₁} ↑(F.obj b)),
        (ShrinkHoms.inverse ↑(F.obj b)).obj y = y := fun y => rfl
    have hic : ∀ (y : ShrinkHoms.{u₁} ↑(F.obj c)),
        (ShrinkHoms.inverse ↑(F.obj c)).obj y = y := fun y => rfl
    have hgm : ((Pseudofunctor.shrinkHoms.{w} F).map g).toFunctor.map
        ((ShrinkHoms.functor ↑(F.obj b)).map ((t.naturality f).hom.toNatTrans.app x)) =
        (ShrinkHoms.functor ↑(F.obj c)).map ((F.map g).toFunctor.map
          ((t.naturality f).hom.toNatTrans.app x)) := by
      have h2 : ((ShrinkHoms.inverse ↑(F.obj b) ⋙ (F.map g).toFunctor ⋙
              ShrinkHoms.functor ↑(F.obj c)).map
            ((ShrinkHoms.functor ↑(F.obj b)).map ((t.naturality f).hom.toNatTrans.app x))) =
          (ShrinkHoms.functor ↑(F.obj c)).map ((F.map g).toFunctor.map
            ((ShrinkHoms.inverse ↑(F.obj b)).map
              ((ShrinkHoms.functor ↑(F.obj b)).map ((t.naturality f).hom.toNatTrans.app x)))) := rfl
      have h3 := congrArg
        (fun m => (ShrinkHoms.functor ↑(F.obj c)).map ((F.map g).toFunctor.map m))
        (shrinkHoms_inverse_map_functor_map ((t.naturality f).hom.toNatTrans.app x))
      exact h2.trans h3
    rw [hgm]
    repeat rw [shrinkHoms_inverse_map_functor_map]
    exact hα

/-- The value of the component functor of `shrinkTransport t` on a morphism: it is the shrunk
image of the corresponding component of `t` on the underlying morphism. -/
theorem shrinkTransport_app_map (t : F ⟶ F)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (Pseudofunctor.shrinkHoms.{w} F).obj T} (f : x ⟶ y) :
    ((shrinkTransport t).app T).toFunctor.map f =
      (ShrinkHoms.functor (F.obj T)).map
        ((t.app T).toFunctor.map
          ((ShrinkHoms.inverse (F.obj T)).map f)) := by
  unfold shrinkTransport
  rfl

/-- The value of the component functor of `shrinkTransport t` on an object: it is the shrunk
image of the corresponding value of `t` on the underlying object. -/
theorem shrinkTransport_app_obj (t : F ⟶ F)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (Pseudofunctor.shrinkHoms.{w} F).obj T) :
    ((shrinkTransport t).app T).toFunctor.obj x =
      (ShrinkHoms.functor (F.obj T)).obj
        ((t.app T).toFunctor.obj
          ((ShrinkHoms.inverse (F.obj T)).obj x)) := by
  unfold shrinkTransport
  rfl

/-- The component of the naturality isomorphism of `shrinkTransport t` is the shrunk
image of the corresponding component of the naturality isomorphism of `t`. -/
theorem shrinkTransport_naturality_hom_app (t : F ⟶ F)
    {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (x : (Pseudofunctor.shrinkHoms.{w} F).obj T) :
    ((shrinkTransport t).naturality f).hom.toNatTrans.app x =
      (ShrinkHoms.functor (F.obj T')).map
        ((Cat.Hom.toNatIso (t.naturality f)).hom.app x) := by
  unfold shrinkTransport
  dsimp
  simp (config := { instances := true, maxSteps := 100000 }) only [Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    ShrinkHoms.equivalence_unitIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    Iso.refl_hom, Iso.refl_inv, Iso.symm_hom,
    Functor.comp_map, CategoryTheory.Functor.map_id, Functor.map_comp,
    Functor.id_obj, Functor.id_map, Functor.comp_obj,
    ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj, ShrinkHoms.to_from,
    Category.id_comp, Category.comp_id]
  have h1 : (t.app T').toFunctor.map (𝟙 ((F.map f).toFunctor.obj
        ((ShrinkHoms.inverse ↑(F.obj T)).obj x))) =
      𝟙 ((t.app T').toFunctor.obj ((F.map f).toFunctor.obj
        ((ShrinkHoms.inverse ↑(F.obj T)).obj x))) := CategoryTheory.Functor.map_id _ _
  rw [h1]
  have h2 : (ShrinkHoms.functor ↑(F.obj T')).map
      (𝟙 ((t.app T').toFunctor.obj ((F.map f).toFunctor.obj
        ((ShrinkHoms.inverse ↑(F.obj T)).obj x)))) =
      𝟙 ((ShrinkHoms.functor ↑(F.obj T')).obj ((t.app T').toFunctor.obj
        ((F.map f).toFunctor.obj ((ShrinkHoms.inverse ↑(F.obj T)).obj x)))) :=
    CategoryTheory.Functor.map_id _ _
  rw [h2]
  exact (Category.id_comp (f := (ShrinkHoms.functor ↑(F.obj T')).map
    ((Cat.Hom.toNatIso (t.naturality f)).hom.app ((ShrinkHoms.inverse ↑(F.obj T)).obj x)))).trans rfl

section MarkedCurveStack

universe u'

/-- The strong self-transformation of `markedCurveStack n` given by renumbering the markings by
`σ` and keeping the curve: `markedCurveFamiliesReindex n σ` transported through the `ShrinkHoms`
equivalence of the fibres, exactly as `markedCurveStack n` is built from `markedCurveFamilies n`. -/
noncomputable abbrev markedCurveStackReindex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    markedCurveStack.{u'} n ⟶ markedCurveStack.{u'} n :=
  shrinkTransport (markedCurveFamiliesReindex n σ)

/-- The value of the component functor of `markedCurveStackReindex` on a morphism: it is the
shrunk image of the corresponding component of `markedCurveFamiliesReindex` on the underlying
morphism. -/
theorem markedCurveStackReindex_app_map (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : LocallyDiscrete Scheme.{u'}ᵒᵖ)
    {x y : (markedCurveStack.{u'} n).obj T} (f : x ⟶ y) :
    ((markedCurveStackReindex n σ).app T).toFunctor.map f =
      (ShrinkHoms.functor ((markedCurveFamilies.{u'} n).obj T)).map
        (((markedCurveFamiliesReindex n σ).app T).toFunctor.map
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u'} n).obj T)).map f)) := by
  exact shrinkTransport_app_map (markedCurveFamiliesReindex n σ) T f

/-- The value of the component functor of `markedCurveStackReindex` on an object: it is the
shrunk image of the corresponding value of `markedCurveFamiliesReindex` on the underlying
object. -/
theorem markedCurveStackReindex_app_obj (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : LocallyDiscrete Scheme.{u'}ᵒᵖ)
    (x : (markedCurveStack.{u'} n).obj T) :
    ((markedCurveStackReindex n σ).app T).toFunctor.obj x =
      (ShrinkHoms.functor ((markedCurveFamilies.{u'} n).obj T)).obj
        (((markedCurveFamiliesReindex n σ).app T).toFunctor.obj
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u'} n).obj T)).obj x)) := by
  exact shrinkTransport_app_obj (markedCurveFamiliesReindex n σ) T x

/-- The component of the naturality isomorphism of `markedCurveStackReindex` is the shrunk
image of the corresponding component of the naturality isomorphism of `markedCurveFamiliesReindex`. -/
theorem markedCurveStackReindex_naturality_hom_app (n : ℕ) (σ : Equiv.Perm (Fin n)) {T T' : LocallyDiscrete Scheme.{u'}ᵒᵖ}
    (f : T ⟶ T') (x : (markedCurveStack.{u'} n).obj T) :
    ((markedCurveStackReindex n σ).naturality f).hom.toNatTrans.app x =
      (ShrinkHoms.functor ((markedCurveFamilies.{u'} n).obj T')).map
        ((Cat.Hom.toNatIso ((markedCurveFamiliesReindex n σ).naturality f)).hom.app x) := by
  exact shrinkTransport_naturality_hom_app (markedCurveFamiliesReindex n σ) f x

end MarkedCurveStack

end HodgeAtoms.Stack
