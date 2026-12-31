module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- Two sections of a pullback of presheaves over a scheme are equal when
their first and second components agree. -/
theorem sheafHomGlue_section_ext {T S : Scheme.{u}} {F : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (φ : S ⟶ T) {W : Scheme.{u}}
    {s t : (pullback πF (yoneda.map φ)).obj (op W)}
    (h1 : (pullback.fst πF (yoneda.map φ)).app (op W) s =
      (pullback.fst πF (yoneda.map φ)).app (op W) t)
    (h2 : (pullback.snd πF (yoneda.map φ)).app (op W) s =
      (pullback.snd πF (yoneda.map φ)).app (op W) t) : s = t := by
  have h : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    apply pullback.hom_ext
    · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h1]
    · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h2]
  exact yonedaEquiv.symm.injective h

/-- A section of `pullback πF (yoneda.map φ)` over `V`, with prescribed first
component `F.map g.op x` and second component `h`. -/
theorem sheafHomGlue_sectionExists {T S W V : Scheme.{u}} {F : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (φ : S ⟶ T) (x : F.obj (op W)) (g : V ⟶ W) (h : V ⟶ S)
    (hh : g ≫ πF.app (op W) x = h ≫ φ) :
    ∃ s : (pullback πF (yoneda.map φ)).obj (op V),
      (pullback.fst πF (yoneda.map φ)).app (op V) s = F.map g.op x ∧
      (pullback.snd πF (yoneda.map φ)).app (op V) s = h := by
  have hliftproof : yonedaEquiv.symm (F.map g.op x) ≫ πF =
      yonedaEquiv.symm h ≫ yoneda.map φ := by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
    congr 1
    rw [NatTrans.naturality_apply]
    show g ≫ πF.app (op W) x = h ≫ φ
    exact hh
  refine ⟨(pullback.lift
    (yonedaEquiv.symm (F.map g.op x))
    (yonedaEquiv.symm h)
    hliftproof).app _ (𝟙 _), ?_, ?_⟩
  · have hh2 := congrFun (congrArg (fun φ' : yoneda.obj V ⟶ F =>
      ⇑(ConcreteCategory.hom (φ'.app (op V)))) (pullback.lift_fst _ _ hliftproof)) (𝟙 _)
    simp only [NatTrans.comp_app, CategoryTheory.hom_comp, Function.comp_apply] at hh2
    have hmap : (yonedaEquiv.symm (F.map g.op x)).app (op V) (𝟙 V) =
        F.map g.op x := by
      rw [yonedaEquiv_symm_app]
      show F.map (𝟙 _).op _ = _
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    exact hh2.trans hmap
  · have hh2 := congrFun (congrArg (fun φ' : yoneda.obj V ⟶ yoneda.obj S =>
      ⇑(ConcreteCategory.hom (φ'.app (op V)))) (pullback.lift_snd _ _ hliftproof)) (𝟙 _)
    simp only [NatTrans.comp_app, CategoryTheory.hom_comp, Function.comp_apply] at hh2
    have hmap : ((yonedaEquiv.symm h) : yoneda.obj V ⟶ yoneda.obj S).app (op V) (𝟙 V) =
        h := by
      rw [yonedaEquiv_symm_app]
      show (yoneda.obj S).map (𝟙 _).op _ = _
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    exact hh2.trans hmap

/-- The first component of the image of a section under the canonical lift
to a pullback is the first component of the section. -/
theorem sheafHomGlue_lift_fst_apply {T S V : Scheme.{u}} {F : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (q : V ⟶ T) (φ : S ⟶ T) (g : V ⟶ S) (hg : g ≫ φ = q)
    (s : (pullback πF (yoneda.map q)).obj (op V)) :
    (pullback.fst πF (yoneda.map φ)).app (op V)
        ((pullback.lift (pullback.fst πF (yoneda.map q))
          (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg])).app
            (op V) s) =
      (pullback.fst πF (yoneda.map q)).app (op V) s := by
  have hh := congrFun (congrArg (fun φ' : pullback πF (yoneda.map q) ⟶ F =>
    ⇑(ConcreteCategory.hom (φ'.app (op V))))
    (pullback.lift_fst (pullback.fst πF (yoneda.map q))
      (pullback.snd πF (yoneda.map q) ≫ yoneda.map g) (by
      rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]))) s
  simpa only [NatTrans.comp_app, CategoryTheory.hom_comp, Function.comp_apply] using hh

/-- The second component of the image of a section under the canonical lift,
when the section has second component the identity, is the given map. -/
theorem sheafHomGlue_lift_snd_apply_of_snd_eq_id {T S V : Scheme.{u}}
    {F : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (q : V ⟶ T) (φ : S ⟶ T) (g : V ⟶ S) (hg : g ≫ φ = q)
    (s : (pullback πF (yoneda.map q)).obj (op V))
    (hs : (pullback.snd πF (yoneda.map q)).app (op V) s = 𝟙 V) :
    (pullback.snd πF (yoneda.map φ)).app (op V)
        ((pullback.lift (pullback.fst πF (yoneda.map q))
          (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg])).app
            (op V) s) = g := by
  have hh := congrFun (congrArg (fun φ' : pullback πF (yoneda.map q) ⟶ yoneda.obj S =>
    ⇑(ConcreteCategory.hom (φ'.app (op V))))
    (pullback.lift_snd (pullback.fst πF (yoneda.map q))
      (pullback.snd πF (yoneda.map q) ≫ yoneda.map g) (by
      rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]))) s
  simp only [NatTrans.comp_app, CategoryTheory.hom_comp, Function.comp_apply, hs] at hh
  refine hh.trans ?_
  show (𝟙 V ≫ g) = g
  rw [Category.id_comp]

/-- A section whose components are prescribed is the image under the
canonical lift of a section over the identity. -/
theorem sheafHomGlue_section_eq_of_lift {T S V : Scheme.{u}} {F : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (φ : S ⟶ T) (q : V ⟶ T) (g : V ⟶ S) (hg : g ≫ φ = q)
    {a : F.obj (op V)}
    {s' : (pullback πF (yoneda.map φ)).obj (op V)}
    {s₀ : (pullback πF (yoneda.map q)).obj (op V)}
    (hs₀fst : (pullback.fst πF (yoneda.map q)).app (op V) s₀ = a)
    (hs₀snd : (pullback.snd πF (yoneda.map q)).app (op V) s₀ = 𝟙 V)
    (h'fst : (pullback.fst πF (yoneda.map φ)).app (op V) s' = a)
    (h'snd : (pullback.snd πF (yoneda.map φ)).app (op V) s' = g) :
    s' = ((pullback.lift (pullback.fst πF (yoneda.map q))
      (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
      (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg])).app
        (op V) s₀) := by
  apply sheafHomGlue_section_ext πF φ
  · calc (pullback.fst πF (yoneda.map φ)).app (op V) s' = a := h'fst
      _ = (pullback.fst πF (yoneda.map q)).app (op V) s₀ := hs₀fst.symm
      _ = (pullback.fst πF (yoneda.map φ)).app (op V)
          ((pullback.lift (pullback.fst πF (yoneda.map q))
            (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
            (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg])).app
              (op V) s₀) :=
          (sheafHomGlue_lift_fst_apply πF q φ g hg s₀).symm
  · calc (pullback.snd πF (yoneda.map φ)).app (op V) s' = g := h'snd
      _ = (pullback.snd πF (yoneda.map φ)).app (op V)
          ((pullback.lift (pullback.fst πF (yoneda.map q))
            (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
            (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg])).app
              (op V) s₀) :=
          (sheafHomGlue_lift_snd_apply_of_snd_eq_id πF q φ g hg s₀ hs₀snd).symm

/-- The restrictions of an element of a representable presheaf along a
family of maps to a fixed scheme are pullback compatible. -/
theorem sheafHomGlue_yoneda_pullbackCompatible {T W : Scheme.{u}} {ι : Type v}
    {S : ι → Scheme.{u}}
    (π : ∀ i, S i ⟶ W) (y : (yoneda.obj T).obj (op W)) :
    Presieve.Arrows.PullbackCompatible (yoneda.obj T) π
      (fun i => (yoneda.obj T).map (π i).op y) := by
  intro i j
  calc (yoneda.obj T).map (pullback.fst (π i) (π j)).op
        ((yoneda.obj T).map (π i).op y)
      = (pullback.fst (π i) (π j) ≫ π i) ≫ y :=
        (congrFun (congrArg (fun φ : (yoneda.obj T).obj (op W) ⟶
          (yoneda.obj T).obj (op (pullback (π i) (π j))) =>
          ⇑(ConcreteCategory.hom φ))
          (CategoryTheory.Functor.map_comp (yoneda.obj T) (π i).op
            (pullback.fst (π i) (π j)).op)) y).symm
    _ = (pullback.snd (π i) (π j) ≫ π j) ≫ y := by
        rw [pullback.condition]
    _ = (yoneda.obj T).map (pullback.snd (π i) (π j)).op
          ((yoneda.obj T).map (π j).op y) :=
        (congrFun (congrArg (fun φ : (yoneda.obj T).obj (op W) ⟶
          (yoneda.obj T).obj (op (pullback (π i) (π j))) =>
          ⇑(ConcreteCategory.hom φ))
          (CategoryTheory.Functor.map_comp (yoneda.obj T) (π j).op
            (pullback.snd (π i) (π j)).op)) y).symm

end HodgeAtoms
