module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.ChangeOfBigSiteAlgebraicStack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_liftBased_point_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_alpha
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_eRrep_extraction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import StacksFrontier.AlgebraicGeometry.Stacks.Algebraic.RepresentableBySpace.Characterization
import StacksFrontier.AlgebraicGeometry.Stacks.Algebraic.SectionBasedFunctor
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import StacksFrontier.CategoryTheory.FiberedCategory.Strictification
import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckStack
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

import Mathlib.CategoryTheory.CommSq
import StacksFrontier.AlgebraicGeometry.Spaces.Representability
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u uC vC uD vD w
universe uS vS uF vF

/-- The functor into the category of elements of a presheaf of types `F` over `C` induced by a
functor `p : D ⥤ C` and a natural family of points `x d` of `F` at `p.obj d`: it sends `d` to
the pair `(p.obj d, x d)` and a morphism `k` to the pair `(p.map k, proof from naturality)`. -/
private def presheafSectionFunctor {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d) :
    D ⥤ (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).obj :=
  (Stacks.AlgebraicGeometry.Stack.sectionBasedFunctor (CategoryTheory.BasedCategory.ofFunctor p) F x
    (fun k => (hx k).symm)).toFunctor

/-- On objects, `presheafSectionFunctor` at `d` is the pair `(p.obj d, x d)`. -/
private theorem presheafSectionFunctor_obj {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d) (d : D) :
    (presheafSectionFunctor p F x hx).obj d =
      Pseudofunctor.CoGrothendieck.mk (p.obj d) (Discrete.mk (x d)) := rfl

/-- The base component of `presheafSectionFunctor` on a morphism `k` is `p.map k`. -/
private theorem presheafSectionFunctor_map_base {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    {d d' : D} (k : d ⟶ d') :
    ((presheafSectionFunctor p F x hx).map k).base = p.map k := rfl

/-- `presheafSectionFunctor` is strictly over `C`: its composite with the projection of the
category of elements of `F` is `p`. -/
private theorem presheafSectionFunctor_comp_proj {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d) :
    presheafSectionFunctor p F x hx ⋙ (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p = p := by
  refine CategoryTheory.Functor.ext (fun d => rfl) (fun d d' k => ?_)
  simp only [CategoryTheory.Functor.comp_map]
  rw [show (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p.map
      ((presheafSectionFunctor p F x hx).map k) = p.map k from rfl]
  show p.map k = 𝟙 ((presheafSectionFunctor p F x hx ⋙
      (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p).obj d) ≫ p.map k ≫
    𝟙 ((presheafSectionFunctor p F x hx ⋙
      (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p).obj d')
  simp only [Category.id_comp]
  exact (Category.comp_id (p.map k)).symm

/-- If `p` is faithful, so is `presheafSectionFunctor`. -/
private theorem presheafSectionFunctor_faithful {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    [p.Faithful] :
    (presheafSectionFunctor p F x hx).Faithful := by
  constructor
  intro d d' k₁ k₂ h
  exact Functor.map_injective p (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)

/-- If every base morphism compatible with the points `x` lifts to `D`, then
`presheafSectionFunctor` is full. -/
private theorem presheafSectionFunctor_full {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    (hlift : ∀ {d d' : D} (u : p.obj d ⟶ p.obj d'),
      F.map u.op (x d') = x d → ∃ k : d ⟶ d', p.map k = u) :
    (presheafSectionFunctor p F x hx).Full := by
  constructor
  intro d d' φ
  obtain ⟨k, hk⟩ := hlift φ.base (φ.fiber.eq).symm
  refine ⟨k, ?_⟩
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · exact hk
  · exact Discrete.hom_eq

/-- Transport of the natural point family along a hom-lift: if `φ : d' ⟶ e` lies over
`u : p.obj d ⟶ p.obj e` and `h : p.obj d' = p.obj d`, then the point `x d'` transported to the
fibre over `p.obj d` along `h` equals `F` applied to `u.op` of the point `x e`, by naturality
of `x` along `φ` and the `IsHomLift.fac'` formula for `φ`. -/
private theorem point_transport_of_isHomLift {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    {d d' e : D} (u : p.obj d ⟶ p.obj e) (φ : d' ⟶ e) (hφ : p.IsHomLift u φ)
    (hd' : p.obj d' = p.obj d) :
    F.map ((eqToHom hd'.symm).op) (x d') = F.map u.op (x e) := by
  haveI := hφ
  have hfac : eqToHom hd'.symm ≫ p.map φ = u := by
    rw [IsHomLift.fac' p u φ]
    simp [Category.assoc]
  calc F.map ((eqToHom hd'.symm).op) (x d')
      = F.map ((eqToHom hd'.symm).op) (F.map (p.map φ).op (x e)) := by rw [← hx φ]
    _ = F.map ((p.map φ).op ≫ (eqToHom hd'.symm).op) (x e) := by
        rw [← Functor.map_comp_apply]
    _ = F.map ((eqToHom hd'.symm ≫ p.map φ).op) (x e) := by rw [op_comp]
    _ = F.map u.op (x e) := by rw [hfac]

/-- Lifting a compatible base morphism from a vertical lifting hypothesis: if `p` is fibred in
groupoids and objects over a common base with equal transported points are joined by a vertical
morphism, then a base morphism `u : p.obj d ⟶ p.obj e` sending `x e` to `x d` lifts to `D`:
take a cartesian lift of `u` to `e`, join `d` to its source vertically (naturality of `x` along
the lift gives the transported equality), and compose. -/
private theorem exists_lift_of_vertical {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p))
    (hvert : ∀ {a b : D} {c : C} (ha : p.obj a = c) (hb : p.obj b = c),
      F.map ((eqToHom ha.symm).op) (x a) = F.map ((eqToHom hb.symm).op) (x b) →
      ∃ k : a ⟶ b, p.IsHomLift (𝟙 c) k)
    {d e : D} (u : p.obj d ⟶ p.obj e) (hu : F.map u.op (x e) = x d) :
    ∃ k : d ⟶ e, p.map k = u := by
  obtain ⟨d', φ, hφ⟩ := hfib.exists_lift u e rfl
  haveI := hφ
  have hd' : p.obj d' = p.obj d := IsHomLift.domain_eq p u φ
  have ht := point_transport_of_isHomLift p F x hx u φ hφ hd'
  have hpoint : F.map ((eqToHom (rfl : p.obj d = p.obj d).symm).op) (x d) =
      F.map ((eqToHom hd'.symm).op) (x d') := by
    rw [ht, hu]
    simp
  obtain ⟨k, hk⟩ := hvert rfl hd' hpoint
  refine ⟨k ≫ φ, ?_⟩
  haveI := hk
  have hlift : p.IsHomLift u (k ≫ φ) := inferInstance
  exact (IsHomLift.eq_of_isHomLift p u (k ≫ φ)).symm

/-- If `p` is fibred in groupoids and objects over a common base with equal transported points
are joined by a vertical morphism, then `presheafSectionFunctor` is full. -/
private theorem presheafSectionFunctor_full_of_vertical {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    (hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p))
    (hvert : ∀ {a b : D} {c : C} (ha : p.obj a = c) (hb : p.obj b = c),
      F.map ((eqToHom ha.symm).op) (x a) = F.map ((eqToHom hb.symm).op) (x b) →
      ∃ k : a ⟶ b, p.IsHomLift (𝟙 c) k) :
    (presheafSectionFunctor p F x hx).Full :=
  presheafSectionFunctor_full p F x hx
    (fun u hu => exists_lift_of_vertical p F x hx hfib hvert u hu)

/-- The structure functor of a 2-fibre product of categories over a base is faithful provided
both projections' structure functors are faithful: a morphism is determined by its two
components (`TwoFibreProductOver.Hom.ext'`), and each component is determined by its common
base morphism through the `IsHomLift.fac'` formula. -/
private theorem twoFibreProductOver_structureFunctor_faithful
    {𝒞 𝒳 𝒴 𝒮 : Type*} [Category 𝒞] [Category 𝒳] [Category 𝒴] [Category 𝒮]
    {p𝒳 : 𝒳 ⥤ 𝒞} {p𝒴 : 𝒴 ⥤ 𝒞} {p𝒮 : 𝒮 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒮} {G : 𝒴 ⥤ 𝒮}
    [p𝒳.Faithful] [p𝒴.Faithful] :
    (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor p𝒳 p𝒴 p𝒮 F G).Faithful := by
  constructor
  intro P Q f g h
  have hbase : f.hbase = g.hbase := h
  have ha : f.a = g.a := by
    apply Functor.map_injective p𝒳
    have key : eqToHom P.hx.symm ≫ p𝒳.map f.a ≫ eqToHom Q.hx =
        eqToHom P.hx.symm ≫ p𝒳.map g.a ≫ eqToHom Q.hx := by
      rw [← Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase_eq f, ← Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase_eq g, hbase]
    have h2 := congrArg (fun t : P.base ⟶ Q.base =>
      eqToHom P.hx ≫ t ≫ eqToHom Q.hx.symm) key
    simpa [Category.assoc] using h2
  have hb : f.b = g.b := by
    apply Functor.map_injective p𝒴
    have hbf : f.hbase = eqToHom P.hy.symm ≫ p𝒴.map f.b ≫ eqToHom Q.hy := by
      haveI := f.hb
      rw [IsHomLift.fac' p𝒴 f.hbase f.b]
      simp
    have hbg : g.hbase = eqToHom P.hy.symm ≫ p𝒴.map g.b ≫ eqToHom Q.hy := by
      haveI := g.hb
      rw [IsHomLift.fac' p𝒴 g.hbase g.b]
      simp
    have key : eqToHom P.hy.symm ≫ p𝒴.map f.b ≫ eqToHom Q.hy =
        eqToHom P.hy.symm ≫ p𝒴.map g.b ≫ eqToHom Q.hy := by
      rw [← hbf, ← hbg, hbase]
    have h2 := congrArg (fun t : P.base ⟶ Q.base =>
      eqToHom P.hy ≫ t ≫ eqToHom Q.hy.symm) key
    simpa [Category.assoc] using h2
  exact Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' ha hb

/-- The structure functor of the relation of a 1-morphism out of the category fibred in
groupoids represented by `V` is faithful: both of its legs live in `Over V`, the forgetful
functor from which is faithful, so `twoFibreProductOver_structureFunctor_faithful` applies. -/
private theorem atlasRelation_p_faithful
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (𝒳cat : Stacks.CategoryTheory.CatFiberedInGroupoids (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
    (f : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val ⥤ᵇ 𝒳cat.val) :
    ((Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) 𝒳cat f).val.p).Faithful :=
  twoFibreProductOver_structureFunctor_faithful (p𝒳 := Over.forget V) (p𝒴 := Over.forget V)
    (p𝒮 := 𝒳cat.val.p) (F := f.toFunctor) (G := f.toFunctor)

/-- If every point of `F` is hit by the family `x` over its own base, then every object of the
category of elements of `F` is vertically isomorphic to a value of `presheafSectionFunctor`. -/
private theorem presheafSectionFunctor_essSurj {C : Type uC} [Category.{vC} C] {D : Type uD}
    [Category.{vD} D]
    (p : D ⥤ C) (F : Cᵒᵖ ⥤ Type w) (x : ∀ d : D, F.obj (op (p.obj d)))
    (hx : ∀ {d d' : D} (k : d ⟶ d'), F.map (p.map k).op (x d') = x d)
    (hhit : ∀ (c : C) (z : F.obj (op c)), ∃ (d : D) (h : p.obj d = c),
      F.map (eqToHom h).op z = x d) :
    ∀ y : (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).obj,
      ∃ (d : D) (e : (presheafSectionFunctor p F x hx).obj d ≅ y),
        (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p.IsHomLift
          (𝟙 ((Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p.obj y)) e.hom := by
  intro y
  obtain ⟨c, z⟩ := y
  obtain ⟨d, h, hz⟩ := hhit c z.as
  subst h
  simp only [eqToHom_refl] at hz
  refine ⟨d, ⟨⟨𝟙 _, ⟨by
      show x d = F.map (𝟙 (p.obj d)).op z.as
      exact hz.symm⟩⟩, ⟨𝟙 _, ⟨by
      show z.as = F.map (𝟙 (p.obj d)).op (x d)
      rw [← hz]
      simp⟩⟩, ?_, ?_⟩, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show (𝟙 ((presheafSectionFunctor p F x hx).obj d).base) ≫ 𝟙 (p.obj d) =
        𝟙 ((presheafSectionFunctor p F x hx).obj d).base
      exact Category.comp_id _
    · exact Discrete.hom_eq
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show 𝟙 (p.obj d) ≫ 𝟙 ((presheafSectionFunctor p F x hx).obj d).base =
        𝟙 (p.obj d)
      exact Category.id_comp (𝟙 (p.obj d))
    · exact Discrete.hom_eq
  · exact CategoryTheory.Functor.IsHomLift.map
      (p := (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p)
      (⟨𝟙 (p.obj d), ⟨by
        show x d = F.map (𝟙 (p.obj d)).op z.as
        exact hz.symm⟩⟩ :
        (presheafSectionFunctor p F x hx).obj d ⟶
          (⟨p.obj d, z⟩ : (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).obj))

/-- Cancelling fixed isomorphism factors on both sides of a composite equality. -/
private theorem eq_of_iso_comp_eq {C : Type uC} [Category.{vC} C] {X Y Z W : C}
    {a : X ⟶ Y} [IsIso a] {b b' : Y ⟶ Z} {c : Z ⟶ W} [IsIso c]
    (h : a ≫ b ≫ c = a ≫ b' ≫ c) : b = b' := by
  have h2 := congrArg (fun t : X ⟶ W => inv a ≫ t ≫ inv c) h
  simpa [Category.assoc] using h2

/-- Two objects of `Over V` with the same left object whose transported arrows to `V` agree
under the underlying-scheme functor are equal: destruct both objects, substitute the left
equalities, and use faithfulness of `BigFppfOver.toScheme` on the arrows. -/
private theorem over_eq_of_transport_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : Over V}
    {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (ha : a.left = W) (hb : b.left = W)
    (h : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a.hom =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hb.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b.hom) : a = b := by
  obtain ⟨la, _, homa⟩ := a
  obtain ⟨lb, _, homb⟩ := b
  have e : la = lb := ha.trans hb.symm
  subst e
  have h2 : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map homa =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map homb := h
  have hh : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map homa =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map homb :=
    eq_of_iso_comp_eq (a := eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ha.symm))
      (c := 𝟙 _) (by simpa using h2)
  have hhom : homa = homb := Functor.map_injective _ hh
  subst hhom
  congr
  exact Subsingleton.elim _ _

/-- For a pseudofunctor `F` and an object `V` of its base, if a morphism `b` between the
images of `X` and `Y` under the identity pseudofunctor map satisfies the cartesian-lift
square against the vertical morphism of `a`, then `b` followed by the `mapId` correction is
the image of `a` under the identity pseudofunctor map, by faithfulness of the fibre inclusion
into the Grothendieck construction and cancellation of the cartesian lift of `Y`. -/
private theorem mapId_app_eq_of_vertHom_comp_cartesianLift
    {𝒮 : Type uS} [Category.{vS} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{vF, uF}) (V : 𝒮)
    {X Y : F.obj ⟨op V⟩} (a : X ⟶ Y)
    (b : (F.map (𝟙 V).op.toLoc).toFunctor.obj X ⟶
      (F.map (𝟙 V).op.toLoc).toFunctor.obj ((F.map (𝟙 V).op.toLoc).toFunctor.obj Y))
    (h : (show (⟨V, (F.map (𝟙 V).op.toLoc).toFunctor.obj X⟩ :
                Pseudofunctor.CoGrothendieck F) ⟶
              ⟨V, (F.map (𝟙 V).op.toLoc).toFunctor.obj Y⟩ from ⟨𝟙 V, b⟩) ≫
            Pseudofunctor.CoGrothendieck.cartesianLift Y (𝟙 V) =
          Pseudofunctor.CoGrothendieck.cartesianLift X (𝟙 V) ≫
            Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom F V a) :
    b ≫ (F.mapId ⟨op V⟩).hom.toNatTrans.app _ =
      (F.map (𝟙 V).op.toLoc).toFunctor.map a := by
  have := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift (F := F) Y (𝟙 V)
  have := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget F) (𝟙 V)
    (Pseudofunctor.CoGrothendieck.cartesianLift Y (𝟙 V))
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := F) V
  apply (Pseudofunctor.CoGrothendieck.ι F V).map_injective
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_eq_vertHom,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_eq_vertHom]
  apply (cancel_mono (Pseudofunctor.CoGrothendieck.cartesianLift Y (𝟙 V))).mp
  refine Eq.trans ?_ (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom_comp_cartesianLift F (𝟙 V) a).symm
  have key : (b ≫ (F.mapId ⟨op V⟩).hom.toNatTrans.app _) ≫
      (F.mapId ⟨op V⟩).inv.toNatTrans.app ((F.map (𝟙 V).op.toLoc).toFunctor.obj Y) = b :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => b ≫ t)
      (Cat.Hom.hom_inv_id_toNatTrans_app (F.mapId ⟨op V⟩) _)).trans (Category.comp_id b))
  exact (congrArg (fun u => (show (⟨V, (F.map (𝟙 V).op.toLoc).toFunctor.obj X⟩ :
      Pseudofunctor.CoGrothendieck F) ⟶ ⟨V, (F.map (𝟙 V).op.toLoc).toFunctor.obj Y⟩ from
      ⟨𝟙 V, u⟩) ≫ Pseudofunctor.CoGrothendieck.cartesianLift Y (𝟙 V)) key).trans h

/-- The functor induced by the identity morphism at `V` on the fibres of a pseudofunctor `F`
is full, being isomorphic to the identity functor on the fibre over `V` through the inverse
of the `mapId` isomorphism. -/
private theorem pseudofunctor_map_id_full
    {𝒮 : Type uS} [Category.{vS} 𝒮]
    (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{vF, uF}) (V : 𝒮) :
    (F.map (𝟙 V).op.toLoc).toFunctor.Full :=
  Functor.Full.of_iso (F := 𝟭 _) (Cat.Hom.toNatIso (F.mapId ⟨op V⟩)).symm

/-- Surjectivity of vertical extraction at a fixed base object: every morphism `β` between
the transported fibres of two objects over `W` (transported along the identity at `W` through
the equalities `ha`, `hb`) is, after the `mapId` correction, the extraction of a vertical
morphism over the identity of `W`. Destructure the two objects and substitute their base
equalities first (so all transports become identity transports); take the preimage `α` of
`β` under the full identity-map functor; form the vertical morphism with fibre component the
fibre of `vertHom F _ α`; the Grothendieck specification of that morphism is then exactly the
hypothesis of `mapId_app_eq_of_vertHom_comp_cartesianLift`, and `Functor.map_preimage`
identifies its conclusion with `β`. -/
private theorem exists_vertical_psi_mapId_app_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
    (ha : a.base = W) (hb : b.base = W)
    (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hspecψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
          (show (⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨a.base.left.obj, a.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)))
    (β : (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
        (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
          W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
          b.fiber) :
    ∃ (φ : a ⟶ b) (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ),
      ψ ha hb (𝟙 W) φ hφ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber) =
        β := by
  obtain ⟨⟨ba, fa⟩, hstra⟩ := a
  obtain ⟨⟨bb, fb⟩, hstrb⟩ := b
  have ha' : W = ba := ha.symm
  have hb' : W = bb := hb.symm
  subst ha'
  subst hb'
  haveI : (𝒳.X.toSchPseudofunctor.map (𝟙 W.left.obj).op.toLoc).toFunctor.Full :=
    pseudofunctor_map_id_full _ _
  let β' : (𝒳.X.toSchPseudofunctor.map (𝟙 W.left.obj).op.toLoc).toFunctor.obj fa ⟶
      (𝒳.X.toSchPseudofunctor.map (𝟙 W.left.obj).op.toLoc).toFunctor.obj fb := β
  let α : fa ⟶ fb := Functor.preimage _ β'
  have hα : (𝒳.X.toSchPseudofunctor.map (𝟙 W.left.obj).op.toLoc).toFunctor.map α = β' :=
    Functor.map_preimage _ β'
  let φ : (⟨⟨W, fa⟩, hstra⟩ : ToBigFppfObj B S hS 𝒳) ⟶ ⟨⟨W, fb⟩, hstrb⟩ :=
    show ToBigFppfHom _ _ from
      ⟨𝟙 W, (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom 𝒳.X.toSchPseudofunctor
        W.left.obj α).fiber⟩
  have hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ :=
    IsHomLift.of_fac' (toBigFppfProj B S hS 𝒳) (𝟙 W) φ (toBigFppfProj_obj B S hS 𝒳 _)
      (toBigFppfProj_obj B S hS 𝒳 _) (by
        rw [toBigFppfProj_map])
  refine ⟨φ, hφ, ?_⟩
  have hspec := hspecψ ha hb (𝟙 W) φ hφ
  have hkey := mapId_app_eq_of_vertHom_comp_cartesianLift
    𝒳.X.toSchPseudofunctor W.left.obj α (ψ ha hb (𝟙 W) φ hφ) hspec
  rw [hα] at hkey
  exact hkey

/-- Paste the five comparison squares in the order of the atlas relation, reversing
the two middle isomorphisms on the left and the last one on the right. -/
private theorem atlas_comparison_square {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D] (U : D ⥤ C)
    {P Q X Y R S : C} {P' Q' X' Y' R' S' : D} {L M : C}
    (a : P ≅ Q) (b : R ≅ S) (t : Y ≅ Q) (s : X ≅ S) (e : X ≅ Y)
    (a' : P' ≅ Q') (b' : R' ≅ S') (t' : Y' ≅ Q') (s' : X' ≅ S') (e' : X' ≅ Y')
    (l : P ⟶ L) (m : R ⟶ M) (n : L ≅ U.obj P') (o : M ≅ U.obj R')
    (p : Q ⟶ U.obj Q') (q : S ⟶ U.obj S') (x : X ⟶ U.obj X') (y : Y ⟶ U.obj Y')
    (ha : a.hom ≫ p = (l ≫ n.hom) ≫ U.map a'.hom)
    (hb : b.hom ≫ q = (m ≫ o.hom) ≫ U.map b'.hom)
    (ht : t.hom ≫ p = y ≫ U.map t'.hom)
    (hs : s.hom ≫ q = x ≫ U.map s'.hom)
    (he : e.hom ≫ y = x ≫ U.map e'.hom) :
    l ≫ n.hom ≫ U.map (a' ≪≫ t'.symm ≪≫ e'.symm ≪≫ s' ≪≫ b'.symm).hom ≫ o.inv =
      (a ≪≫ t.symm ≪≫ e.symm ≪≫ s ≪≫ b.symm).hom ≫ m := by
  have h₁ : CommSq a.hom (l ≫ n.hom) p (U.mapIso a').hom := ⟨ha⟩
  have h₂ : CommSq t.hom y p (U.mapIso t').hom := ⟨ht⟩
  have h₃ : CommSq e.hom x y (U.mapIso e').hom := ⟨he⟩
  have h₄ : CommSq s.hom x q (U.mapIso s').hom := ⟨hs⟩
  have h₅ : CommSq b.hom (m ≫ o.hom) q (U.mapIso b').hom := ⟨hb⟩
  have hw := (h₁.horiz_comp (h₂.horiz_inv.horiz_comp
    (h₃.horiz_inv.horiz_comp (h₄.horiz_comp h₅.horiz_inv)))).w
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun f => f ≫ o.inv) hw.symm

/-- If an isomorphism of a categorical pullback has components the transports along equalities
of the underlying objects, then the source comparison isomorphism is the target one
transported along those equalities. -/
private theorem categoricalPullback_iso_hom_eq_of_iso {A₀ : Type uC} [Category.{vC} A₀]
    {B₀ : Type uD} [Category.{vD} B₀] {C₀ : Type uS} [Category.{vS} C₀] {F : A₀ ⥤ B₀}
    {G : C₀ ⥤ B₀} {o o' : Limits.CategoricalPullback F G} (e : o ≅ o')
    (h1 : o.fst = o'.fst) (h2 : o.snd = o'.snd)
    (hf : e.hom.fst = eqToHom h1) (hs : e.hom.snd = eqToHom h2) :
    o.iso.hom = eqToHom (congrArg F.obj h1) ≫ o'.iso.hom ≫ eqToHom (congrArg G.obj h2.symm) := by
  have hw := e.hom.w
  rw [hf, hs, eqToHom_map, eqToHom_map] at hw
  calc o.iso.hom = (o.iso.hom ≫ eqToHom (congrArg G.obj h2)) ≫
        eqToHom (congrArg G.obj h2.symm) := by simp
    _ = _ := by rw [← hw, Category.assoc]

/-- Cancellation of fixed factors: if `Ψ` is the inverse of `t₁ ≫ a⁻¹ ≫ τ ≫ b ≫ t₂⁻¹`, then
`a ≫ t₁⁻¹ ≫ Ψ⁻¹ ≫ t₂ ≫ b⁻¹ = τ`. -/
private theorem comp_inv_inv_comp_eq_of_eq_inv {C : Type uC} [Category.{vC} C]
    {P Q R R' P' Q' : C} {a : P ≅ Q} {t₁ : R ⟶ Q} [IsIso t₁] {Ψ : R' ⟶ R} [IsIso Ψ]
    {t₂ : R' ⟶ Q'} [IsIso t₂] {b : P' ≅ Q'} {τ : P ⟶ P'} [IsIso τ]
    (h : Ψ = inv (t₁ ≫ a.inv ≫ τ ≫ b.hom ≫ inv t₂)) :
    a.hom ≫ inv t₁ ≫ inv Ψ ≫ t₂ ≫ b.inv = τ := by
  subst h
  simp [Category.assoc]

/-- A slice object over the site object of a scheme `U` (through `s : U ⟶ S`) with left
object `c`, from a scheme morphism `g` from `c` to `U` compatible with the structure maps:
its transported arrow is `g`. -/
private theorem exists_over_siteObject_of_comp (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U : Scheme.{u}} (hU : B.Contains U) (s : U ⟶ S)
    (c : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c ⟶ U)
    (hg : g ≫ s = B.inclusion.map c.hom) :
    ∃ (y : Over (Stacks.AlgebraicGeometry.siteObject B S hS hU s)) (hy : y.left = c),
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hy.symm) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map y.hom = g := by
  refine ⟨Over.mk (Stacks.AlgebraicGeometry.BigFppfOver.homMk B S hS hU s (T := c) g hg), rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_homMk B S hS hU s (T := c) g hg

/-- Vertical extraction is surjective onto isomorphisms of the category fibred in groupoids:
every morphism `β` between the transported fibres of the images of two objects `X`, `Y` over
`W` is, after the `mapId` correction, the extraction of a vertical isomorphism `X ≅ Y`.
Take the vertical arrow from `exists_vertical_psi_mapId_app_eq`, its preimage under the full
functor `toCatFiberedInGroupoidsToObj`, which is vertical and hence invertible. -/
private theorem exists_vertical_iso_psi_mapId_app_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {X Y : (toCatFiberedInGroupoids B S hS 𝒳).val.obj}
    (ha : ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X).base = W)
    (hb : ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y).base = W)
    (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)))
    (hspecψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
          (show (⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨a.base.left.obj, a.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)))
    (β : (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X).base.left.obj)).op.toLoc).toFunctor.obj
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X).fiber ⟶
        (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
          W.left.obj ⟶ ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y).base.left.obj)).op.toLoc).toFunctor.obj
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y).fiber) :
    ∃ (k : X ≅ Y) (hk : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 W) k.hom),
      ψ ha hb (𝟙 W) ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map k.hom)
          (by
            haveI := hk
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 W) k.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y).base.left.obj)).op.toLoc).toFunctor.obj
              ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y).fiber) =
        β := by
  obtain ⟨φ, hφ, hβ⟩ := exists_vertical_psi_mapId_app_eq B S hS 𝒳 ha hb ψ hspecψ β
  let k : X ⟶ Y := (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage φ
  have hkφ : (toCatFiberedInGroupoidsToObj B S hS 𝒳).map k = φ := Functor.map_preimage _ φ
  have hk : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 W) k := by
    rw [← toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳]
    have := hφ
    refine IsHomLift.of_fac' _ (𝟙 W) k
      (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) (𝟙 W) φ)
      (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) (𝟙 W) φ) ?_
    rw [Functor.comp_map, hkφ]
    exact IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (𝟙 W) φ
  haveI : IsIso k := by
    haveI := hk
    have := (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids.isStronglyCartesian_homLift
      (𝟙 W) k
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 W) k
  have hψ : ∀ (φ' : (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj X ⟶
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj Y)
      (h' : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ'), φ' = φ →
      ψ ha hb (𝟙 W) φ' h' = ψ ha hb (𝟙 W) φ hφ := by
    rintro φ' h' rfl
    rfl
  exact ⟨asIso k, hk, (congrArg (fun t => t ≫
    (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _)
    (hψ ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map k) (by rw [hkφ]; exact hφ) hkφ)).trans hβ⟩

/-- The forward functor from the relation of the atlas point to the category of elements of
the restricted representing space: over the base, full and faithful, essentially surjective
up to vertical isomorphism, and on objects naming the representing point whose pullback
object has the transported arrow components and the built comparison isomorphism (via
`atlasAlphaIso`, the vertical form of `θ`, and the extracted form of the relation
isomorphism). -/
@[blueprint "atlas_eRrep_forward"]
theorem exists_forwardFunctor
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (Rrep : SpaceRep A.map A.map)
    (hAU : B.Contains A.U) :
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
    let x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
      ⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩
    let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V x
    ∀ (θ : (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳) ≅
        (V.iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)))
      (hθ : ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 a.left) (θ.hom.app a))
      (ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
          (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
          ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber ⟶
            (𝒳.X.toSchPseudofunctor.map
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)))
      (hvertid : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
          ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber) =
            𝟙 _))
      (hvertcomp : (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
            (φ : a ⟶ b) (χ : b ⟶ c)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
          ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber) =
            (ψ ha hb (𝟙 W) φ hφ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber)) ≫
            (ψ hb hc (𝟙 W) χ hχ ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
              W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber))))
      (hcompψ : (∀ {W W' W'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (hc : c.base = W'') (u : W ⟶ W') (v : W' ⟶ W'')
            (φ : a ⟶ b) (χ : b ⟶ c)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift v χ),
          ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) =
            ψ ha hb u φ hφ ≫
              (𝒳.X.toSchPseudofunctor.map
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
                (ψ hb hc v χ hχ) ≫
              (𝒳.X.toSchPseudofunctor.mapComp
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op.toLoc
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber)))
      (hspecψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
            (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)))
      (hinjψ : (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
            (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ χ : a ⟶ b)
            (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
            (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift u χ),
          ψ ha hb u φ hφ = ψ ha hb u χ hχ → φ = χ)),
    let PA : Over V ⥤ ToBigFppfObj B S hS 𝒳 :=
      V.iteratedSliceForward ⋙
        pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
    let hf_base : ∀ a : Over V,
        ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).base = a.left :=
      fun a => by
        have h1 : (toBigFppfProj B S hS 𝒳).obj
            ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a) = a.left := by
          calc (toBigFppfProj B S hS 𝒳).obj
                ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a)
              = (f.toFunctor ⋙
                  (toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙
                    toBigFppfProj B S hS 𝒳)).obj a := rfl
            _ = (f.toFunctor ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p).obj a :=
                congrArg (fun G => (f.toFunctor ⋙ G).obj a)
                  (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
            _ = ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p).obj a :=
                congrArg (fun F => F.obj a) f.w
            _ = a.left := rfl
        rwa [toBigFppfProj_obj] at h1
    let hPA_base : ∀ a : Over V, (PA.obj a).base = a.left :=
      fun a => by
        have hPAw : (V.iteratedSliceForward ⋙
              pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) ⋙
              toBigFppfProj B S hS 𝒳 =
            Over.forget V := by
          rw [Functor.assoc, pointFunctor_comp_proj]
          exact Stacks.CategoryTheory.Over.iteratedSliceForward_comp_map V
        have h1 : (toBigFppfProj B S hS 𝒳).obj (PA.obj a) = a.left :=
          congrArg (fun F : Over V ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj a) hPAw
        rwa [toBigFppfProj_obj] at h1
    let θvert : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (ha : a.left = W),
        (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            ((hf_base a).trans ha).symm) :
            W.left.obj ⟶ ((f.toFunctor ⋙
              toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).base.left.obj).op.toLoc)).toFunctor.obj
          ((f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳).obj a).fiber ⟶
        (𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            ((hPA_base a).trans ha).symm) :
            W.left.obj ⟶ (PA.obj a).base.left.obj).op.toLoc)).toFunctor.obj
          (PA.obj a).fiber :=
      fun {W} a ha => ψ ((hf_base a).trans ha) ((hPA_base a).trans ha) (𝟙 W)
          (θ.hom.app a) (by rw [← ha]; exact hθ a) ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
    let builtIso : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom))) ≅
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj
          (ULift.up (Discrete.mk (eqToHom
            (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))))) :=
      fun r =>
        atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.y r.hy
            ((hPA_base r.y).trans r.hy) ≪≫
          (asIso (θvert r.y r.hy)).symm ≪≫
          (asIso (ψ ((hf_base r.x).trans r.hx) ((hf_base r.y).trans r.hy) (𝟙 r.base)
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom)
            (by
              haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 r.base)
                  r.iso.hom := r.vertical
              exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
                (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base)
                r.iso.hom) ≫
            (𝒳.X.toSchPseudofunctor.mapId
              (.mk (op r.base.left.obj))).hom.toNatTrans.app _)).symm ≪≫
          (asIso (θvert r.x r.hx)) ≪≫
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.x r.hx
            ((hPA_base r.x).trans r.hx)).symm
    ∃ (G : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
          (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj ⥤
        (Stacks.CategoryTheory.presheafOfCategories
          ((spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).obj),
      G ⋙ (Stacks.CategoryTheory.presheafOfCategories
            ((spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p =
          (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
            (toCatFiberedInGroupoids B S hS 𝒳) f).val.p ∧
      G.Full ∧ G.Faithful ∧
      (∀ y : (Stacks.CategoryTheory.presheafOfCategories
            ((spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).obj,
        ∃ (x : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
              (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj) (e : G.obj x ≅ y),
          (Stacks.CategoryTheory.presheafOfCategories
            ((spaceRestriction B S hS Rrep.space
              (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p.IsHomLift
            (𝟙 ((Stacks.CategoryTheory.presheafOfCategories
              ((spaceRestriction B S hS Rrep.space
                (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor ⋙ typeToCat)).p.obj y))
            e.hom) ∧
      (∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
            (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
        ∃ (ρ' : Rrep.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))
          (hρ' : ρ' ∈ (spaceRestriction B S hS Rrep.space
            (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base))
          (e1 : (Rrep.objOf ρ').fst =
            ULift.up (Discrete.mk (eqToHom
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hy.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.y.hom)))
          (e2 : (Rrep.objOf ρ').snd =
            ULift.up (Discrete.mk (eqToHom
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom))),
          G.obj r = Pseudofunctor.CoGrothendieck.mk r.base
              (Discrete.mk (⟨ρ', hρ'⟩ :
                (spaceRestriction B S hS Rrep.space
                  (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base))) ∧
          (Rrep.objOf ρ').iso.hom =
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj z) e1) ≫
              (builtIso r).hom ≫
            eqToHom (congrArg (fun z => (A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor.obj z) e2.symm)) := by
  intro V x f θ hθ ψ hvertid hvertcomp hcompψ hspecψ hinjψ PA hf_base hPA_base θvert builtIso
  classical
  let builtObj : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      Limits.CategoricalPullback
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor)
        ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))).toFunctor) :=
    fun r => Limits.CategoricalPullback.mk _ _ (builtIso r)
  have hiso : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      Nonempty (Rrep.objOf (Rrep.pointOf (builtObj r)) ≅ builtObj r) :=
    fun r => (Rrep.pointOf_eq_iff).1 (Rrep.pointOf_objOf (Rrep.pointOf (builtObj r)))
  have hcomp : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      (Rrep.objOf (Rrep.pointOf (builtObj r))).fst = (builtObj r).fst ∧
      (Rrep.objOf (Rrep.pointOf (builtObj r))).snd = (builtObj r).snd := by
    intro r
    obtain ⟨e⟩ := hiso r
    exact ⟨ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.fst)),
      ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.snd))⟩
  have hkey : ∀ {U W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : U = W),
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h.symm) ≫
          B.inclusion.map U.hom =
        B.inclusion.map W.hom := by
    intro U W h
    subst h
    simp
  have hmem : ∀ (r : (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj),
      Rrep.pointOf (builtObj r) ∈
        (spaceRestriction B S hS Rrep.space
          (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).obj (op r.base) := by
    intro r
    rw [mem_spaceRestriction_iff]
    have hw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom ≫ 𝒳.atlasStr A =
        B.inclusion.map r.x.left.hom := by
      have h2 := congrArg
        (fun g : Over.left (Over.left r.x) ⟶ B.obj hS => B.inclusion.map g)
        (Over.w r.x.hom)
      rw [Functor.map_comp] at h2
      exact h2
    have h1 : (ConcreteCategory.hom ((Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)).app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))) (Rrep.pointOf (builtObj r)) =
        (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom) ≫ 𝒳.atlasStr A := by
      have h2 := SpaceRep.toBase_app Rrep
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)) (Rrep.pointOf (builtObj r))
      calc (ConcreteCategory.hom ((Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)).app
            (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))) (Rrep.pointOf (builtObj r))
          = (ConcreteCategory.hom ((Rrep.toBase).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))) (Rrep.pointOf (builtObj r)) ≫
            𝒳.atlasStr A := rfl
        _ = (Pseudofunctor.ofPresheaf.objEquiv
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.base)))
              (Rrep.objOf (Rrep.pointOf (builtObj r))).snd ≫ 𝒳.atlasStr A := by
            rw [h2]
        _ = (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom) ≫ 𝒳.atlasStr A := by
            rw [(hcomp r).2]
            rfl
    rw [h1]
    calc (eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r.x.hom) ≫ 𝒳.atlasStr A
        = eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫
            B.inclusion.map r.x.left.hom :=
          (Category.assoc _ _ _).trans
            (congrArg (fun g => eqToHom
              (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj r.hx.symm) ≫ g) hw)
      _ = B.inclusion.map r.base.hom := hkey r.hx
  let RelObj := (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.obj
  let pRel := (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
        (toCatFiberedInGroupoids B S hS 𝒳) f).val.p
  let Frest := (spaceRestriction B S hS Rrep.space
        (Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A))).toFunctor
  let xPt : ∀ r : RelObj, Frest.obj (op (pRel.obj r)) :=
    fun r => ⟨Rrep.pointOf (builtObj r), hmem r⟩
  have hvert_eq : ∀ {r r' : RelObj} {c : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (ha : pRel.obj r = c) (hb : pRel.obj r' = c),
      Frest.map (eqToHom ha.symm).op (xPt r) =
        Frest.map (eqToHom hb.symm).op (xPt r') →
      r = r' := by
    intro r r' c ha hb heq
    obtain ⟨b0, x, y, hx, hy, iso, vert⟩ := r
    obtain ⟨b1, x', y', hx', hy', iso', vert'⟩ := r'
    have ha' : b0 = c := ha
    have hb' : b1 = c := hb
    subst ha'
    subst hb'
    have hval : ∀ {c₁ c₂ : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : c₂ ⟶ c₁) (z : Frest.obj (op c₁)),
        (Frest.map g.op z).val =
          Rrep.space.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g).op z.val := fun _ _ => rfl
    have hpoint : Rrep.pointOf (builtObj ⟨b1, x, y, hx, hy, iso, vert⟩) =
        Rrep.pointOf (builtObj ⟨b1, x', y', hx', hy', iso', vert'⟩) := by
      have hv := congrArg Subtype.val heq
      rw [hval, hval] at hv
      change Rrep.space.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 b1)).op
          (Rrep.pointOf (builtObj ⟨b1, x, y, hx, hy, iso, vert⟩)) =
        Rrep.space.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 b1)).op
          (Rrep.pointOf (builtObj ⟨b1, x', y', hx', hy', iso', vert'⟩)) at hv
      simpa using hv
    obtain ⟨e⟩ := (Rrep.pointOf_eq_iff).1 hpoint
    have hyLab : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hy.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map y.hom =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hy'.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map y'.hom :=
      Discrete.eq_of_hom e.hom.fst
    have hxLab : eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hx.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map x.hom =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj hx'.symm) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map x'.hom :=
      Discrete.eq_of_hom e.hom.snd
    have hyEq : y = y' := over_eq_of_transport_eq hy hy' hyLab
    have hxEq : x = x' := over_eq_of_transport_eq hx hx' hxLab
    subst hyEq
    subst hxEq
    have hfstId : e.hom.fst = 𝟙 (builtObj ⟨b1, x, y, hx, hy, iso, vert⟩).fst :=
      Discrete.hom_eq
    have hsndId : e.hom.snd = 𝟙 (builtObj ⟨b1, x, y, hx, hy, iso, vert⟩).snd :=
      Discrete.hom_eq
    have hw := e.hom.w
    rw [hfstId, hsndId] at hw
    simp at hw
    have hbuilt : (builtIso ⟨b1, x, y, hx, hy, iso, vert⟩).hom =
        (builtIso ⟨b1, x, y, hx', hy', iso', vert'⟩).hom := hw.symm
    have hbuiltExp : ∀ r : RelObj, (builtIso r).hom =
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.y r.hy
            ((hPA_base r.y).trans r.hy) ≪≫
          (asIso (θvert r.y r.hy)).symm ≪≫
          (asIso (ψ ((hf_base r.x).trans r.hx) ((hf_base r.y).trans r.hy) (𝟙 r.base)
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map r.iso.hom)
            (by
              haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 r.base)
                  r.iso.hom := r.vertical
              exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
                (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base)
                r.iso.hom) ≫
            (𝒳.X.toSchPseudofunctor.mapId
              (.mk (op r.base.left.obj))).hom.toNatTrans.app _)).symm ≪≫
          (asIso (θvert r.x r.hx)) ≪≫
          (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp r.x r.hx
            ((hPA_base r.x).trans r.hx)).symm).hom := fun r => rfl
    rw [hbuiltExp ⟨b1, x, y, hx, hy, iso, vert⟩,
      hbuiltExp ⟨b1, x, y, hx', hy', iso', vert'⟩] at hbuilt
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv] at hbuilt
    have hΨinv : inv (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso.hom := vert
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _) =
        inv (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso'.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso'.hom := vert'
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso'.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _) := by
      have h2 := congrArg (fun t => inv ((atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid
              hvertcomp y hy ((hPA_base y).trans hy)).hom ≫ inv (θvert y hy)) ≫ t ≫
            inv (θvert x hx ≫ (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp x hx
              ((hPA_base x).trans hx)).inv)) hbuilt
      simpa [Category.assoc] using h2
    have hΨ : (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso.hom := vert
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _) =
        (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso'.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso'.hom := vert'
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso'.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _) := by
      have h2 : inv (inv (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso.hom := vert
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _)) = inv (inv (ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso'.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso'.hom := vert'
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso'.hom) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op b1.left.obj))).hom.toNatTrans.app _)) := by
        simp only [hΨinv]
      simpa using h2
    have hψeq : ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso.hom := vert
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso.hom) =
        ψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1)
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso'.hom)
          (by
            haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
                iso'.hom := vert'
            exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
              (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso'.hom) := by
      exact (cancel_mono ((𝒳.X.toSchPseudofunctor.mapId
        (.mk (op b1.left.obj))).hom.toNatTrans.app _)).mp hΨ
    have htoObj : (toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso.hom =
        (toCatFiberedInGroupoidsToObj B S hS 𝒳).map iso'.hom :=
      hinjψ ((hf_base x).trans hx) ((hf_base y).trans hy) (𝟙 b1) _ _
        (by
          haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
              iso.hom := vert
          exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
            (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso.hom)
        (by
          haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 b1)
              iso'.hom := vert'
          exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
            (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 b1) iso'.hom) hψeq
    have hiso : iso.hom = iso'.hom := Functor.map_injective _ htoObj
    have hisoIso : iso = iso' := Iso.ext hiso
    subst hisoIso
    rfl
  have hvert : ∀ {a b : RelObj} {c : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (ha : pRel.obj a = c) (hb : pRel.obj b = c),
      Frest.map (eqToHom ha.symm).op (xPt a) = Frest.map (eqToHom hb.symm).op (xPt b) →
      ∃ k : a ⟶ b, pRel.IsHomLift (𝟙 c) k := by
    intro a b c ha hb heq
    have hab : a = b := hvert_eq ha hb heq
    subst hab
    subst ha
    exact ⟨𝟙 a, inferInstance⟩
  have hnat : ∀ {d d' : RelObj} (k : d ⟶ d'),
      Frest.map (pRel.map k).op (xPt d') = xPt d := by
    intro d d' k
    let H := toCatFiberedInGroupoidsToObj B S hS 𝒳
    let F : Over V ⥤ ToBigFppfObj B S hS 𝒳 := f.toFunctor ⋙ H
    let π := toBigFppfProj B S hS 𝒳
    let T := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
    let J := 𝒳.X.toSchPseudofunctor
    let A₀ := (schemeStack A.U).toSchPseudofunctor
    let corr {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W) (v : a ⟶ b) (hv : π.IsHomLift (𝟙 W) v) :=
      ψ ha hb (𝟙 W) v hv ≫ (J.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _
    have square {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c z : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W) (hc : c.base = W') (hz : z.base = W')
        (u : W ⟶ W') (e : a ≅ b) (e' : c ≅ z) (φ : a ⟶ c) (χ : b ⟶ z)
        (he : π.IsHomLift (𝟙 W) e.hom) (he' : π.IsHomLift (𝟙 W') e'.hom)
        (hφ : π.IsHomLift u φ) (hχ : π.IsHomLift u χ)
        (hw : φ ≫ e'.hom = e.hom ≫ χ) :
        corr ha hb e.hom he ≫ ψ hb hz u χ hχ =
          ψ ha hc u φ hφ ≫ (J.map (T.map u).op.toLoc).toFunctor.map
            (corr hc hz e'.hom he') := by
      have := he
      have hi : π.IsHomLift (𝟙 W) e.inv := IsHomLift.lift_id_inv π W e
      have hconj := psi_hcomp_conj B S hS 𝒳 ψ hcompψ hb ha hc hz e hi e' he' u φ hφ
      have hinv := psi_vertComp_inv_eq_inv B S hS 𝒳 A hAU ψ hvertid hvertcomp ha hb e he hi
      have hcancel : (e.inv ≫ φ) ≫ e'.hom = χ := by
        rw [Category.assoc, hw, Iso.inv_hom_id_assoc]
      -- Remove the two inserted identity arrows without rewriting the dependent codomain.
      let Z := (J.map (eqToHom (congrArg T.obj hz.symm)).op.toLoc).toFunctor.obj z.fiber
      let target := fun v : W ⟶ W' => (J.map (T.map v).op.toLoc).toFunctor.obj Z
      have transport (v : W ⟶ W') (hv : u = v) (h : π.IsHomLift v χ) :
          ψ hb hz v χ h = ψ hb hz u χ hχ ≫ eqToHom (congrArg target hv) := by
        subst v
        exact (Category.comp_id _).symm
      have hv : u = (𝟙 W ≫ u) ≫ 𝟙 W' := by simp
      have hχ' : π.IsHomLift ((𝟙 W ≫ u) ≫ 𝟙 W') χ := by
        rw [← hv]
        exact hχ
      simp only [hcancel] at hconj
      have hc' := (transport _ hv hχ').symm.trans hconj
      have cancel {C : Type (u + 1)} [Category.{u} C] {P Q R L M N : C}
          (i : P ≅ Q) (a : Q ⟶ R) (b : R ⟶ P) (f : P ⟶ L) (g : Q ⟶ M)
          (r : L ⟶ M) (s : M ≅ N) (hi : a ≫ b = i.inv)
          (h : g ≫ s.hom = (a ≫ b ≫ f) ≫ r ≫ s.hom) :
          i.hom ≫ g = f ≫ r := by
        apply (Iso.eq_inv_comp i).mp
        apply (cancel_mono s.hom).mp
        rw [h, ← hi]
        simp only [Category.assoc]
      exact cancel (asIso (corr ha hb e.hom he)) (ψ hb ha (𝟙 W) e.inv hi)
        ((J.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _)
        (ψ ha hc u φ hφ) (ψ hb hz u χ hχ)
        ((J.map (T.map u).op.toLoc).toFunctor.map (corr hc hz e'.hom he'))
        (eqToIso (congrArg target hv)) hinv hc'
    have hFw : F ⋙ π = Over.forget V :=
      (congrArg (fun G => f.toFunctor ⋙ G)
        (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)).trans f.w
    have hPw : PA ⋙ π = Over.forget V := by
      dsimp only [PA, π]
      rw [Functor.assoc, pointFunctor_comp_proj]
      exact Stacks.CategoryTheory.Over.iteratedSliceForward_comp_map V
    let label {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (h : a.left = W) :
        A₀.obj (.mk (op W.left.obj)) :=
      ULift.up (Discrete.mk (eqToHom (congrArg T.obj h.symm) ≫ T.map a.hom))
    let α {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (h : a.left = W) :=
      atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp a h ((hPA_base a).trans h)
    have leg {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a a' : Over V}
        (ha : a.left = W) (ha' : a'.left = W') (u : W ⟶ W') (g : a ⟶ a')
        (hg : (Over.forget V).IsHomLift u g) (hp : π.IsHomLift u (PA.map g)) :
        ∃ l : label a ha ⟶ (A₀.map (T.map u).op.toLoc).toFunctor.obj (label a' ha'),
          (α a ha).hom ≫ ψ ((hPA_base a).trans ha) ((hPA_base a').trans ha') u (PA.map g) hp =
          ((A.map.app (.mk (op W.left.obj))).toFunctor.map l ≫
            (A.map.naturality (T.map u).op.toLoc).hom.toNatTrans.app (label a' ha')) ≫
            (J.map (T.map u).op.toLoc).toFunctor.map (α a' ha').hom := by
      subst W W'
      have := hg
      have hu : u = g.left := IsHomLift.eq_of_isHomLift (Over.forget V) u g
      subst u
      exact ⟨_, (atlasAlphaIso_oneLeg_naturality B S hS 𝒳 A hAU ψ hvertid hvertcomp
        hcompψ hspecψ a a' (hPA_base a) (hPA_base a') g hp).trans (Category.assoc _ _ _).symm⟩
    have thetaLift {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (a : Over V) (ha : a.left = W) :
        π.IsHomLift (𝟙 W) (θ.app a).hom := by
      subst W
      exact hθ a
    have vert (r : RelObj) : π.IsHomLift (𝟙 r.base) (H.mapIso r.iso).hom := by
      have := r.vertical
      exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq
        (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳) (𝟙 r.base) r.iso.hom
    let β (r : RelObj) := corr ((hf_base r.x).trans r.hx) ((hf_base r.y).trans r.hy)
      (H.mapIso r.iso).hom (vert r)
    have hka : (Over.forget V).IsHomLift k.hbase k.a := k.ha
    have hkb : (Over.forget V).IsHomLift k.hbase k.b := k.hb
    have hpx := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hPw k.hbase k.a
    have hpy := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hPw k.hbase k.b
    have hfx : π.IsHomLift k.hbase (F.map k.a) :=
      @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _ _ _ _ hFw _ _ k.hbase _ _ k.a hka
    have hfy : π.IsHomLift k.hbase (F.map k.b) :=
      @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _ _ _ _ hFw _ _ k.hbase _ _ k.b hkb
    obtain ⟨l, hl⟩ := leg d.hy d'.hy k.hbase k.b hkb hpy
    obtain ⟨m, hm⟩ := leg d.hx d'.hx k.hbase k.a hka hpx
    have ht := square ((hf_base d.y).trans d.hy) ((hPA_base d.y).trans d.hy)
      ((hf_base d'.y).trans d'.hy) ((hPA_base d'.y).trans d'.hy)
      k.hbase (θ.app d.y) (θ.app d'.y) (F.map k.b) (PA.map k.b)
      (thetaLift d.y d.hy) (thetaLift d'.y d'.hy) hfy hpy (θ.hom.naturality k.b)
    have hs := square ((hf_base d.x).trans d.hx) ((hPA_base d.x).trans d.hx)
      ((hf_base d'.x).trans d'.hx) ((hPA_base d'.x).trans d'.hx)
      k.hbase (θ.app d.x) (θ.app d'.x) (F.map k.a) (PA.map k.a)
      (thetaLift d.x d.hx) (thetaLift d'.x d'.hx) hfx hpx (θ.hom.naturality k.a)
    have hw : F.map k.a ≫ (H.mapIso d'.iso).hom = (H.mapIso d.iso).hom ≫ F.map k.b :=
      (H.map_comp _ _).symm.trans ((congrArg H.map k.w).trans (H.map_comp _ _))
    have he := square ((hf_base d.x).trans d.hx) ((hf_base d.y).trans d.hy)
      ((hf_base d'.x).trans d'.hx) ((hf_base d'.y).trans d'.hy)
      k.hbase (H.mapIso d.iso) (H.mapIso d'.iso) (F.map k.a) (F.map k.b)
      (vert d) (vert d') hfx hfy hw
    let u := (T.map k.hbase).op
    let N := Cat.Hom.toNatIso (A.map.naturality u.toLoc)
    let L := (A.map.app (.mk (op d.base.left.obj))).toFunctor
    have hsq := atlas_comparison_square (J.map u.toLoc).toFunctor
      (α d.y d.hy) (α d.x d.hx) (asIso (θvert d.y d.hy)) (asIso (θvert d.x d.hx))
      (asIso (β d)) (α d'.y d'.hy) (α d'.x d'.hx)
      (asIso (θvert d'.y d'.hy)) (asIso (θvert d'.x d'.hx)) (asIso (β d'))
      (L.map l) (L.map m) (N.app (label d'.y d'.hy)) (N.app (label d'.x d'.hx))
      _ _ _ _ hl hm ht hs he
    have labIso {i j : A₀.obj (.mk (op d.base.left.obj))} (w : i ⟶ j) : IsIso w := by
      have h : i = j := ULift.ext (Discrete.ext (Discrete.eq_of_hom w))
      have hw : w = eqToHom h := Discrete.hom_eq
      rw [hw]
      infer_instance
    let el := @asIso _ _ _ _ l (labIso l)
    let em := @asIso _ _ _ _ m (labIso m)
    apply Subtype.ext
    refine (Rrep.pointOf_restrict u (builtObj d')).symm.trans ?_
    apply Rrep.pointOf_eq_iff.mpr
    refine ⟨(Limits.CategoricalPullback.mkIso (x := builtObj d)
      (y := (TauCeti.Stack.twoFiberProduct.map A.map A.map u).obj (builtObj d'))
      el em ?_).symm⟩
    exact hsq
  have hfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pRel) :=
    (Stacks.AlgebraicGeometry.Stack.SelfIntersection.relation B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
      (toCatFiberedInGroupoids B S hS 𝒳) f).isFiberedInGroupoids
  haveI hfaith : pRel.Faithful :=
    atlasRelation_p_faithful B S hS V (toCatFiberedInGroupoids B S hS 𝒳) f
  have hhit : ∀ (c : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (z : Frest.obj (op c)),
      ∃ (r : RelObj) (h : pRel.obj r = c), Frest.map (eqToHom h).op z = xPt r := by
    intro c z
    let o := Rrep.objOf z.val
    let gy : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c ⟶ A.U :=
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U)
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)) o.fst
    let gx : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c ⟶ A.U :=
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U)
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)) o.snd
    have hxc : gx ≫ 𝒳.atlasStr A = B.inclusion.map c.hom := by
      have h0 : (ConcreteCategory.hom ((Rrep.toBase ≫ yoneda.map (𝒳.atlasStr A)).app
          (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))) z.val = B.inclusion.map c.hom :=
        (mem_spaceRestriction_iff B S hS _ _ (op c) z.val).1 z.property
      have h2 := SpaceRep.toBase_app Rrep (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)) z.val
      calc gx ≫ 𝒳.atlasStr A
          = (ConcreteCategory.hom ((Rrep.toBase).app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))) z.val ≫ 𝒳.atlasStr A := by
            rw [h2]
        _ = _ := h0
    have hyc : gy ≫ 𝒳.atlasStr A = B.inclusion.map c.hom :=
      (spaceRep_fst_comp_atlasStr 𝒳 A (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) Rrep _
        z.val).trans hxc
    obtain ⟨yo, hyo, hlabY⟩ :=
      exists_over_siteObject_of_comp B S hS hAU (𝒳.atlasStr A) c gy hyc
    obtain ⟨xo, hxo, hlabX⟩ :=
      exists_over_siteObject_of_comp B S hS hAU (𝒳.atlasStr A) c gx hxc
    have e1 := congrArg (fun g => (ULift.up.{u + 1} (Discrete.mk g))) hlabY
    have e2 := congrArg (fun g => (ULift.up.{u + 1} (Discrete.mk g))) hlabX
    let τ := eqToHom (congrArg (fun z => (A.map.app
          (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))).toFunctor.obj z) e1) ≫
        o.iso.hom ≫
        eqToHom (congrArg (fun z => (A.map.app
          (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))).toFunctor.obj z) e2.symm)
    obtain ⟨k, hk, hkβ⟩ := exists_vertical_iso_psi_mapId_app_eq B S hS 𝒳
      (X := f.toFunctor.obj xo) (Y := f.toFunctor.obj yo)
      ((hf_base xo).trans hxo) ((hf_base yo).trans hyo) ψ hspecψ
      (inv (θvert yo hyo ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp yo hyo
          ((hPA_base yo).trans hyo)).inv ≫ τ ≫
        (atlasAlphaIso B S hS 𝒳 A hAU ψ hvertid hvertcomp xo hxo
          ((hPA_base xo).trans hxo)).hom ≫ inv (θvert xo hxo)))
    let r : RelObj := ⟨c, xo, yo, hxo, hyo, k, hk⟩
    have hbuilt0 := comp_inv_inv_comp_eq_of_eq_inv hkβ
    have hbuilt : (builtIso r).hom = τ := hbuilt0
    have hobj : builtObj r = o :=
      Stacks.CategoryTheory.Cat.categoricalPullback_obj_ext (F := (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))).toFunctor)
        (G := (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj c)))).toFunctor)
        (P := builtObj r) (Q := o) e1 e2 hbuilt
    refine ⟨r, rfl, ?_⟩
    show Frest.map (eqToHom (rfl : c = c)).op z = xPt r
    rw [eqToHom_refl, op_id, Functor.map_id_apply]
    apply Subtype.ext
    show z.val = Rrep.pointOf (builtObj r)
    rw [hobj]
    exact (Rrep.pointOf_objOf z.val).symm
  refine ⟨presheafSectionFunctor pRel Frest xPt hnat,
    presheafSectionFunctor_comp_proj pRel Frest xPt hnat,
    presheafSectionFunctor_full_of_vertical pRel Frest xPt hnat hfib hvert,
    presheafSectionFunctor_faithful pRel Frest xPt hnat,
    presheafSectionFunctor_essSurj pRel Frest xPt hnat hhit, ?_⟩
  intro r
  obtain ⟨e⟩ := hiso r
  refine ⟨Rrep.pointOf (builtObj r), hmem r, (hcomp r).1, (hcomp r).2,
    presheafSectionFunctor_obj pRel Frest xPt hnat r, ?_⟩
  exact categoricalPullback_iso_hom_eq_of_iso e (hcomp r).1 (hcomp r).2
    Discrete.hom_eq Discrete.hom_eq

end HodgeAtoms.Stack.StacksBridge
