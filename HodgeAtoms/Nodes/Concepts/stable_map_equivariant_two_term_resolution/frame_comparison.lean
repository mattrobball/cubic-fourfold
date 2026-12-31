module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.section_points
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut_laws
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

open HodgeAtoms.Stack
namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false


set_option backward.isDefEq.respectTransparency.types false

/-- A chart presentation by comparison isomorphisms with its section pair and the precomposition action. -/
def frameComparisonChart {S U : Scheme.{u}}
    (H : Over S) [GrpObj H] {P Z : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {G : SchPseudofunctor.{u}} (z : Z.toSchPseudofunctor ⟶ G)
    (e : (schemeStack S).toSchPseudofunctor ⟶ G)
    (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (a : ∀ T : Over S, (T ⟶ H) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (r : U ⟶ S)
        (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
        (W₀ : Over S) (π₀ : W₀ ⟶ Over.mk r) [ModObj H W₀]
        (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
        (j : yoneda.obj W₀.left ≅ Y.V.obj)
        (s : (sectionPairPresheaf q ⟨AlgSpace.ofScheme.obj U, v, hv⟩ hZ hP).obj (op Y)) : Prop :=
      j.hom ≫ s.1.hom = yoneda.map π₀.left ∧
      ∃ (y : ∀ X : Scheme.{u}ᵒᵖ, Y.V.obj.obj X → twoFiberProduct.Fiber.{u+1,u} q v X)
         (E : ∀ (T : Over S) (t : T ⟶ Over.mk r),
           {x : T ⟶ W₀ // x ≫ π₀ = t} ≃
             ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
               ((v ≫ z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩)),
         (∀ (X : Scheme.{u}ᵒᵖ) (x : Y.V.obj.obj X),
           ∃ (h₁ : (y X x).snd = ⟨⟨s.1.hom.app X x⟩⟩)
             (h₂ : (y X x).fst = (Y.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩),
             (s.2.hom.as.app ⟨X⟩).toNatTrans.app ⟨⟨x⟩⟩ =
               (v.app ⟨X⟩).toFunctor.map (eqToHom h₁.symm) ≫ (y X x).iso.inv ≫
                 (q.app ⟨X⟩).toFunctor.map (eqToHom h₂)) ∧
         (∀ T (t : T ⟶ Over.mk r) (x : {x : T ⟶ W₀ // x ≫ π₀ = t}) (g : T ⟶ H),
            g • x.val = ((E T t).symm (a T g ≪≫ E T t x)).val) ∧
         ∀ (T : Over S) (t : T ⟶ Over.mk r) (x : {x : T ⟶ W₀ // x ≫ π₀ = t}),
               let X := op T.left
               let y := y X (j.hom.app X x.val.left)
               let u₀ := (L.app ⟨X⟩).toFunctor.obj y.fst
               let θ₀ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩)
               (⟨u₀.snd, y.snd, ((z.app ⟨X⟩).toFunctor.mapIso
                 (y.iso.symm ≪≫ θ₀.app y.fst) ≪≫ u₀.iso).symm⟩ :
                 twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) X) =
                   ⟨⟨⟨T.hom⟩⟩, ⟨⟨t.left⟩⟩, E T t x⟩

set_option backward.isDefEq.respectTransparency false in
/-- A change of cartesian charts compatible with the structure maps induces an equivariant change of the schemes representing their comparison fibres. -/
theorem frameComparisonChange {S U U' : Scheme.{u}}
    (H : Over S) [GrpObj H] {P Z : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {G : SchPseudofunctor.{u}} (z : Z.toSchPseudofunctor ⟶ G)
    (e : (schemeStack S).toSchPseudofunctor ⟶ G)
    (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (a : ∀ T : Over S, (T ⟶ H) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (r : U ⟶ S) (r' : U' ⟶ S)
    (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (v' : (schemeStack U').toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hv' : IsRepresentableWith (HoldsViaSome @Etale) v')
    (W W' : Over S) (π : W ⟶ Over.mk r) (π' : W' ⟶ Over.mk r')
    [ModObj H W] [ModObj H W']
    (Y Y' : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (j : yoneda.obj W.left ≅ Y.V.obj) (j' : yoneda.obj W'.left ≅ Y'.V.obj) :
    let V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, v, hv⟩
    let V' : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U', v', hv'⟩
    ∀ (s : (sectionPairPresheaf q V hZ hP).obj (op Y))
      (s' : (sectionPairPresheaf q V' hZ hP).obj (op Y')),
    frameComparisonChart H hP hZ q z e L θ a r v hv W π Y j s →
    frameComparisonChart H hP hZ q z e L θ a r' v' hv' W' π' Y' j' s' →
    (∀ k : U ⟶ U', (((v ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ ⟶
      ((v' ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U ≫ k⟩⟩) → k ≫ r' = r) →
    Function.Bijective (fun f : Y ⟶ Y' => (sectionPairPresheaf q V' hZ hP).map f.op s') →
    ∀ d : V ⟶ V', ∃ (f : Y ⟶ Y') (u : W ⟶ W') (k : Over.mk r ⟶ Over.mk r'),
      (sectionPairPresheaf q V' hZ hP).map f.op s' =
        ((sectionPairFunctor q hZ hP).map d).hom.app (op Y) s ∧
      u ≫ π' = π ≫ k ∧ IsModHom H u ∧
      yoneda.map u.left ≫ j'.hom = j.hom ≫ f.φ.hom ∧ yoneda.map k.left = d.φ.hom := by
  intro V V' s s' h h' hr hs' d
  obtain ⟨hj,y,E,hc,hact,he⟩ := h
  obtain ⟨hj',y',E',hc',hact',he'⟩ := h'
  obtain ⟨f, u₀, k₀, hf, hu, huf, hkd, hpt⟩ :=
    exists_chart_change_of_representation q hZ hP s s' hs' π.left π'.left
      (Iso.refl _) (Iso.refl _) j j' (hj.trans (Category.comp_id _).symm)
      (hj'.trans (Category.comp_id _).symm) d
  have hd : yoneda.map k₀ = d.φ.hom :=
    (Category.comp_id _).symm.trans (hkd.trans (Category.id_comp _))
  have ht (X : Scheme.{u}) (t : X ⟶ U) :
      (⟨⟨d.φ.hom.app (op X) t⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨op X⟩) =
        ⟨⟨t ≫ k₀⟩⟩ :=
    congrArg (fun g : yoneda.obj U ⟶ yoneda.obj U' =>
      (⟨⟨g.app (op X) t⟩⟩ : (schemeStack U').toSchPseudofunctor.obj ⟨op X⟩)) hd.symm
  let β (X : Scheme.{u}) (t : X ⟶ U) :=
    (z.app ⟨op X⟩).toFunctor.map ((d.α (op X) t).hom ≫
      (v'.app ⟨op X⟩).toFunctor.map (eqToHom (ht X t)))
  have hk : k₀ ≫ r' = r := hr k₀ (β U (𝟙 U))
  let k : Over.mk r ⟶ Over.mk r' := Over.homMk k₀ hk
  let u : W ⟶ W' := Over.homMk u₀ (by
    rw [← Over.w π', ← Category.assoc, hu, Category.assoc]
    change π.left ≫ k₀ ≫ r' = W.hom
    rw [hk]
    exact Over.w π)
  have hu' : u ≫ π' = π ≫ k := Over.OverMorphism.ext hu
  refine ⟨f, u, k, hf, hu', ?_, huf, hd⟩
  apply frameIsoChartChange (fun T : Over S => G.obj ⟨op T.left⟩)
    (fun T => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩) π a
    (fun T t => ((v ≫ z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩) E hact π'
    (fun T t => ((v' ≫ z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩) E' hact' u k hu'
  intro T t
  refine ⟨(z.app ⟨op T.left⟩).toFunctor.mapIso
    (d.α (op T.left) t.left ≪≫ (v'.app ⟨op T.left⟩).toFunctor.mapIso
      (eqToIso (ht T.left t.left))), ?_⟩
  intro x
  let x' : {x : T ⟶ W' // x ≫ π' = t ≫ k} :=
    ⟨x.val ≫ u, by rw [Category.assoc, hu', ← Category.assoc, x.property]⟩
  let X := op T.left
  let ξ := j.hom.app X x.val.left
  obtain ⟨hξ, ht₀, hsq⟩ := hpt T.left x.val.left
  have hbase : s.1.hom.app X ξ = t.left :=
    ht₀.symm.trans (congrArg CommaMorphism.left x.property)
  haveI : CategoryTheory.IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨X⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} (yoneda.obj S) ⟨X⟩
  have hcomp := chart_change_of_section_points
    (z.app ⟨X⟩).toFunctor (e.app ⟨X⟩).toFunctor (q.app ⟨X⟩).toFunctor
    (v.app ⟨X⟩).toFunctor (v'.app ⟨X⟩).toFunctor (L.app ⟨X⟩).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩))
    (y X) (y' X)
    (fun x => (Y.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩)
    (fun x => (Y'.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩)
    (fun x => ⟨⟨s.1.hom.app X x⟩⟩) (fun x => ⟨⟨s'.1.hom.app X x⟩⟩)
    (fun x => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨X⟩)).app ⟨⟨x⟩⟩)
    (fun x => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s'.2 ⟨X⟩)).app ⟨⟨x⟩⟩)
    (by simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hc X)
    (by simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hc' X) (fun t => ⟨⟨d.φ.hom.app X t.down.as⟩⟩) (fun t => d.α X t.down.as)
    (x := ξ) hξ (f.α X ξ).hom
    (by simpa only [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] using hsq)
    (s := ⟨⟨T.hom⟩⟩) (t := ⟨⟨t.left⟩⟩) (t' := ⟨⟨(t ≫ k).left⟩⟩)
    (congrArg (fun g => ULift.up (Discrete.mk g)) hbase) (ht T.left t.left)
    (E T t x) (E' T (t ≫ k) x') (he T t x) (he' T (t ≫ k) x')
  apply Iso.ext
  exact hcomp

end HodgeAtoms
