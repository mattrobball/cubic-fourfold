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
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.lam_chart_change
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false


set_option backward.isDefEq.respectTransparency.types false

/-- Changes of Cartesian charts for a common lift induce equivariant
scheme maps between their compatible torsor presentations. -/
theorem exists_equivariant_chart_change {S U U' : Scheme.{u}}
    (H : Over S) [GrpObj H] (r : U ⟶ S) (r' : U' ⟶ S)
    (a : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (b : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk r))
    (b' : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk r'))
    {P Z : StackInGroupoids.{u}} (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (v' : (schemeStack U').toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hv' : IsRepresentableWith (HoldsViaSome @Etale) v')
    (W W' : Over S) (π : W ⟶ Over.mk r) (π' : W' ⟶ Over.mk r')
    [ModObj H W] [ModObj H W'] [IsFppfGTorsor (G := H) π] [IsFppfGTorsor (G := H) π']
    (Y Y' : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (j : yoneda.obj W.left ≅ Y.V.obj) (j' : yoneda.obj W'.left ≅ Y'.V.obj) :
    let V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, v, hv⟩
    let V' : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U', v', hv'⟩
    let F := quotientSlice H (Over.mk (𝟙 S))
    let G := sliceExtension F
    ∀ (z : Z.toSchPseudofunctor ⟶ G) (e : (schemeStack S).toSchPseudofunctor ⟶ G)
      (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
      (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
      (s : (sectionPairPresheaf q V hZ hP).obj (op Y))
      (s' : (sectionPairPresheaf q V' hZ hP).obj (op Y')),
    let good (U : Scheme.{u}) (r : U ⟶ S)
        (b : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk r))
        (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
        (W₀ : Over S) (π₀ : W₀ ⟶ Over.mk r) [ModObj H W₀]
        [hT : IsFppfGTorsor (G := H) π₀]
        (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
        (j : yoneda.obj W₀.left ≅ Y.V.obj)
        (s : (sectionPairPresheaf q ⟨AlgSpace.ofScheme.obj U, v, hv⟩ hZ hP).obj (op Y)) : Prop :=
      j.hom ≫ s.1.hom = yoneda.map π₀.left ∧
      ∃ (y : ∀ X : Scheme.{u}ᵒᵖ, Y.V.obj.obj X → twoFiberProduct.Fiber.{u+1,u} q v X)
         (l : ∀ {T : Scheme.{u}} (p : T ⟶ S),
           (G.map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
             (e.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)
         (k : ∀ {T : Scheme.{u}} (t : T ⟶ U),
           (G.map t.op.toLoc).toFunctor.obj (SliceExtension.mk r b) ≅
             ((v ≫ z).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩),
         (∀ (X : Scheme.{u}ᵒᵖ) (x : Y.V.obj.obj X),
           ∃ (h₁ : (y X x).snd = ⟨⟨s.1.hom.app X x⟩⟩)
             (h₂ : (y X x).fst = (Y.v.app ⟨X⟩).toFunctor.obj ⟨⟨x⟩⟩),
             (s.2.hom.as.app ⟨X⟩).toNatTrans.app ⟨⟨x⟩⟩ =
               (v.app ⟨X⟩).toFunctor.map (eqToHom h₁.symm) ≫ (y X x).iso.inv ≫
                 (q.app ⟨X⟩).toFunctor.map (eqToHom h₂)) ∧
         ∀ (T : Over S) (t : T ⟶ Over.mk r),
           let p : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
           let C : QuotientStackObj H (Over.mk (𝟙 S)) T := (F.map t.op.toLoc).toFunctor.obj b
           ∃ (A : QuotientStackObj H (Over.mk (𝟙 S)) T)
             (c : (F.map p.op.toLoc).toFunctor.obj a ≅ A)
             (i : {x : T ⟶ W₀ // x ≫ π₀ = t} → QuotientStackHom A C),
             letI := C.act
             Function.Injective i ∧
             (∀ (x : {x : T ⟶ W₀ // x ≫ π₀ = t}) (g : T ⟶ H), (i ⟨g • x.val, by
               rw [Hom.smul_def, Category.assoc, hT.actOver, lift_snd_assoc, x.property]⟩).u =
                 (A.π ≫ g) • (i x).u) ∧
             ∀ x : {x : T ⟶ W₀ // x ≫ π₀ = t},
               let X := op T.left
               let y := y X (j.hom.app X x.val.left)
               let u₀ := (L.app ⟨X⟩).toFunctor.obj y.fst
               let θ₀ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨X⟩)
               ∃ m : (G.map T.hom.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
                   (G.map t.left.op.toLoc).toFunctor.obj (SliceExtension.mk r b),
                 m.hom = lam (F := F) (x₁ := a) (x₂ := b) p t (c.hom ≫ i x) ∧
                 (⟨u₀.snd, y.snd, ((z.app ⟨X⟩).toFunctor.mapIso
                   (y.iso.symm ≪≫ θ₀.app y.fst) ≪≫ u₀.iso).symm⟩ :
                   twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) X) =
                     ⟨⟨⟨T.hom⟩⟩, ⟨⟨t.left⟩⟩, (l T.hom).symm ≪≫ m ≪≫ k t.left⟩
    good U r b v hv W π Y j s → good U' r' b' v' hv' W' π' Y' j' s' →
    Function.Bijective (fun f : Y ⟶ Y' => (sectionPairPresheaf q V' hZ hP).map f.op s') →
    ∀ d : V ⟶ V', ∃ (f : Y ⟶ Y') (u : W ⟶ W') (k : Over.mk r ⟶ Over.mk r'),
      (sectionPairPresheaf q V' hZ hP).map f.op s' =
        ((sectionPairFunctor q hZ hP).map d).hom.app (op Y) s ∧
      u ≫ π' = π ≫ k ∧ IsModHom H u ∧
      yoneda.map u.left ≫ j'.hom = j.hom ≫ f.φ.hom ∧ yoneda.map k.left = d.φ.hom := by
  intro V V' F G z e L θ s s' good h h' hs' d
  obtain ⟨hj, y, l, m, hc, hi⟩ := h
  obtain ⟨hj', y', l', m', hc', hi'⟩ := h'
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
  have hk : k₀ ≫ r' = r := by
    have he : (𝟙 U) ≫ r = (𝟙 U ≫ k₀) ≫ r' := SliceExtension.g_eq_of_hom
      ((m (𝟙 U)).hom ≫ β U (𝟙 U) ≫ (m' (𝟙 U ≫ k₀)).inv)
    simpa only [Category.id_comp] using he.symm
  let k : Over.mk r ⟶ Over.mk r' := Over.homMk k₀ hk
  let u : W ⟶ W' := Over.homMk u₀ (by
    rw [← Over.w π', ← Category.assoc, hu, Category.assoc]
    change π.left ≫ k₀ ≫ r' = W.hom
    rw [hk]
    exact Over.w π)
  have hu' : u ≫ π' = π ≫ k := Over.OverMorphism.ext hu
  refine ⟨f, u, k, hf, hu', ?_, huf, hd⟩
  apply isModHom_of_lam_chart_change (P := Over.mk (𝟙 S)) π π' u k hu'
  intro T t
  obtain ⟨A, c, i, -, hact, he⟩ := hi T t
  obtain ⟨A', c', i', hinj, hact', he'⟩ := hi' T (t ≫ k)
  let p : T ⟶ Over.mk (𝟙 S) := Over.homMk T.hom (Category.comp_id _)
  refine ⟨a, b, b', p, t, t ≫ k, A, A', c, c',
    (l' T.hom).hom ≫ (l T.hom).inv,
    (m t.left).hom ≫ β T.left t.left ≫ (m' (t ≫ k).left).inv,
    i, i', hinj, hact, hact', ?_⟩
  intro x
  let x' : {x : T ⟶ W' // x ≫ π' = t ≫ k} :=
    ⟨x.val ≫ u, by rw [Category.assoc, hu', ← Category.assoc, x.property]⟩
  obtain ⟨I, hI, hpoint⟩ := he x
  obtain ⟨I', hI', hpoint'⟩ := he' x'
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
    ((l T.hom).symm ≪≫ I ≪≫ m t.left) ((l' T.hom).symm ≪≫ I' ≪≫ m' (t ≫ k).left)
    hpoint hpoint'
  rw [← hI, ← hI']
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id, β] using
    congrArg (fun g => (l' T.hom).hom ≫ g ≫ (m' (t ≫ k).left).inv) hcomp

end HodgeAtoms.Stack
