module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.of_slice_map_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.open_locus
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- Two functors presented as conjugates by shrunk morphism types have the same essential
fibres as the functors they present. -/
private theorem shrinkHoms_essImage_iff.{w, v, u'} {X Y Z : Cat.{w, u'}}
    {E₁ E₂ E₃ : Type u'} [Category.{v} E₁] [Category.{v} E₂] [Category.{v} E₃]
    [LocallySmall.{w} E₁] [LocallySmall.{w} E₂] [LocallySmall.{w} E₃]
    (hX : X = Cat.of (ShrinkHoms.{u'} E₁)) (hY : Y = Cat.of (ShrinkHoms.{u'} E₂))
    (hZ : Z = Cat.of (ShrinkHoms.{u'} E₃)) (α : X ⟶ Y) (β : Z ⟶ Y)
    (R : E₁ ⥤ E₂) (Q : E₃ ⥤ E₂)
    (hα : HEq α (((ShrinkHoms.equivalence.{w} E₁).inverse ⋙ R ⋙
      (ShrinkHoms.equivalence.{w} E₂).functor).toCatHom))
    (hβ : HEq β (((ShrinkHoms.equivalence.{w} E₃).inverse ⋙ Q ⋙
      (ShrinkHoms.equivalence.{w} E₂).functor).toCatHom))
    (y : Z) :
    (∃ x : X, Nonempty (α.toFunctor.obj x ≅ β.toFunctor.obj y)) ↔
      ∃ x : E₁, Nonempty (R.obj x ≅
        Q.obj ((ShrinkHoms.equivalence.{w} E₃).inverse.obj ((eqToHom hZ).toFunctor.obj y))) := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨(ShrinkHoms.equivalence.{w} E₁).inverse.obj x,
      ⟨(ShrinkHoms.equivalence.{w} E₂).functor.preimageIso e⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨(ShrinkHoms.equivalence.{w} E₁).functor.obj x,
      ⟨(ShrinkHoms.equivalence.{w} E₂).functor.mapIso e⟩⟩

/-- A functor presented as a conjugate of a faithful functor by shrunk morphism types is
faithful. -/
private theorem shrinkHoms_faithful.{w, v, u'} {X Y : Cat.{w, u'}}
    {E₁ E₂ : Type u'} [Category.{v} E₁] [Category.{v} E₂]
    [LocallySmall.{w} E₁] [LocallySmall.{w} E₂]
    (hX : X = Cat.of (ShrinkHoms.{u'} E₁)) (hY : Y = Cat.of (ShrinkHoms.{u'} E₂))
    (α : X ⟶ Y) (R : E₁ ⥤ E₂) [R.Faithful]
    (hα : HEq α (((ShrinkHoms.equivalence.{w} E₁).inverse ⋙ R ⋙
      (ShrinkHoms.equivalence.{w} E₂).functor).toCatHom)) :
    α.toFunctor.Faithful := by
  subst hX hY
  obtain rfl := eq_of_heq hα
  change ((ShrinkHoms.equivalence.{w} E₁).inverse ⋙ R ⋙
    (ShrinkHoms.equivalence.{w} E₂).functor).Faithful
  infer_instance

/-- The refinement transitions of the homotopy fixed stack diagram are faithful on every
fibre. -/
private theorem sliceFaithful
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j)
    (U : (Over S)ᵒᵖ) :
    ((D.diagram.map ⟨a⟩).hom.app ⟨U⟩).toFunctor.Faithful := by
  obtain ⟨U⟩ := U
  have : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A U)
  have : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate j.overTarget A U)
  have : (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
      j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).Faithful := by
    have : (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
        j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
          HomotopyFixedFiber.evaluate j.overTarget A U).Faithful := by
      rw [HomotopyFixedFiber.restrict_comp_evaluate]
      infer_instance
    exact Functor.Faithful.of_comp _ (HomotopyFixedFiber.evaluate j.overTarget A U)
  exact shrinkHoms_faithful (D.fiber_eq i U) (D.fiber_eq j U) _ _ (D.refine a U)

/-- A representable open immersion has flat projections, locally of finite presentation. -/
private theorem flatFp_of_representableOpenImmersion {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} (hf : Stack.representableOpenImmersion G F f) :
    Stack.IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf
      (fun _ _ g => Flat g ∧ LocallyOfFinitePresentation g) q) f := by
  have hf' : Stack.IsRepresentableWith (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
    IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) f := hf
  refine ⟨hf'.1, hf'.2.1, fun T t => ?_⟩
  obtain ⟨R, U, e, ho⟩ := hf'.2.2 T t
  refine ⟨R, ?_⟩
  have hmap : R.toBase = e.hom ≫ yoneda.map (yoneda.preimage (e.inv ≫ R.toBase)) := by
    rw [yoneda.map_preimage, e.hom_inv_id_assoc]
  have h1 : MorphismProperty.presheaf @IsOpenImmersion
      (yoneda.map (yoneda.preimage (e.inv ≫ R.toBase))) :=
    MorphismProperty.relative_map (F := yoneda) ho
  have h2 := MorphismProperty.relative_monotone (F := yoneda)
    (P := @IsOpenImmersion)
    (P' := fun _ _ g => Flat g ∧ LocallyOfFinitePresentation g)
    (fun _ _ g (hg : IsOpenImmersion g) => ⟨inferInstance, inferInstance⟩) _ h1
  rw [hmap]
  exact (MorphismProperty.RespectsIso.precomp (MorphismProperty.presheaf
    (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) e.hom _) h2

/-- For every test scheme, the base change of a refinement transition has unique morphisms over
the test scheme, and the maps to the test scheme over which it has a point are those landing in
an open subscheme satisfying the given locus predicate. -/
@[blueprint "torus_fixed_refinement_open_closed_exists_locus"]
theorem torusFixedRefinement_exists_locus
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j)
    (Q : ∀ {R : Scheme.{u}}, R.Opens → Prop)
    (hQ : ∀ (W : Over S) (y : HomotopyFixedFiber j.overTarget A W),
      ∃ O : W.left.Opens, Q O ∧ ∀ (W' : Over S) (g : W' ⟶ W),
        (∃ x : HomotopyFixedFiber i.overTarget A W',
          Nonempty ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 W')).obj x ≅
            (HomotopyFixedFiber.restrict j.overTarget (𝟙 _) j.overTarget (Category.id_comp _)
              A g).obj y)) ↔ Set.range g.left ⊆ O) :
    let F := D.diagram.obj ⟨i⟩
    let G := D.diagram.obj ⟨j⟩
    let r := Classical.choose (Stack.StackOver.ofSlice_map_exists
      F.property.1 G.property.1 F.property.2 G.property.2
      (D.diagram.map ⟨a⟩).hom)
    ∀ (T₀ : Scheme.{u}) (t : (Stack.schemeStack T₀).toSchPseudofunctor.StrongTrans
        (Stack.StackOver.ofSlice G.val G.property.1 G.property.2).X.toSchPseudofunctor),
      ∃ O : T₀.Opens, Q O ∧
        (∀ (V : Scheme.{u})
            (z z' : (Stack.twoFibreProductStack r.left t).toSchPseudofunctor.obj ⟨op V⟩),
          (Pseudofunctor.ofPresheaf.objEquiv (op V)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left t).app ⟨op V⟩).toFunctor.obj z) :
              V ⟶ T₀) =
            Pseudofunctor.ofPresheaf.objEquiv (op V)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left t).app ⟨op V⟩).toFunctor.obj z') →
            Nonempty (Unique (z ⟶ z'))) ∧
        ∀ (V : Scheme.{u}) (a : V ⟶ T₀),
          (∃ z : (Stack.twoFibreProductStack r.left t).toSchPseudofunctor.obj ⟨op V⟩,
            (Pseudofunctor.ofPresheaf.objEquiv (op V)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left t).app ⟨op V⟩).toFunctor.obj z) :
                V ⟶ T₀) = a) ↔ Set.range a ⊆ O := by
  intro F G r
  obtain ⟨e, he⟩ := Classical.choose_spec (Stack.StackOver.ofSlice_map_exists
    F.property.1 G.property.1 F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom)
  have hfull : ∀ b : Scheme.{u}ᵒᵖ, (r.left.app ⟨b⟩).toFunctor.Full := fun b =>
    Stack.StackOver.ofSlice_map_full _ _ _ _ _
      (torusFixedRefinement_sliceFull X A D a) r e he b
  have hfaith : ∀ b : Scheme.{u}ᵒᵖ, (r.left.app ⟨b⟩).toFunctor.Faithful := fun b =>
    Stack.ofSlice_map_faithful F.property.1 G.property.1 F.property.2 G.property.2
      (D.diagram.map ⟨a⟩).hom (sliceFaithful X A D a) r e b
  intro T₀ t
  let y0 := (t.app ⟨op T₀⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (op T₀)).symm (𝟙 T₀))
  change (totalProj G.val).Fiber T₀ at y0
  obtain ⟨g0, y1, hy⟩ : ∃ (g0 : T₀ ⟶ S) (y1 : G.val.obj ⟨op (Over.mk g0)⟩),
      SliceExtension.mk (F := G.val) g0 y1 = y0 :=
    ⟨_, _, SliceExtension.mk_eta y0⟩
  let W : Over S := Over.mk g0
  have : (HomotopyFixedFiber.evaluate j.overTarget A W).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 W
  have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A W) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate j.overTarget A W)
  let y : HomotopyFixedFiber j.overTarget A W :=
    (ShrinkHoms.equivalence _).inverse.obj ((eqToHom (D.fiber_eq j W)).toFunctor.obj y1)
  obtain ⟨O, hQO, hO⟩ := hQ W y
  refine ⟨O, hQO, fun V z z' hz => ?_, fun V α => ?_⟩
  · have := hfull (op V)
    have := hfaith (op V)
    let s : z.snd ⟶ z'.snd := Pseudofunctor.ofPresheaf.homMk hz
    let φ : z.fst ⟶ z'.fst := (r.left.app ⟨op V⟩).toFunctor.preimage
      (z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv)
    let m : z ⟶ z' := ⟨φ, s, by
      rw [show (r.left.app ⟨op V⟩).toFunctor.map φ =
          z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv from
        (r.left.app ⟨op V⟩).toFunctor.map_preimage _]
      rw [Category.assoc]
      refine congrArg (z.iso.hom ≫ ·) ?_
      calc ((t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv) ≫ z'.iso.hom
          = (t.app ⟨op V⟩).toFunctor.map s ≫ (z'.iso.inv ≫ z'.iso.hom) :=
            Category.assoc _ _ _
        _ = (t.app ⟨op V⟩).toFunctor.map s :=
            (congrArg ((t.app ⟨op V⟩).toFunctor.map s ≫ ·) z'.iso.inv_hom_id).trans
              (Category.comp_id _)⟩
    refine ⟨⟨⟨m⟩, fun n => ?_⟩⟩
    have hs : n.snd = m.snd := Discrete.hom_eq
    refine Limits.CategoricalPullback.hom_ext
      ((r.left.app ⟨op V⟩).toFunctor.map_injective ?_) hs
    refine (cancel_mono z'.iso.hom).1 ?_
    refine n.w.trans (Eq.trans ?_ m.w.symm)
    rw [hs]
  · let s := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T₀) (op V)).symm α
    let g1 : V ⟶ S := α ≫ g0
    let g : Over.mk g1 ⟶ W := Over.homMk α rfl
    let w := (G.val.map g.op.toLoc).toFunctor.obj y1
    have htα : Nonempty ((t.app ⟨op V⟩).toFunctor.obj s ≅
        (Stack.inclFibre (F := G.val) V g1).obj w) := by
      have hs : s = ((Stack.schemeStack T₀).toSchPseudofunctor.map α.op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op T₀)).symm (𝟙 T₀)) := by
        refine (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective ?_
        change α = α ≫ 𝟙 T₀
        rw [Category.comp_id]
      have h2 : (SliceExtension.pull (F := G.val) α).obj y0 =
          (Stack.inclFibre (F := G.val) V g1).obj w := by
        rw [← hy]
        exact (Stack.pullObj_mk (F := G.val) g y1).symm
      refine ⟨eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj hs) ≪≫
        (Cat.Hom.toNatIso (t.naturality α.op.toLoc)).app _ ≪≫ eqToIso h2⟩
    obtain ⟨eα⟩ := htα
    have step1 : (∃ z : (Stack.twoFibreProductStack r.left t).toSchPseudofunctor.obj ⟨op V⟩,
          (Pseudofunctor.ofPresheaf.objEquiv _
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left t).app
              ⟨op V⟩).toFunctor.obj z) : V ⟶ T₀) = α) ↔
        ∃ x : F.val.obj ⟨op (Over.mk g1)⟩,
          Nonempty (((D.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g1)⟩).toFunctor.obj x ≅ w) := by
      constructor
      · rintro ⟨z, hz⟩
        have hzs : z.snd = s := (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hz
        let x0 := z.fst
        change (totalProj F.val).Fiber V at x0
        obtain ⟨g2, x1, hx⟩ : ∃ (g2 : V ⟶ S) (x1 : F.val.obj ⟨op (Over.mk g2)⟩),
            (Stack.inclFibre (F := F.val) V g2).obj x1 = x0 :=
          ⟨_, _, SliceExtension.mk_eta x0⟩
        obtain ⟨c⟩ := Stack.nonempty_inclFibre_iso_of_comparison F.property.1 G.property.1
          F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom r e he V g2 x1
        have E : (Stack.inclFibre (F := G.val) V g2).obj
              (((D.diagram.map ⟨a⟩).hom.app ⟨op (Over.mk g2)⟩).toFunctor.obj x1) ≅
            (Stack.inclFibre (F := G.val) V g1).obj w :=
          c.symm ≪≫ eqToIso (congrArg (r.left.app ⟨op V⟩).toFunctor.obj hx) ≪≫ z.iso ≪≫
            eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj hzs) ≪≫ eα
        have hg : g2 = g1 := Stack.eq_of_inclFibre_iso E
        subst g2
        exact ⟨x1, ⟨(Stack.inclFibre (F := G.val) V g1).preimageIso E⟩⟩
      · rintro ⟨x, ⟨c0⟩⟩
        obtain ⟨c⟩ := Stack.nonempty_inclFibre_iso_of_comparison F.property.1 G.property.1
          F.property.2 G.property.2 (D.diagram.map ⟨a⟩).hom r e he V g1 x
        refine ⟨⟨(Stack.inclFibre (F := F.val) V g1).obj x, s,
          c ≪≫ (Stack.inclFibre (F := G.val) V g1).mapIso c0 ≪≫ eα.symm⟩, ?_⟩
        exact Equiv.apply_symm_apply _ _
    refine step1.trans (Iff.trans ?_ (hO (Over.mk g1) g))
    have : (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk g1)).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 _
    have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A (Over.mk g1)) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A _)
    have : (HomotopyFixedFiber.evaluate j.overTarget A (Over.mk g1)).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 _
    have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A (Over.mk g1)) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate j.overTarget A _)
    exact shrinkHoms_essImage_iff (D.fiber_eq i (Over.mk g1)) (D.fiber_eq j (Over.mk g1))
      (D.fiber_eq j W) _ _ _ _ (D.refine a (Over.mk g1)) (D.restrict j g) y1

/-- Refining a split torus reparametrization gives a flat map of stages, locally of finite presentation. -/
@[blueprint "torus_fixed_refinement_open_closed_flat_fp"]
theorem torusFixedRefinement_flatFp
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLfp :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∃ U : Stack.SmoothAtlas X₀.X.toSchPseudofunctor,
        LocallyOfFinitePresentation (X₀.str
          ((U.map.app ⟨op U.U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩))))
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j) :
    let F := D.diagram.obj ⟨i⟩
    let G := D.diagram.obj ⟨j⟩
    let r := Classical.choose (Stack.StackOver.ofSlice_map_exists
      F.property.1 G.property.1 F.property.2 G.property.2
      (D.diagram.map ⟨a⟩).hom)
    Stack.IsRepresentableWith (fun _ _ q =>
      MorphismProperty.presheaf (fun _ _ g =>
        AlgebraicGeometry.Flat g ∧ AlgebraicGeometry.LocallyOfFinitePresentation g) q) r.left := by
  intro F G r
  refine flatFp_of_representableOpenImmersion ?_
  refine Stack.representableOpenImmersion_of_fibres r.left fun T₀ t => ?_
  obtain ⟨O, -, huniq, himg⟩ := torusFixedRefinement_exists_locus X A D a
    (fun {R : Scheme.{u}} _ => True) (by
    intro W y
    obtain ⟨O, hO⟩ := torusFixedRefinement_openLocus X A hDM a W y
    exact ⟨O, trivial, hO⟩) T₀ t
  exact ⟨O, huniq, himg⟩

end HodgeAtoms
