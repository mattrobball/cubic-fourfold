module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.essential_image.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.kernel_point.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.refine_lift.api
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

universe u

namespace HodgeAtoms

/-- Transfer of a trivial-automorphism locus from the ambient stack to the slice, for a locus
predicate supplied by the caller. -/
private theorem sliceAut_trivialLocus_aux {S : Scheme.{u}} (X : FppfSliceStack S)
    (Q : ∀ {R : Scheme.{u}}, R.Opens → Prop)
    (hQ : ∀ (R : Scheme.{u}) (v : R ⟶ S)
      {x : (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj
        (.mk (op R))} (γ : x ⟶ x),
      ∃ O : R.Opens, Q O ∧ ∀ (W : Scheme.{u}) (g : W ⟶ R),
        ((Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.map
          g.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range g ⊆ O)
    (V : Over S) {x : X.val.obj ⟨op V⟩} (γ : x ⟶ x) :
    ∃ O : V.left.Opens, Q O ∧ ∀ (b : Over S) (h : b ⟶ V),
      (X.val.map h.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range h.left ⊆ O := by
  obtain ⟨R, v, rfl⟩ := Over.mk_surjective V
  change R ⟶ S at v
  let γ1 := (Stack.inclFibre (F := X.val) R v).map γ
  obtain ⟨O, hQO, hO⟩ := hQ R v γ1
  refine ⟨O, hQO, fun b h => ?_⟩
  obtain ⟨R', v', rfl⟩ := Over.mk_surjective b
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective h
  change R' ⟶ R at f
  change f ≫ v = v' at hf
  subst v'
  refine Iff.trans ?_ (hO R' f)
  change _ ↔ (SliceExtension.pull (F := X.val) f).map γ1 = 𝟙 _
  have e : (SliceExtension.pull (F := X.val) f).map γ1 =
      (Stack.inclFibre (F := X.val) R' (f ≫ v)).map
        ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.map
          γ) := Stack.pull_map_inclFibre f v γ
  constructor
  · intro hγ
    refine e.trans ?_
    exact (congrArg (Stack.inclFibre (F := X.val) R' (f ≫ v)).map hγ).trans
      (CategoryTheory.Functor.map_id _ _)
  · intro hγ
    have h2 : (Stack.inclFibre (F := X.val) R' (f ≫ v)).map
          ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.map
            γ) =
        𝟙 ((Stack.inclFibre (F := X.val) R' (f ≫ v)).obj
          ((X.val.map (Over.homMk f rfl : Over.mk (f ≫ v) ⟶ Over.mk v).op.toLoc).toFunctor.obj
            x)) := e.symm.trans hγ
    exact (Stack.inclFibre (F := X.val) R' (f ≫ v)).map_injective
      (h2.trans (CategoryTheory.Functor.map_id _ _).symm)

/-- In a Deligne-Mumford stack born over a scheme, the arrows of the slice along which an
automorphism becomes trivial are those landing in an open subscheme. -/
private theorem sliceAut_trivialLocus {S : Scheme.{u}} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (V : Over S) {x : X.val.obj ⟨op V⟩} (γ : x ⟶ x) :
    ∃ O : V.left.Opens, ∀ (b : Over S) (h : b ⟶ V),
      (X.val.map h.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range h.left ⊆ O := by
  obtain ⟨O, -, hO⟩ := sliceAut_trivialLocus_aux X (fun {R : Scheme.{u}} _ => True) (by
    intro R v x γ
    obtain ⟨O, hO⟩ := Stack.dmStackAut_trivialLocus hDM γ
    exact ⟨O, trivial, hO⟩) V γ
  exact ⟨O, hO⟩

/-- In a separated Deligne-Mumford stack born over a scheme, the arrows of the slice along which
an automorphism becomes trivial are those landing in an open subscheme which is also closed. -/
private theorem sliceAut_trivialLocus_isClosed {S : Scheme.{u}} (X : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (V : Over S) {x : X.val.obj ⟨op V⟩} (γ : x ⟶ x) :
    ∃ O : V.left.Opens, IsClosed (O : Set V.left) ∧ ∀ (b : Over S) (h : b ⟶ V),
      (X.val.map h.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range h.left ⊆ O :=
  sliceAut_trivialLocus_aux X (fun {R : Scheme.{u}} (O : R.Opens) => IsClosed (O : Set R)) (by
    intro R v x γ
    exact Stack.dmStackAut_trivialLocus_isClosed _ hDM hSep γ) V γ

/-- Transfer of a slice trivial locus along the kernel point to the homotopy fixed locus, for a
locus predicate supplied by the caller. -/
private theorem openLocus_aux
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {i j : TorusReparametrizations T} (a : i ⟶ j) (W : Over S)
    (y : HomotopyFixedFiber j.overTarget A W)
    (Q : ∀ {R : Scheme.{u}}, R.Opens → Prop)
    (hAut : ∀ {V : Over S} {x : X.val.obj ⟨op V⟩} (γ : x ⟶ x),
      ∃ O : V.left.Opens, Q O ∧ ∀ (b : Over S) (h : b ⟶ V),
        (X.val.map h.op.toLoc).toFunctor.map γ = 𝟙 _ ↔ Set.range h.left ⊆ O)
    (hQ : ∀ {R R' : Scheme.{u}} (pr : R ⟶ R'), Flat pr → LocallyOfFinitePresentation pr →
      ∀ {O0 : R.Opens} (hO0closed : IsClosed (pr '' (O0 : Set R)ᶜ)), Q O0 →
      Q ⟨(pr '' (O0 : Set R)ᶜ)ᶜ, hO0closed.isOpen_compl⟩) :
    ∃ O : W.left.Opens, Q O ∧ ∀ (W' : Over S) (g : W' ⟶ W),
      (∃ x : HomotopyFixedFiber i.overTarget A W',
        Nonempty ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 W')).obj x ≅
          (HomotopyFixedFiber.restrict j.overTarget (𝟙 _) j.overTarget (Category.id_comp _)
            A g).obj y)) ↔ Set.range g.left ⊆ O := by
  have := X.property.2
  have : X.val.IsPrestack (Scheme.fppfTopology.over S) := inferInstance
  obtain ⟨V, pr, κ, hfin, hflat, hlfp, hκ, huniv⟩ :=
    TorusReparametrizations.exists_kernel_point_flat a W
  have hτ : (j.overTarget.app (op V)).hom κ = 1 := by
    rw [← TorusReparametrizations.refine_overTarget a]
    exact (congrArg (i.overTarget.app (op V)).hom hκ).trans (map_one _)
  obtain ⟨x0, γ, hγ⟩ := HomotopyFixedFiber.exists_label_automorphism j.overTarget A
    X.property.1 W y (Over.mk pr) κ hτ
  obtain ⟨O0, hQO0, hO0⟩ := hAut (V := V) γ
  have hclosed : IsClosed (pr.left '' (O0 : Set V.left)ᶜ) :=
    pr.left.isClosedMap _ O0.isOpen.isClosed_compl
  refine ⟨⟨(pr.left '' (O0 : Set V.left)ᶜ)ᶜ, hclosed.isOpen_compl⟩,
    hQ pr.left hflat hlfp hclosed hQO0, fun W' g => ?_⟩
  refine (HomotopyFixedFiber.exists_restrict_iso_restrict_iff i.overTarget
    (TorusReparametrizations.refine a) j.overTarget (TorusReparametrizations.refine_overTarget a)
    A X.property.1 (J := Scheme.fppfTopology.over S)
    (fun s => TorusReparametrizations.exists_refine_lift a s) g y).trans ?_
  have crit : (∀ (b : Over W') (k : j.presheaf.obj (op b.left)),
        ((TorusReparametrizations.refine a).app (op b.left)).hom k = 1 →
        ((HomotopyFixedFiber.inclusion j.overTarget A W).obj y).map
          (show (⟨op ((Over.map g).obj b), SingleObj.star (j.presheaf.obj (op b.left))⟩ :
                FixedLabels j.presheaf W) ⟶
              ⟨op ((Over.map g).obj b), SingleObj.star (j.presheaf.obj (op b.left))⟩ from
            ⟨𝟙 (op ((Over.map g).obj b)), k⟩) = 𝟙 _) ↔
      ∀ (b : Over S) (h : b ⟶ V) (β : b ⟶ W'), β ≫ g = h ≫ pr → Set.range h.left ⊆ O0 := by
    constructor
    · intro H b h β hβ
      have hk : ((TorusReparametrizations.refine a).app (op b)).hom
          ((j.presheaf.map h.op).hom κ) = 1 := by
        have e := ConcreteCategory.congr_hom
          ((TorusReparametrizations.refine a).naturality h.op) κ
        rw [GrpCat.comp_apply, GrpCat.comp_apply, hκ, map_one] at e
        exact e
      refine (hO0 b h).1 ?_
      let b' : Over W' := Over.mk β
      let h' : (Over.map g).obj b' ⟶ Over.mk pr := Over.homMk h (by
        change h ≫ pr = β ≫ g
        exact hβ.symm)
      exact (hγ ((Over.map g).obj b') h').1 (H b' _ hk)
    · intro H b k hk
      obtain ⟨h, hh, hhk⟩ := huniv b.left (b.hom ≫ g) k hk
      let h' : (Over.map g).obj b ⟶ Over.mk pr := Over.homMk h (by
        change h ≫ pr = b.hom ≫ g
        exact hh)
      have e := (hγ ((Over.map g).obj b) h').2 ((hO0 b.left h).2 (H b.left h b.hom hh.symm))
      rw [← hhk]
      exact e
  refine crit.trans ?_
  constructor
  · intro H
    rintro _ ⟨w', rfl⟩ ⟨v, hv, e⟩
    obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := g.left) (g := pr.left) w' v e.symm
    let b : Over S := Over.mk (pullback.fst g.left pr.left ≫ W'.hom)
    let β : b ⟶ W' := Over.homMk (pullback.fst g.left pr.left) rfl
    let h : b ⟶ V := Over.homMk (pullback.snd g.left pr.left) (by
      change pullback.snd g.left pr.left ≫ V.hom =
        pullback.fst g.left pr.left ≫ W'.hom
      rw [← Over.w pr, ← Over.w g, ← Category.assoc, ← Category.assoc, pullback.condition])
    exact hv (H b h β (Over.OverMorphism.ext pullback.condition) ⟨z, hz2⟩)
  · intro H b h β hβ
    rintro _ ⟨z, rfl⟩
    by_contra hz
    have hmem : g.left (β.left z) ∈ pr.left '' (O0 : Set V.left)ᶜ := by
      refine ⟨h.left z, hz, ?_⟩
      have e : β.left ≫ g.left = h.left ≫ pr.left := congrArg CommaMorphism.left hβ
      exact (congrArg (fun m : b.left ⟶ W.left => m z) e).symm
    exact H ⟨β.left z, rfl⟩ hmem

/-- The test arrows along which a homotopy fixed object of the refined torus comes from the
coarser torus are those landing in an open subscheme. -/
@[blueprint "torus_fixed_refinement_open_closed_open_locus"]
theorem torusFixedRefinement_openLocus
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    {i j : TorusReparametrizations T} (a : i ⟶ j) (W : Over S)
    (y : HomotopyFixedFiber j.overTarget A W) :
    ∃ O : W.left.Opens, ∀ (W' : Over S) (g : W' ⟶ W),
      (∃ x : HomotopyFixedFiber i.overTarget A W',
        Nonempty ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 W')).obj x ≅
          (HomotopyFixedFiber.restrict j.overTarget (𝟙 _) j.overTarget (Category.id_comp _)
            A g).obj y)) ↔ Set.range g.left ⊆ O := by
  obtain ⟨O, -, hO⟩ := openLocus_aux X A a W y (fun {R : Scheme.{u}} _ => True) (by
    intro V x γ
    obtain ⟨O, hO⟩ := sliceAut_trivialLocus X hDM V γ
    exact ⟨O, trivial, hO⟩) (by
    intro R R' pr _ _ O0 _ _
    trivial)
  exact ⟨O, hO⟩

/-- The test arrows along which a homotopy fixed object of the refined torus comes from the
coarser torus are those landing in an open subscheme which is also closed, when the stack is
separated over the base. -/
@[blueprint "torus_fixed_refinement_open_closed_open_locus_isClosed"]
theorem torusFixedRefinement_openLocus_isClosed
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    {i j : TorusReparametrizations T} (a : i ⟶ j) (W : Over S)
    (y : HomotopyFixedFiber j.overTarget A W) :
    ∃ O : W.left.Opens, IsClosed (O : Set W.left) ∧ ∀ (W' : Over S) (g : W' ⟶ W),
      (∃ x : HomotopyFixedFiber i.overTarget A W',
        Nonempty ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 W')).obj x ≅
          (HomotopyFixedFiber.restrict j.overTarget (𝟙 _) j.overTarget (Category.id_comp _)
            A g).obj y)) ↔ Set.range g.left ⊆ O :=
  openLocus_aux X A a W y (fun {R : Scheme.{u}} (O : R.Opens) => IsClosed (O : Set R)) (by
    intro V x γ
    exact sliceAut_trivialLocus_isClosed X hDM hSep V γ) (by
    intro R R' pr hflat hlfp O0 _ hO0
    haveI : Flat pr := hflat
    haveI : LocallyOfFinitePresentation pr := hlfp
    exact (pr.isOpenMap _ hO0.isOpen_compl).isClosed_compl)

end HodgeAtoms
