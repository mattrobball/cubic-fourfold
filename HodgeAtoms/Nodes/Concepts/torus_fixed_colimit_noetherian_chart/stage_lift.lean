module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Conj
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.label_torsion.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.essential_image.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.refine_lift.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.aut_trivial_locus_isClosed

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Reading a functor presented with shrunk homs on objects and lifting
objects of its essential image back to the presentation. -/
theorem shrinkHoms_transport.{w,v,z} {B D : Cat.{w,z}}
    {C E : Type z} [Category.{v} C] [Category.{v} E]
    [LocallySmall.{w} C] [LocallySmall.{w} E]
    (hB : B = Cat.of (ShrinkHoms C)) (hD : D = Cat.of (ShrinkHoms E))
    (f : B ⟶ D) (g : C ⥤ E)
    (h : HEq f (((ShrinkHoms.equivalence.{w} C).inverse ⋙ g ⋙
      (ShrinkHoms.equivalence.{w} E).functor).toCatHom)) :
    (∀ x : B, (ShrinkHoms.equivalence.{w} E).inverse.obj
      ((eqToHom hD).toFunctor.obj (f.toFunctor.obj x)) =
      g.obj ((ShrinkHoms.equivalence.{w} C).inverse.obj ((eqToHom hB).toFunctor.obj x))) ∧
    (∀ y : D, g.essImage ((ShrinkHoms.equivalence.{w} E).inverse.obj
      ((eqToHom hD).toFunctor.obj y)) → f.toFunctor.essImage y) := by
  subst B D
  obtain rfl := eq_of_heq h
  refine ⟨fun x => rfl, ?_⟩
  rintro y ⟨x, ⟨e⟩⟩
  exact ⟨(ShrinkHoms.equivalence.{w} C).functor.obj x,
    ⟨(ShrinkHoms.equivalence.{w} E).functor.mapIso e⟩⟩

variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
  (D : TorusFixedDiagram X A)

/-- The torsion bound on the chart applies to the evaluations of every
restriction of a stage object over that chart. -/
theorem TorusFixedDiagram.restricted_end_bound
    {U : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U)
      (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (N : ℕ) (hb : ∀ (V : Scheme.{u}) (p : V ⟶ U)
      (γ : End ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨p⟩⟩)) (m : ℕ), 0 < m →
      γ ^ m = 1 → γ ^ N = 1)
    (j : TorusReparametrizations T) (W : Over S)
    (z : (D.diagram.obj ⟨j⟩).val.obj ⟨op W⟩) (w : W.left ⟶ U)
    (hz : Nonempty (((D.stageToOriginalOver j).left.app ⟨op W.left⟩).toFunctor.obj
        ((inclFibre (F := (D.diagram.obj ⟨j⟩).val) W.left W.hom).obj z) ≅
          (t.app ⟨op W.left⟩).toFunctor.obj ⟨⟨w⟩⟩))
    (V : Over S) (p : V ⟶ W) :
    let z' := ((D.diagram.obj ⟨j⟩).val.map p.op.toLoc).toFunctor.obj z
    let x := ((D.forget.leg j).hom.app ⟨op V⟩).toFunctor.obj z'
    ∀ (γ : End x) (m : ℕ), 0 < m → γ ^ m = 1 → γ ^ N = 1 := by
  intro z' x γ m hm hγ
  let Y := D.diagram.obj ⟨j⟩
  let f := (D.stageToOriginalOver j).left
  let I := inclFibre (F := X.val) V.left V.hom
  let B := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
  obtain ⟨e⟩ := hz
  obtain ⟨c, hc⟩ := StackOver.ofSliceMap_comparison Y.property.1 X.property.1
    Y.property.2 X.property.2 (D.forget.leg j).hom
  have he : Nonempty ((f.app ⟨op V.left⟩).toFunctor.obj
      ((inclFibre (F := Y.val) V.left V.hom).obj z') ≅ I.obj x) := by
    unfold f
    rw [D.stageToOriginalOver_eq]
    exact nonempty_inclFibre_iso_of_comparison Y.property.1 X.property.1
      Y.property.2 X.property.2 (D.forget.leg j).hom _ c hc V.left V.hom z'
  obtain ⟨d⟩ := he
  let i : I.obj x ≅ (t.app ⟨op V.left⟩).toFunctor.obj ⟨⟨p.left ≫ w⟩⟩ :=
    d.symm ≪≫ (f.app ⟨op V.left⟩).toFunctor.mapIso
      (eqToIso (pullObj_mk (F := Y.val) (w₁ := W.hom) p z)) ≪≫
      (Cat.Hom.toNatIso (f.naturality p.left.op.toLoc)).app _ ≪≫
      (B.map p.left.op.toLoc).toFunctor.mapIso e ≪≫
      ((Cat.Hom.toNatIso (t.naturality p.left.op.toLoc)).app ⟨⟨w⟩⟩).symm
  have transfer {C E : Type (u+1)} [Category.{u} C] [Category.{u} E]
      (J : C ⥤ E) [J.Faithful] {c : C} {b : E} (e : J.obj c ≅ b)
      (h : ∀ (δ : End b) (n : ℕ), 0 < n → δ ^ n = 1 → δ ^ N = 1)
      (g : End c) (hg : g ^ m = 1) : g ^ N = 1 := by
    have he := h (e.conj (J.mapEnd c g)) m hm (by
      rw [← map_pow, ← map_pow, hg, map_one, map_one])
    rw [← map_pow, ← map_pow, ← map_one e.conj, e.conj.injective.eq_iff,
      ← map_one (J.mapEnd c)] at he
    exact End.ext (J.map_injective (congrArg End.asHom he))
  exact transfer I i (hb V.left (p.left ≫ w)) γ hγ

/-- Kernel labels act trivially if their roots have finite order and the
evaluation of every restriction satisfies the corresponding exponent bound. -/
theorem TorusFixedDiagram.lift_of_kernel_roots
    (hDM : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : SpaceRep a b, IsSeparatedHom P.isomToBase)
    {i j : TorusReparametrizations T} (a : i ⟶ j) (N : ℕ)
    (hr : ∀ (V : Over S) (k : j.presheaf.obj (op V)),
      ((TorusReparametrizations.refine a).app (op V)).hom k = 1 →
      ∀ v : V.left, ∃ (L : Over S) (p : L ⟶ V), v ∈ Set.range p.left ∧
        ∃ l : j.presheaf.obj (op L), l ^ N = (j.presheaf.map p.op).hom k ∧
          (j.overTarget.app (op L)).hom l = 1 ∧ ∃ m : ℕ, 0 < m ∧ l ^ m = 1)
    (W : Over S) (z : (D.diagram.obj ⟨j⟩).val.obj ⟨op W⟩)
    (hb : ∀ (V : Over S) (p : V ⟶ W),
      let z' := ((D.diagram.obj ⟨j⟩).val.map p.op.toLoc).toFunctor.obj z
      let x := ((D.forget.leg j).hom.app ⟨op V⟩).toFunctor.obj z'
      ∀ (γ : End x) (m : ℕ), 0 < m → γ ^ m = 1 → γ ^ N = 1) :
    ((D.diagram.map ⟨a⟩).hom.app ⟨op W⟩).toFunctor.essImage z := by
  have := X.property.2
  have : X.val.IsPrestack (Scheme.fppfTopology.over S) := inferInstance
  let hf (s : TorusReparametrizations T) (V : Over S) :
      (HomotopyFixedFiber.evaluate s.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  let small (s : TorusReparametrizations T) (V : Over S) :
      LocallySmall.{u} (HomotopyFixedFiber s.overTarget A V) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
  let y : HomotopyFixedFiber j.overTarget A W :=
    (ShrinkHoms.equivalence _).inverse.obj ((eqToHom (D.fiber_eq j W)).toFunctor.obj z)
  apply (shrinkHoms_transport (D.fiber_eq i W) (D.fiber_eq j W) _
    (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
      j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 W)) (D.refine a W)).2 z
  have crit := HomotopyFixedFiber.exists_restrict_iso_restrict_iff i.overTarget
    (TorusReparametrizations.refine a) j.overTarget (TorusReparametrizations.refine_overTarget a)
    A X.property.1 (J := Scheme.fppfTopology.over S)
    (fun s => TorusReparametrizations.exists_refine_lift a s) (𝟙 W) y
  rw [HomotopyFixedFiber.restrict_id] at crit
  apply crit.mpr
  intro b k hk
  let c := (Over.map (𝟙 W)).obj b
  have ht : (j.overTarget.app (op b.left)).hom k = 1 := by
    rw [← TorusReparametrizations.refine_overTarget a]
    exact (congrArg (i.overTarget.app (op b.left)).hom hk).trans (map_one _)
  obtain ⟨x₀, γ, hγ⟩ := HomotopyFixedFiber.exists_label_automorphism
    j.overTarget A X.property.1 W y c k ht
  obtain ⟨O, -, hO⟩ := sliceAut_trivialLocus_isClosed_of_sepDiag X hDM hSep c.left γ
  have hwhole : Set.range (𝟙 c.left : c.left ⟶ c.left).left ⊆ O := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨V, p, hv, l, hl, h1, m, hm, hm'⟩ := hr b.left k hk v
    let d : Over W := Over.mk (p ≫ c.hom)
    let q : d ⟶ c := Over.homMk p rfl
    let z' := ((D.diagram.obj ⟨j⟩).val.map d.hom.op.toLoc).toFunctor.obj z
    let x := ((D.forget.leg j).hom.app ⟨op d.left⟩).toFunctor.obj z'
    have hx : (actionFiberInclusion A d.left).obj x =
        ((HomotopyFixedFiber.inclusion j.overTarget A W).obj y).obj
          ⟨op d, SingleObj.star (j.presheaf.obj (op d.left))⟩ := by
      have he := (shrinkHoms_transport (D.fiber_eq j W) (D.fiber_eq j d.left) _
        (HomotopyFixedFiber.restrict j.overTarget (𝟙 _) j.overTarget
          (Category.id_comp _) A d.hom) (D.restrict j d.hom)).1 z
      have ev := CategoryTheory.Functor.congr_obj (D.evaluate j d.left)
        ((eqToHom (D.fiber_eq j d.left)).toFunctor.obj z')
      have cancel : ∀ {B C : Cat.{u,u+1}} (e : B = C) (x : B),
          (eqToHom e.symm).toFunctor.obj ((eqToHom e).toFunctor.obj x) = x := by
        rintro B _ rfl x
        rfl
      simp only [Functor.comp_obj, cancel] at ev
      exact ev.trans ((congrArg (HomotopyFixedFiber.evaluate j.overTarget A d.left).obj he).trans
        (HomotopyFixedFiber.evaluate_restrict_obj j.overTarget A y d))
    have hloop := HomotopyFixedFiber.map_loop_pow j.overTarget A y d x hx N
      (hb d.left d.hom) l h1 m hm hm'
    rw [hl] at hloop
    exact (hO V p).1 ((hγ d q).1 hloop) hv
  have h := (hγ c (𝟙 c)).2 ((hO c.left (𝟙 c.left)).2 hwhole)
  change ((HomotopyFixedFiber.inclusion j.overTarget A W).obj y).map
    (show (⟨op c, SingleObj.star (j.presheaf.obj (op c.left))⟩ : FixedLabels j.presheaf W) ⟶
      ⟨op c, SingleObj.star (j.presheaf.obj (op c.left))⟩ from
        ⟨𝟙 (op c), (j.presheaf.map (𝟙 (op c.left))).hom k⟩) = 𝟙 _ at h
  rw [j.presheaf.map_id] at h
  exact h

end HodgeAtoms
