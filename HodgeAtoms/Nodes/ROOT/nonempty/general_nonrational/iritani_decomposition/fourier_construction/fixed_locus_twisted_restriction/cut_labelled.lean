module
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_normal_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_pullback
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.LocalTriviality
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection sectionLift sectionLift_fst isPullback_sectionLift)
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Cut after base change into the locus where two auxiliary sections
label the punctured components. The two new sections are smooth points,
and the defining ideals of the two closures commute with base change. -/
theorem bigJFixed_cut_labelled {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing R] {D C : Scheme.{0}} [C.Over (Spec (.of A))]
    [PrestableFamily (C ↘ Spec (.of A))] (hg : Stack.GenusZero (C ↘ Spec (.of A)))
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (j : D ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j = (Set.range (s ≫ (C.singularLocus A).subschemeι))ᶜ)
    (r : Fin 2 → (Spec (.of A) ⟶ D))
    (hr : ∀ i, r i ≫ j ≫ (C ↘ Spec (.of A)) = 𝟙 _) :
    let π := (C ↘ Spec (.of A))
    let a := Spec.algebraMap A R
    let σ := s ≫ (C.singularLocus A).subschemeι
    (∀ y : Spec (.of R), Function.Bijective
      (β := _root_.ConnectedComponents ((j ≫ π).fiber (a y))) fun i =>
      ((ConnectedAlongSection.mk D _ (j ≫ π) (r i) (hr i)).sectionPoint (a y) :
        _root_.ConnectedComponents ((j ≫ π).fiber (a y)))) →
    let Y := pullback a π
    let p := pullback.snd a π
    let q := pullback.fst a π
    ∃ (t : Spec (.of R) ⟶ Y) (U : Fin 2 → Y.Opens),
      t ≫ p = a ≫ σ ∧ t ≫ q = 𝟙 _ ∧ (∀ w, QuasiCompact (U w).ι) ∧
      Disjoint (U 0 : Set Y) (U 1) ∧ (U 0 : Set Y) ∪ U 1 = (Set.range t)ᶜ ∧
      (∀ w, ∃ b : Spec (.of R) ⟶ Y, b ≫ q = 𝟙 _ ∧ b ≫ p = a ≫ r w ≫ j ∧ Set.range b ⊆ U w) ∧
      let X := fun w => (U w).ι.ker.subscheme
      let i := fun w => (U w).ι.ker.subschemeι
      ∃ l : ∀ w, Spec (.of R) ⟶ X w, (∀ w, l w ≫ i w = t) ∧
        IsPullback (l 0) (l 1) (i 0) (i 1) ∧ IsPushout (l 0) (l 1) (i 0) (i 1) ∧
        ∀ w, ∃ _ : PrestableFamily (i w ≫ q), Stack.GenusZero (i w ≫ q) ∧
          Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
          (∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
            Set.range e = (Set.range (l w))ᶜ) ∧
          ∀ {T : Scheme.{0}} (g : T ⟶ Spec (.of R)),
            (pullback.fst (pullback.fst q g) (U w).ι).ker = (i w).ker.comap (pullback.fst q g) := by
  intro π a σ lab Y p q
  have sec : σ ≫ π = 𝟙 _ := (Category.assoc _ _ _).trans hs
  let t := sectionLift a π σ sec
  have sq : IsPullback t a p σ := isPullback_sectionLift a π σ sec
  have tq : t ≫ q = 𝟙 _ := sectionLift_fst ..
  have pb : IsPullback p q π a := (IsPullback.of_hasPullback a π).flip
  let : Y.Over (Spec (.of R)) := ⟨q⟩
  have hp : PrestableFamily q := MorphismProperty.of_isPullback (P := @PrestableFamily) pb inferInstance
  have : PrestableFamily (Y ↘ Spec (.of R)) := hp
  have zpb := Scheme.isPullback_singularLocus_subschemeι (R := A) (R' := R) (X := C) (X' := Y) pb
  let z := zpb.lift t (a ≫ s) (by rw [sq.w,Category.assoc])
  have zt : z ≫ (Y.singularLocus R).subschemeι = t := zpb.lift_fst ..
  have charts (y : Spec (.of R)) : bigJFixedSectionChart q t y := by
    rw [← zt]
    exact bigJFixed_section_normal_form z (by rw [← Category.assoc,zt]; exact tq) y
  let k := pullback.fst p j
  let u := pullback.snd p j
  have sk : IsPullback k u p j := IsPullback.of_hasPullback p j
  have ran : Set.range k = (Set.range t)ᶜ := by
    rw [Scheme.Pullback.range_fst_of_isPullback sk,hj,Scheme.Pullback.range_fst_of_isPullback sq]
    rfl
  let f := k ≫ q
  have fk : IsPullback u f (j ≫ π) a := sk.flip.paste_vert pb
  let b (w) := fk.lift (a ≫ r w) (𝟙 _) (by rw [Category.assoc,hr,Category.comp_id,Category.id_comp])
  have bu (w) : b w ≫ u = a ≫ r w := fk.lift_fst ..
  have bf (w) : b w ≫ f = 𝟙 _ := fk.lift_snd ..
  have : GeometricallyReduced q := hp.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  have : GeometricallyReduced f := Stacks.AlgebraicGeometry.geometricallyReduced_comp_etale k q
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation f := by
    unfold f
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  obtain ⟨U,qu,dis,cov,trace,cut⟩ := bigJFixed_cut_single q (Stack.GenusZero.of_isPullback pb hg)
    t tq charts k ran f rfl hfp b bf
    (fun y => bigJFixed_label_pullback fk r hr b bf bu y (lab y))
  refine ⟨t,U,sq.w,tq,qu,dis,cov.trans ran,?_,cut⟩
  intro w
  refine ⟨b w ≫ k,(Category.assoc _ _ _).trans (bf w),?_,?_⟩
  · rw [Category.assoc,sk.w,← Category.assoc,bu,Category.assoc]
  · rintro _ ⟨y,rfl⟩
    let E : ConnectedAlongSection := ⟨_,_,f,b w,bf w⟩
    have mem : E.sectionPoint y ∈ (f.fiberι y ≫ k) ⁻¹' (U w : Set Y) := by
      rw [trace]
      exact E.sectionPoint_mem_fiberComponent y
    have point : f.fiberι y (E.sectionPoint y) = b w y := E.fiberι_sectionPoint y
    change k (f.fiberι y (E.sectionPoint y)) ∈ U w at mem
    rw [point] at mem
    exact mem

end HodgeAtoms
