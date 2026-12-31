module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seidel_infinite_labels
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seidel_stage_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seidel_stage_power
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_aut_scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_power
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.split_torus_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
public import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public section

open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open HomotopyFixedFiber

theorem seidelPointLabel {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (x : X.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (hfix : ∀ t : Over.mk (𝟙 S) ⟶ (T).X,
      let y := (actionFiberInclusion A (Over.mk (𝟙 S))).obj x
      Nonempty ((A.action.map (singleObjSectionLabel (P := yonedaGrp.obj T)
        (op (Over.mk (𝟙 S))) t).toLoc).toFunctor.obj y.fiber ≅ y.fiber))
    (z : A.action.Grothendieck)
    (hz : z = (actionFiberInclusion A (Over.mk (𝟙 S))).obj x)
    (V : Over S) (hV : V = Over.mk (𝟙 S))
    (h : z.base = (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op V))
    (t : V ⟶ (T).X) :
    ∃ τ : Aut z, τ.asIso.hom.base = eqToHom h ≫
      singleObjSectionLabel (P := yonedaGrp.obj T) (op V) t ≫ eqToHom h.symm := by
  subst V z
  let y := (actionFiberInclusion A (Over.mk (𝟙 S))).obj x
  let l := singleObjSectionLabel (P := yonedaGrp.obj T) (op (Over.mk (𝟙 S))) t
  obtain ⟨i⟩ := hfix t
  let a : y ⟶ y := ⟨l,i.hom⟩
  have : ∀ c, IsGroupoid (A.action.obj c) := fun c => action_fiber_isGroupoid A X.property.1 c.as
  have : IsIso a.base := isIso_singleObjSectionLabel (P := yonedaGrp.obj T) (op (Over.mk (𝟙 S))) t
  have : IsIso a := groth_isIso_of_isIso_base a
  refine ⟨.of (asIso a), ?_⟩
  change l = 𝟙 _ ≫ l ≫ 𝟙 _
  simp

theorem seidelPointStage (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (x : X.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (hfix : ∀ x' : X.val.obj ⟨op (Over.mk (𝟙 S))⟩, (x' ≅ x) →
      ∀ t : Over.mk (𝟙 S) ⟶ (T).X,
      let y := (actionFiberInclusion A (Over.mk (𝟙 S))).obj x'
      Nonempty ((A.action.map (singleObjSectionLabel (P := yonedaGrp.obj T)
        (op (Over.mk (𝟙 S))) t).toLoc).toFunctor.obj y.fiber ≅ y.fiber)) :
    ∃ (i : TorusReparametrizations T) (y : HomotopyFixedFiber i.overTarget A (Over.mk (𝟙 S))),
      Nonempty ((evaluateToFiber i.overTarget A (Over.mk (𝟙 S))).obj y ≅ x) := by
  obtain ⟨Z,hobj,hZ⟩ := actionFiberInclusion_restrictionDiagram X.property.1
    A x (Over.map (𝟙 S)) (fun D => Over.homMk D.hom rfl)
    (fun _ _ f => Over.OverMorphism.ext (Over.w f))
  let W := Over.mk (𝟙 S)
  let V := (Over.map (𝟙 S)).obj W
  have hV : V = W := congrArg Over.mk (Category.id_comp (𝟙 S))
  let j : V ⟶ W := Over.homMk (𝟙 S) rfl
  have hj : j = eqToHom hV := by
    have hl {P Q : Over S} (h : P = Q) : (eqToHom h).left = eqToHom (congrArg (·.left) h) := by
      subst h; rfl
    apply Over.OverMorphism.ext
    rw [hl]
    rfl
  obtain ⟨x',hx',⟨i⟩⟩ := seidelStageIdentity A j hV hj x
  have hx := (hobj W).trans hx'
  obtain ⟨e,he⟩ := exists_split_torus_points (𝟙 S)
  obtain ⟨E,p,a,hpf,hpu,ha,hav,han,hal⟩ :=
    exists_labelled_aut_scheme X hX A (𝟙 S) T e he Z hZ
  obtain hfin | ⟨n,hn,σ,hσ,hl⟩ := finite_or_exists_labelled_power
    A X.property.1 (Over.map (𝟙 S)) e he Z
    (fun W => Functor.congr_obj hZ (op W)) p a ha hav han hal
  · have surj : Function.Surjective (fun f : W ⟶ E => f ≫ p) := by
      intro t
      obtain ⟨τ,hτ⟩ := seidelPointLabel A x' (hfix x' i) _ hx V hV
        (Functor.congr_obj hZ (op W)) (e W t)
      obtain ⟨f,hf⟩ := (hav W τ).mpr (by rw [hτ]; exact eqToHom_label_base _ _ _)
      refine ⟨f,(e W).injective ?_⟩
      exact eqToHom_label_injective (yonedaGrp.obj T) (d := op V) (Functor.congr_obj hZ (op W))
        ((hal W f).symm.trans (by rw [hf,hτ]))
    exact (seidelInfiniteLabels p surj hfin).elim
  · obtain ⟨k,y,hy⟩ := seidelStagePower hT A (𝟙 S) x' Z hZ hx n hn σ hσ hl
    exact ⟨k,y,⟨eqToIso hy ≪≫ i⟩⟩
end HodgeAtoms
