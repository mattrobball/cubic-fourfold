module

public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.«def».stack_layer.stackification.fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit.legs_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_refinement_open_closed.slice_full
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivalence_of_surjective.faithful
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

/-- Test a hom map on two objects represented in one full stage. -/
theorem bijective_map_of_full_stage {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (l : A ⥤ B) (e : B ⥤ C) [l.Full] [(l ⋙ e).Full] [(l ⋙ e).Faithful]
    {x y : A} {a b : B} (i : l.obj x ≅ a) (j : l.obj y ≅ b) :
    Function.Bijective (fun f : a ⟶ b => e.map f) := by
  have h : Function.Bijective (fun f : l.obj x ⟶ l.obj y => e.map f) := by
    constructor
    · intro f g hfg
      obtain ⟨f, rfl⟩ := l.map_surjective f
      obtain ⟨g, rfl⟩ := l.map_surjective g
      exact congrArg l.map ((l ⋙ e).map_injective hfg)
    · intro f
      obtain ⟨g, hg⟩ := (l ⋙ e).map_surjective f
      exact ⟨l.map g, hg⟩
  let t := (e.mapIso i).homCongr (e.mapIso j)
  have k : (fun f : a ⟶ b => e.map f) =
      t ∘ (fun f => e.map f) ∘ (i.homCongr j).symm := by
    funext f
    change e.map f = e.map i.inv ≫ e.map (i.hom ≫ f ≫ j.inv) ≫ e.map j.hom
    simp only [← Functor.map_comp, Category.assoc, i.inv_hom_id_assoc, j.inv_hom_id,
      Category.comp_id]
  rw [k]
  exact t.bijective.comp (h.comp (i.homCongr j).symm.bijective)

/-- Bijectivity of the maps on homs may be checked on a covering sieve for each pair. -/
theorem fullyFaithful_of_covering_pairs {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (J : GrothendieckTopology C)
    [F.IsStack J] [G.IsStack J] (e : F ⟶ G)
    (h : ∀ (U : C) (x y : F.obj ⟨op U⟩), ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Function.Bijective (fun t : (F.map f.op.toLoc).toFunctor.obj x ⟶
        (F.map f.op.toLoc).toFunctor.obj y => (e.app ⟨op V⟩).toFunctor.map t))
    (U : C) : Nonempty (e.app ⟨op U⟩).toFunctor.FullyFaithful := by
  have aux (W : C) (x y : F.obj ⟨op W⟩) :
      ∃ R ∈ J W, ∀ ⦃V : C⦄ (f : V ⟶ W), R f →
        Function.Bijective (fun t : (F.map f.op.toLoc).toFunctor.obj x ⟶
          (F.map f.op.toLoc).toFunctor.obj y => e.mapPullHom t) := by
    obtain ⟨R, hR, hs⟩ := h W x y
    refine ⟨R, hR, fun V f hf => ?_⟩
    simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
    let n := Cat.Hom.toNatIso (e.naturality f.op.toLoc)
    exact ((n.app x).homCongr (n.app y)).bijective.comp (hs f hf)
  have : e.IsLocallyFull J := by
    constructor
    intro W x y t
    obtain ⟨R, hR, hs⟩ := aux W x y
    exact ⟨R, hR, fun V f hf => (hs f hf).2 ((G.map f.op.toLoc).toFunctor.map t)⟩
  have : e.IsLocallyFaithful J := by
    constructor
    intro W x y a b hab
    obtain ⟨R, hR, hs⟩ := aux W x y
    refine ⟨R, hR, fun V f hf => (hs f hf).1 ?_⟩
    exact (e.mapPullHom_map a f).trans
      ((congrArg (G.map f.op.toLoc).toFunctor.map hab).trans (e.mapPullHom_map b f).symm)
  have : ∀ a, ((𝟙 F : F ⟶ F).app a).toFunctor.Full := fun a => by
    change (𝟭 (F.obj a)).Full
    infer_instance
  have : ∀ a, ((𝟙 F : F ⟶ F).app a).toFunctor.Faithful := fun a => by
    change (𝟭 (F.obj a)).Faithful
    infer_instance
  refine ⟨{ preimage := fun {x y} t => e.liftHomEquiv J (𝟙 F) x y t
            map_preimage := ?_
            preimage_map := ?_ }⟩
  · intro x y t
    have a := (e.liftHomEquiv J (𝟙 F) x y).symm_apply_apply t
    rw [Pseudofunctor.StrongTrans.liftHomEquiv_symm_apply] at a
    exact (Pseudofunctor.StrongTrans.liftHom_map (𝟙 F) J e _).symm.trans a
  · intro x y t
    rw [Pseudofunctor.StrongTrans.liftHomEquiv_apply]
    exact Pseudofunctor.StrongTrans.liftHom_map e J (𝟙 F) t

namespace ReparametrizedHomotopyFixedData

variable {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) (hT : IsSplitTorusOver T)

include hT in
/-- Stage legs are fully faithful and locally jointly essentially surjective. -/
theorem stagePresentation :
    (∀ (i : TorusReparametrizations T) (V : Over S),
      ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.Full ∧
      ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.Faithful) ∧
    ∀ (V : Over S) (y : R.colimit.stackification.stack.val.obj ⟨op V⟩),
      ∃ s ∈ (Scheme.fppfTopology.over S) V, ∀ ⦃W : Over S⦄ (f : W ⟶ V), s f →
        ∃ i : TorusReparametrizations T, ∃ x : (R.stages.diagram.obj ⟨i⟩).val.obj ⟨op W⟩,
          Nonempty (((R.colimit.cocone.leg i).hom.app ⟨op W⟩).toFunctor.obj x ≅
            (R.colimit.stackification.stack.val.map f.op.toLoc).toFunctor.obj y) := by
  obtain ⟨powers, _, hcof, _⟩ := (torusReparametrizations_isFiltered hT).2
  let D := R.stages.diagram
  let P := R.colimit
  let L := P.stackification.stack
  let J := Scheme.fppfTopology.over S
  have htfull (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((D.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Full :=
    torusFixedRefinement_sliceFull X A R.stages a (op V)
  have htfaith (k m : TorusReparametrizations T) (a : k ⟶ m) (V : Over S) :
      ((D.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.Faithful :=
    torusFixedRefinement_faithful R.stages V a
  have hpw (V : Over S) := P.leg_app_fullyFaithful powers hcof V
    (fun k m a => htfull k m a V) (fun k m a => htfaith k m a V)
  have hl (k : TorusReparametrizations T) :
      (P.cocone.leg k).hom = P.pointwiseCocone.leg k ≫ P.stackification.η :=
    P.isBicolimit.1 k
  have hℓ (k : TorusReparametrizations T) (V : Over S) :
      ((P.cocone.leg k).hom.app ⟨op V⟩).toFunctor.Full ∧
        ((P.cocone.leg k).hom.app ⟨op V⟩).toFunctor.Faithful := by
    have : ((D.comp (stackUnderlying J)).obj ⟨k⟩).IsStack J := (D.obj ⟨k⟩).property.2
    rw [hl k]
    exact Stackification.fppf_comp_fullyFaithful (P.pointwiseCocone.leg k)
      (fun a => ((hpw a.as.unop).1 k).1) (fun a => ((hpw a.as.unop).1 k).2) P.stackification V
  refine ⟨hℓ, fun V y => ?_⟩
  have := P.stackification.fppf_isLocallyEssSurj
  refine ⟨_, P.stackification.η.localImageSieve_mem (J := J) y, fun W f hf => ?_⟩
  obtain ⟨q, ⟨c⟩⟩ := (P.stackification.η.mem_localImageSieve_iff y f).1 hf
  obtain ⟨j, x, ⟨d⟩⟩ := (hpw W).2 q
  refine ⟨j, x, ⟨?_⟩⟩
  change ((P.cocone.leg j).hom.app ⟨op W⟩).toFunctor.obj x ≅ _
  rw [hl j]
  exact (P.stackification.η.app ⟨op W⟩).toFunctor.mapIso d ≪≫ c

/-- An object represented at one stage can be represented at any refinement. -/
theorem refineRepresentative {i j : TorusReparametrizations T} (a : i ⟶ j)
    {V : Over S} {y : R.colimit.stackification.stack.val.obj ⟨op V⟩}
    (x : (R.stages.diagram.obj ⟨i⟩).val.obj ⟨op V⟩)
    (c : ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor.obj x ≅ y) :
    ∃ z : (R.stages.diagram.obj ⟨j⟩).val.obj ⟨op V⟩,
      Nonempty (((R.colimit.cocone.leg j).hom.app ⟨op V⟩).toFunctor.obj z ≅ y) := by
  have θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u, u + 1}
    (⟨op V⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
    ((stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso
      (R.colimit.cocone.compare a))
  exact ⟨((R.stages.diagram.map ⟨a⟩).hom.app ⟨op V⟩).toFunctor.obj x,
    ⟨(Cat.Hom.toNatIso θ).app x ≪≫ c⟩⟩

include hT in
/-- A locally essentially surjective comparison out of a fixed stack is an equivalence
if it is fully faithful on each stage. -/
theorem isEquivalence_of_stagewise {Y : FppfSliceStack S}
    (e : R.colimit.stackification.stack.val ⟶ Y.val)
    (hloc : e.IsLocallyEssSurj (Scheme.fppfTopology.over S))
    (h : ∀ (i : TorusReparametrizations T) (V : Over S),
      let l := ((R.colimit.cocone.leg i).hom.app ⟨op V⟩).toFunctor
      (l ⋙ (e.app ⟨op V⟩).toFunctor).Full ∧ (l ⋙ (e.app ⟨op V⟩).toFunctor).Faithful)
    (U : (Over S)ᵒᵖ) : (e.app ⟨U⟩).toFunctor.IsEquivalence := by
  let J := Scheme.fppfTopology.over S
  have : R.colimit.stackification.stack.val.IsStack J := R.colimit.stackification.stack.property.2
  have : Y.val.IsStack J := Y.property.2
  refine Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj e (J := J)
    (fun V => Classical.choice (fullyFaithful_of_covering_pairs J e ?_ V)) U.unop
  intro W x y
  obtain ⟨hfull, hrep⟩ := R.stagePresentation hT
  obtain ⟨s, hs, hx⟩ := hrep W x
  obtain ⟨t, ht, hy⟩ := hrep W y
  refine ⟨s ⊓ t, J.intersection_covering hs ht, fun V f hf => ?_⟩
  obtain ⟨i, a, ⟨ca⟩⟩ := hx f hf.1
  obtain ⟨j, b, ⟨cb⟩⟩ := hy f hf.2
  obtain ⟨a', ⟨ca'⟩⟩ := R.refineRepresentative (IsFiltered.leftToMax i j) a ca
  obtain ⟨b', ⟨cb'⟩⟩ := R.refineRepresentative (IsFiltered.rightToMax i j) b cb
  let k := IsFiltered.max i j
  have := (hfull k V).1
  have := (h k V).1
  have := (h k V).2
  exact bijective_map_of_full_stage ((R.colimit.cocone.leg k).hom.app ⟨op V⟩).toFunctor
    (e.app ⟨op V⟩).toFunctor ca' cb'

end ReparametrizedHomotopyFixedData
end HodgeAtoms
