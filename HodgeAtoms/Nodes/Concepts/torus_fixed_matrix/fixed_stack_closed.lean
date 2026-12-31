module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.closed_locus
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.etaleLocal_closedPieces_immersion
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.torusFixedStage_lift_etale
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.two_fibre_unique
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.torusFixedStage_valuative
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.valuative_reduction
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests
import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Lifts of a scheme test to a fixed stage are the lifts of the object it names. -/
theorem torusFixedStage_test_iff {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} (D : TorusFixedDiagram X A)
    (i : TorusReparametrizations T) {U B : Scheme.{u}}
    (t : (Stack.schemeStack U).toSchPseudofunctor.StrongTrans
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    (e : B ⟶ U) (b : B ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩)
    (o : (t.app ⟨op B⟩).toFunctor.obj ⟨⟨e⟩⟩ ≅ (inclFibre (F := X.val) B b).obj x)
    {V : Scheme.{u}} (a : V ⟶ B) :
    (∃ w : (Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor.obj
        ⟨op V⟩,
      (Pseudofunctor.ofPresheaf.objEquiv (op V)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (D.stageToOriginalOver i).left t).app
          ⟨op V⟩).toFunctor.obj w) : V ⟶ U) = a ≫ e) ↔
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (a ≫ b))).essImage
        ((X.val.map (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
  let G := (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
  let q : Over.mk (a ≫ b) ⟶ Over.mk b := Over.homMk a
  have c : (t.app ⟨op V⟩).toFunctor.obj ⟨⟨a ≫ e⟩⟩ ≅
      (inclFibre (F := X.val) V (a ≫ b)).obj ((X.val.map q.op.toLoc).toFunctor.obj x) :=
    (Cat.Hom.toNatIso (t.naturality a.op.toLoc)).app ⟨⟨e⟩⟩ ≪≫
      (G.map a.op.toLoc).toFunctor.mapIso o ≪≫
        eqToIso (Stack.pullObj_mk (F := X.val) (w₁ := b) q x)
  rw [← D.forget_essImage]
  refine Iff.trans ?_ (D.stage_lift_iff i (a ≫ b) _)
  constructor
  · rintro ⟨w, hw⟩
    have hs : w.snd = (⟨⟨a ≫ e⟩⟩ : (Stack.schemeStack U).toSchPseudofunctor.obj ⟨op V⟩) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op V)).injective hw
    exact ⟨w.fst, ⟨w.iso ≪≫ eqToIso (congrArg (t.app ⟨op V⟩).toFunctor.obj hs) ≪≫ c⟩⟩
  · rintro ⟨z, ⟨k⟩⟩
    exact ⟨⟨z, ⟨⟨a ≫ e⟩⟩, k ≪≫ c.symm⟩, rfl⟩

/-- For a split torus acting on a separated finite-type Deligne–Mumford stack over a field, the
reparametrized fixed stack is a closed substack as soon as every object over an affine scheme
has, locally on the scheme, faithful matrix representations of its loops. -/
theorem torusFixed_closedImmersion_of_loopMatrices {K : Type u} [Field K]
    {T : Grp (Over (Spec (CommRingCat.of K)))} (hT : IsSplitTorusOver T)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLft : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hSepS : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (hmat : ∀ (A₀ : Type u) [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
      (x : X.val.obj ⟨op (Over.mk b)⟩) (y : Spec (CommRingCat.of A₀)),
      ∃ (A₁ : Type u) (_ : CommRing A₁) (h : A₀ →+* A₁),
        IsOpenImmersion (Spec.map (CommRingCat.ofHom h)) ∧
        y ∈ Set.range (Spec.map (CommRingCat.ofHom h)) ∧
        HasLoopMatrices X A (Spec.map (CommRingCat.ofHom h) ≫ b)
          ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
            Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj
              x)) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X A, Stack.IsClosedImmersion R.toOriginalOver.left := by
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
  have hImm : ∀ i, Stack.IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsImmersion q)
      (R.stages.stageToOriginalOver i).left := by
    intro i
    refine Stack.isRepresentableWith_isImmersion_of_fibres
      (R.stages.stageToOriginalOver i).left ?_
    intro U t
    have chart (y : U) : ∃ (B : Scheme.{u}) (e : B ⟶ U), Etale e ∧ y ∈ Set.range e ∧
        ∃ (Z : Scheme.{u}) (z : Z ⟶ B), IsClosedImmersion z ∧
          ∀ (V : Scheme.{u}) (a : V ⟶ B),
          (∃ w : (Stack.twoFibreProductStack (R.stages.stageToOriginalOver i).left
              t).toSchPseudofunctor.obj ⟨op V⟩,
            (Pseudofunctor.ofPresheaf.objEquiv (op V)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
                (R.stages.stageToOriginalOver i).left t).app
                  ⟨op V⟩).toFunctor.obj w) : V ⟶ U) = a ≫ e) ↔ ∃ w : V ⟶ Z, w ≫ z = a := by
      obtain ⟨y', hy'⟩ := U.affineOpenCover.covers y
      let A₀ := U.affineOpenCover.X (U.affineOpenCover.idx y)
      let j : Spec (CommRingCat.of A₀) ⟶ U := U.affineOpenCover.f (U.affineOpenCover.idx y)
      have hj : IsOpenImmersion j := U.affineOpenCover.map_prop (U.affineOpenCover.idx y)
      let G := (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
      let o := (t.app ⟨op (Spec (CommRingCat.of A₀))⟩).toFunctor.obj ⟨⟨j⟩⟩
      obtain ⟨b, x, hx⟩ : ∃ (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
          (x : X.val.obj ⟨op (Over.mk b)⟩),
          o = (inclFibre (F := X.val) (Spec (CommRingCat.of A₀)) b).obj x :=
        ⟨_, _, (SliceExtension.mk_eta (F := X.val) o).symm⟩
      obtain ⟨A₁, _, h, hopen, ⟨y'', hy''⟩, hmats⟩ := hmat A₀ b x y'
      let k : Spec (CommRingCat.of A₁) ⟶ Spec (CommRingCat.of A₀) :=
        Spec.map (CommRingCat.ofHom h)
      let q : Over.mk (k ≫ b) ⟶ Over.mk b := Over.homMk k
      have c : (t.app ⟨op (Spec (CommRingCat.of A₁))⟩).toFunctor.obj ⟨⟨k ≫ j⟩⟩ ≅
          (inclFibre (F := X.val) (Spec (CommRingCat.of A₁)) (k ≫ b)).obj
            ((X.val.map q.op.toLoc).toFunctor.obj x) :=
        (Cat.Hom.toNatIso (t.naturality k.op.toLoc)).app ⟨⟨j⟩⟩ ≪≫
          (G.map k.op.toLoc).toFunctor.mapIso (eqToIso hx) ≪≫
            eqToIso (Stack.pullObj_mk (F := X.val) (w₁ := b) q x)
      obtain ⟨I, hI⟩ := torusFixed_closedLocus R.stages i hDM hSepS (k ≫ b) _ hmats
      refine ⟨_, k ≫ j, inferInstance, ⟨y'', ?_⟩, _,
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)),
        IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective, fun V a => ?_⟩
      · rw [Scheme.Hom.comp_apply, hy'']
        exact hy'
      · exact (torusFixedStage_test_iff R.stages i t (k ≫ j) (k ≫ b) _ c a).trans (hI V a)
    choose B e he hy Z z hz htest using chart
    obtain ⟨O, Z', z', hz', himg⟩ := etaleLocal_closedPieces_immersion _
      (torusFixedStage_lift_etale hT X A hDM hQS hLft hSep R.stages i U t)
      ⟨ULift.{u} U, fun y => B y.down, fun y => e y.down, fun y => he y.down,
        fun _ a _ v => ⟨⟨a v⟩, hy (a v)⟩, fun y => ⟨Z y.down, z y.down, hz y.down, htest y.down⟩⟩
    exact ⟨O, Z', z', hz', torusFixedStage_twoFibre_unique X A hDM hSep R.stages i U t, himg⟩
  have hStage : ∀ i, Stack.IsClosedImmersion (R.stages.stageToOriginalOver i).left := by
    intro i
    obtain ⟨hSource, hTarget, hRep⟩ := hImm i
    refine ⟨hSource, hTarget, ?_⟩
    intro U t
    obtain ⟨P, hP⟩ := hRep U t
    have hRange := TorusFixedDiagram.closedImage_of_valuative R.stages i hLft (hImm i)
      (torusFixedStage_valuative hT X A hDM hQS hLft hSep i) P hP
    refine ⟨P, hP.rep, ?_⟩
    intro V W q fst snd hPullback
    have hImmersion := hP.property q fst snd hPullback
    exact IsClosedImmersion.iff_isPreimmersion.mpr
      ⟨hImmersion.toIsPreimmersion, hRange.property q fst snd hPullback⟩
  exact stackClosedImmersion_of_noetherianAffineTests R.toOriginalOver.left hLft
    (torusFixedColimit_noetherianChart hT X A hDM hQS hLft hSep R hStage)

end HodgeAtoms
