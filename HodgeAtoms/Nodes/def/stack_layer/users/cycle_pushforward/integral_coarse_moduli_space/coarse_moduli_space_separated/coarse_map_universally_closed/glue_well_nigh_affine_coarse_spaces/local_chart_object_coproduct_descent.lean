module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Local chart objects with compatible images descend, after one etale surjective base change,
to an object in the fixed chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_chart_object_coproduct_descent"]
theorem glue_wellNighAffine_coarseSpaces_localChartObject_coproductDescent
    (X : StackInGroupoids.{u}) {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (i : I) (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i)
    {J : Type u} (V : J → Scheme.{u}) (φ : ∀ j, V j ⟶ L)
    (hEtale : ∀ j, Etale (φ j))
    (hSurjective : ∀ t : L, ∃ j, ∃ p : V j, φ j p = t)
    (z : ∀ j, (W i).toSchPseudofunctor.obj ⟨op (V j)⟩)
    (e : ∀ j, Nonempty (((f i).app ⟨op (V j)⟩).toFunctor.obj (z j) ≅
      (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj y))
    (hPoint : ∀ j, pt (yoneda.obj (U i))
      (((w i).app ⟨op (V j)⟩).toFunctor.obj (z j)) = φ j ≫ uᵢ) :
    ∃ (V' : Scheme.{u}) (p : V' ⟶ L) (_ : Etale p) (_ : Surjective p)
      (z' : (W i).toSchPseudofunctor.obj ⟨op V'⟩),
      Nonempty (((f i).app ⟨op V'⟩).toFunctor.obj z' ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y) ∧
        pt (yoneda.obj (U i)) (((w i).app ⟨op V'⟩).toFunctor.obj z') = p ≫ uᵢ := by
  classical
  obtain ⟨z', hz'⟩ := coproduct_glueObjects_of_stack (W i) V z
  refine ⟨∐ V, Limits.Sigma.desc φ, ?_, ?_, z', ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.etale_sigmaDesc φ hEtale
  · apply Surjective.sigmaDesc_of_union_range_eq_univ
    rw [Set.eq_univ_iff_forall]
    intro t
    obtain ⟨j, p₀, hp₀⟩ := hSurjective t
    exact Set.mem_iUnion.mpr ⟨j, p₀, hp₀⟩
  · -- The isomorphism over the coproduct, descended from the components.
    have hempty : ∀ {Y : Scheme.{u}} [IsEmpty Y]
        (a b : X.toSchPseudofunctor.obj ⟨op Y⟩), Subsingleton (a ⟶ b) := by
      intro Y hY a b
      set E : Empty → Scheme.{u} := fun i => Empty.elim i with hE
      have hcov : Sieve.ofArrows E (fun i : Empty => Empty.elim i) ∈
          Scheme.fppfTopology Y := by
        show Sieve.generate (Presieve.ofArrows E (fun i : Empty => Empty.elim i)) ∈ _
        rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
        exact Scheme.bot_mem_grothendieckTopology Y
      have heq := Pseudofunctor.isEquivalence_toDescentData
        (F := X.toSchPseudofunctor) (f := fun i : Empty => Empty.elim i) hcov
      set T := X.toSchPseudofunctor.toDescentData (fun i : Empty => Empty.elim i) with hT
      have hsub : Subsingleton (T.obj a ⟶ T.obj b) :=
        ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i : Empty => Empty.elim i)⟩
      exact ⟨fun φ ψ => heq.faithful.map_injective (hsub.elim (T.map φ) (T.map ψ))⟩
    have hmono : ∀ j, Mono (Limits.Sigma.ι V j) := fun j => by
      have hoi : IsOpenImmersion (Limits.Sigma.ι V j) := by
        rw [← sigmaOpenCover_f V j]
        exact (sigmaOpenCover V).map_prop j
      infer_instance
    have α : ∀ j, (X.toSchPseudofunctor.map (Limits.Sigma.ι V j).op.toLoc).toFunctor.obj
          (((f i).app ⟨op (∐ V)⟩).toFunctor.obj z') ≅
        (X.toSchPseudofunctor.map (Limits.Sigma.ι V j).op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map (Limits.Sigma.desc φ).op.toLoc).toFunctor.obj y) :=
      fun j => by
        have h4 : (φ j).op.toLoc =
            (Limits.Sigma.desc φ).op.toLoc ≫ (Limits.Sigma.ι V j).op.toLoc := by
          rw [← Quiver.Hom.comp_toLoc, ← op_comp, Limits.Sigma.ι_comp_desc]
        refine ((f i).naturalityObjIso (Limits.Sigma.ι V j).op.toLoc z').symm ≪≫
          Functor.mapIso ((f i).app ⟨op (V j)⟩).toFunctor (hz' j).some ≪≫ (e j).some ≪≫ ?_
        rw [h4]
        exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
          (Limits.Sigma.desc φ).op.toLoc (Limits.Sigma.ι V j).op.toLoc)).app y
    have hcov : Sieve.ofArrows V (fun j => Limits.Sigma.ι V j) ∈
        Scheme.fppfTopology (∐ V) := by
      have hmem : Presieve.ofArrows V (fun j => Limits.Sigma.ι V j) ∈
          Scheme.fppfPrecoverage (∐ V) := by
        have hmem' : Presieve.ofArrows V (fun j => Limits.Sigma.ι V j) ∈
            Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) (∐ V) := by
          rw [Scheme.ofArrows_mem_precoverage_iff]
          refine ⟨?_, fun j => ⟨inferInstance, inferInstance⟩⟩
          intro x
          have hx : x ∈ (⊤ : Scheme.Opens (∐ V)) := trivial
          rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover V)] at hx
          obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
          exact ⟨j, hj⟩
        exact hmem'
      exact Precoverage.generate_mem_toGrothendieck hmem
    have heq := Pseudofunctor.isEquivalence_toDescentData
      (F := X.toSchPseudofunctor) (f := fun j => Limits.Sigma.ι V j) hcov
    have hdesc : (X.toSchPseudofunctor.toDescentData (fun j => Limits.Sigma.ι V j)).obj
          (((f i).app ⟨op (∐ V)⟩).toFunctor.obj z') ≅
        (X.toSchPseudofunctor.toDescentData (fun j => Limits.Sigma.ι V j)).obj
          ((X.toSchPseudofunctor.map (Limits.Sigma.desc φ).op.toLoc).toFunctor.obj y) :=
      Pseudofunctor.DescentData.isoMk α (by
        intro Y q j₁ j₂ f₁ f₂ hf₁ hf₂
        by_cases h : j₁ = j₂
        · subst h
          have hf : f₁ = f₂ := (hmono j₁).right_cancellation _ _ (hf₁.trans hf₂.symm)
          subst hf
          have hA := ((X.toSchPseudofunctor.toDescentData
            (fun j => Limits.Sigma.ι V j)).obj
            (((f i).app ⟨op (∐ V)⟩).toFunctor.obj z')).hom_self q f₁ hf₁
          have hB := ((X.toSchPseudofunctor.toDescentData
            (fun j => Limits.Sigma.ι V j)).obj
            ((X.toSchPseudofunctor.map (Limits.Sigma.desc φ).op.toLoc).toFunctor.obj y)).hom_self
            q f₁ hf₁
          rw [hA, hB, Category.comp_id, Category.id_comp]
        · have hY : IsEmpty Y :=
            isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h
          exact (@hempty Y hY _ _).elim _ _)
    haveI := heq
    exact ⟨(X.toSchPseudofunctor.toDescentData
      (fun j => Limits.Sigma.ι V j)).asEquivalence.fullyFaithfulFunctor.preimageIso hdesc⟩
  · apply Limits.Sigma.hom_ext
    intro j
    rw [← Category.assoc, Limits.Sigma.ι_comp_desc]
    calc Limits.Sigma.ι V j ≫ pt (yoneda.obj (U i))
          (((w i).app ⟨op (∐ V)⟩).toFunctor.obj z')
        = pt (yoneda.obj (U i))
          (((schemeStack (U i)).toSchPseudofunctor.map
            (Limits.Sigma.ι V j).op.toLoc).toFunctor.obj
            (((w i).app ⟨op (∐ V)⟩).toFunctor.obj z')) :=
        (pt_map (F := yoneda.obj (U i)) (g := Limits.Sigma.ι V j)
          (M := ((w i).app ⟨op (∐ V)⟩).toFunctor.obj z')).symm
      _ = pt (yoneda.obj (U i))
          (((w i).app ⟨op (V j)⟩).toFunctor.obj
            (((W i).toSchPseudofunctor.map (Limits.Sigma.ι V j).op.toLoc).toFunctor.obj z')) :=
        (hom_eq _ ((w i).naturalityObjIso (Limits.Sigma.ι V j).op.toLoc z').hom).symm
      _ = pt (yoneda.obj (U i)) (((w i).app ⟨op (V j)⟩).toFunctor.obj (z j)) :=
        hom_eq _ (Functor.mapIso ((w i).app ⟨op (V j)⟩).toFunctor (hz' j).some).hom
      _ = φ j ≫ uᵢ := hPoint j

end HodgeAtoms.Stack
