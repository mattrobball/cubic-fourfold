module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import Mathlib.CategoryTheory.Groupoid
import StacksFrontier.CategoryTheory.Sites.Descent.OfRefinement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits
open Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

universe u

/-- Isomorphisms of objects of a stack in groupoids glue uniquely along a single étale
surjective morphism of schemes: a local isomorphism over `Q` whose two pullbacks to the
self-fibre product of `q` agree after the canonical `DescentData.iso` comparisons
descends to a unique isomorphism over `T` (Stacks 02ZM for a one-arrow fppf cover). -/
@[blueprint "stack_isom_glue_etale_surjective"]
theorem stack_isom_glue_etale_surjective
    (F : StackInGroupoids.{u})
    {Q T : Scheme.{u}} (q : Q ⟶ T) [Etale q] [Surjective q]
    (x y : F.toSchPseudofunctor.obj (.mk (op T)))
    (eQ : (F.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x ≅
      (F.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y)
    {R : Scheme.{u}} (pr₁ pr₂ : R ⟶ Q)
    (hR : IsPullback pr₁ pr₂ q q)
    (hcompat :
      let fam := fun _ : PUnit.{u + 1} => q
      let Dx := (F.toSchPseudofunctor.toDescentData fam).obj x
      let Dy := (F.toSchPseudofunctor.toDescentData fam).obj y
      let cmpX := Dx.iso (pr₁ ≫ q) (i₁ := ⟨⟩) (i₂ := ⟨⟩) pr₁ pr₂ rfl hR.w.symm
      let cmpY := Dy.iso (pr₁ ≫ q) (i₁ := ⟨⟩) (i₂ := ⟨⟩) pr₁ pr₂ rfl hR.w.symm
      (F.toSchPseudofunctor.map pr₁.op.toLoc).toFunctor.mapIso eQ ≪≫ cmpY =
        cmpX ≪≫ (F.toSchPseudofunctor.map pr₂.op.toLoc).toFunctor.mapIso eQ) :
    ∃! e : x ≅ y,
      (F.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso e = eQ := by
  classical
  let Fp := F.toSchPseudofunctor
  have : Fp.IsStack Scheme.fppfTopology := F.isStack
  have hcov : Sieve.generate (Presieve.singleton q) ∈ Scheme.fppfTopology T := by
    have hR_mem : Presieve.singleton q ∈ Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        obtain ⟨w, hw⟩ := q.surjective t
        exact ⟨Q, q, Presieve.singleton_self q, w, hw⟩
      · intro Z g hg; cases hg; exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hR_mem
  have hcov' : Sieve.ofArrows (fun _ : PUnit.{u + 1} => Q) (fun _ => q) ∈
      Scheme.fppfTopology T := by
    simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using hcov
  have := Fp.isEquivalence_toDescentData (fun _ : PUnit.{u + 1} => q) hcov'
  have : (Fp.toDescentData (fun _ : PUnit.{u + 1} => q)).Faithful := inferInstance
  have huniq : ∀ (e₁ e₂ : x ≅ y),
      (Fp.map q.op.toLoc).toFunctor.mapIso e₁ = eQ →
      (Fp.map q.op.toLoc).toFunctor.mapIso e₂ = eQ → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂
    apply Iso.ext
    have homs :
        (Fp.map q.op.toLoc).toFunctor.map e₁.hom =
          (Fp.map q.op.toLoc).toFunctor.map e₂.hom := by
      have h1 := congrArg Iso.hom h₁
      have h2 := congrArg Iso.hom h₂
      simp only [Functor.mapIso_hom] at h1 h2
      exact h1.trans h2.symm
    refine Functor.Faithful.map_injective
      (F := Fp.toDescentData (fun _ : PUnit.{u + 1} => q)) ?_
    refine Pseudofunctor.DescentData.hom_ext ?_
    intro i
    exact homs
  let fam := fun _ : PUnit.{u + 1} => q
  have : (Fp.toDescentData fam).Full := inferInstance
  let sqRR : ChosenPullback q q :=
    { pullback := R
      p₁ := pr₁
      p₂ := pr₂
      condition := hR.w
      isLimit := hR.isLimit'.some }
  have hsq :
      (Fp.map sqRR.p₁.op.toLoc).toFunctor.map eQ.hom ≫
          ((Fp.toDescentData fam).obj y).hom sqRR.p (i₁ := ⟨⟩) (i₂ := ⟨⟩)
            sqRR.p₁ sqRR.p₂ sqRR.hp₁ sqRR.hp₂ =
        ((Fp.toDescentData fam).obj x).hom sqRR.p (i₁ := ⟨⟩) (i₂ := ⟨⟩)
            sqRR.p₁ sqRR.p₂ sqRR.hp₁ sqRR.hp₂ ≫
          (Fp.map sqRR.p₂.op.toLoc).toFunctor.map eQ.hom := by
    have h := congrArg Iso.hom hcompat
    dsimp [Functor.mapIso_hom, Iso.trans_hom, Pseudofunctor.DescentData.iso_hom] at h
    -- hcompat uses q = pr₁ ≫ q with hf₂ = hR.w.symm; sqRR.p = pr₁ ≫ q and
    -- sqRR.hp₂ : pr₂ ≫ q = sqRR.p, so the two D.hom applications agree.
    convert h using 1 <;>
      · simp only [sqRR]
        rfl
  let φD : (Fp.toDescentData fam).obj x ⟶ (Fp.toDescentData fam).obj y :=
    { hom := fun _ => eQ.hom
      comm := by
        intro Y qY i₁ i₂ f₁ f₂ hf₁ hf₂
        cases i₁; cases i₂
        refine Stacks.CategoryTheory.Pseudofunctor.DescentData.comm_of_chosenPullback
          (D₁ := (Fp.toDescentData fam).obj x)
          (D₂ := (Fp.toDescentData fam).obj y)
          (sq := fun _ _ => sqRR) (hom := fun _ => eQ.hom) ?_ qY f₁ f₂ hf₁ hf₂
        intro j₁ j₂
        cases j₁; cases j₂
        exact hsq }
  obtain ⟨φ, hφ⟩ := Functor.Full.map_surjective (F := Fp.toDescentData fam) φD
  have hφq : (Fp.map q.op.toLoc).toFunctor.map φ = eQ.hom := by
    have h := congrArg (fun ψ : (Fp.toDescentData fam).obj x ⟶
        (Fp.toDescentData fam).obj y => ψ.hom (⟨⟩ : PUnit.{u + 1})) hφ
    rw [Pseudofunctor.toDescentData_map_hom] at h
    exact h
  have : IsGroupoid (Fp.obj (.mk (op T))) := F.isGroupoid T
  have : IsIso φ := inferInstance
  refine ⟨asIso φ, ?_, fun e' he' => huniq e' (asIso φ) he' ?_⟩
  · apply Iso.ext
    simpa [Functor.mapIso_hom, asIso_hom] using hφq
  · apply Iso.ext
    simpa [Functor.mapIso_hom, asIso_hom] using hφq

end HodgeAtoms.Stack
