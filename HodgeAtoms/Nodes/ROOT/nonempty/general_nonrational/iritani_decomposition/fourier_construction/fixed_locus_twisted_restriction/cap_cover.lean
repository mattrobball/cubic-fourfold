module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- Affine charts in an fppf atlas are cover-dense in the quotient. -/
theorem bigJFixed_cap_cover {U X : StackInGroupoids.{0}} (t : StackInGroupoids.Hom U X)
    (cover : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : U.toSchPseudofunctor.CoGrothendieck) (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) :
    let I := fun (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) =>
      {y : U.toSchPseudofunctor.obj ⟨op (Spec R)⟩ // (t.app ⟨op (Spec R)⟩).toFunctor.obj y = x}
    let p := fun i : Σ R, Σ x, I R x =>
      (⟨Spec i.1, i.2.1⟩ : X.toSchPseudofunctor.CoGrothendieck)
    (inducedFunctor p).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) := by
  intro I p
  refine ⟨fun x => ?_⟩
  obtain ⟨y, f, hf, hp, hs⟩ := cover x
  let C := y.base.affineCover
  let g (k : C.I₀) : Spec Γ(C.X k, ⊤) ⟶ y.base := (C.X k).isoSpec.inv ≫ C.f k
  let z (k : C.I₀) := (U.toSchPseudofunctor.map (g k).op.toLoc).toFunctor.obj y.fiber
  let j (k : C.I₀) : Σ R, Σ x, I R x := ⟨_, _, z k, rfl⟩
  let q (k : C.I₀) : (⟨_, z k⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ y := ⟨g k, 𝟙 _⟩
  let m (k : C.I₀) : p (j k) ⟶ x := (Pseudofunctor.CoGrothendieck.map t).map (q k) ≫ f
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  have h : Presieve.ofArrows (fun k => Spec Γ(C.X k, ⊤)) (fun k => (m k).base) ∈
      Scheme.fppfPrecoverage x.base := by
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    constructor
    · intro s
      obtain ⟨u, rfl⟩ := hs.surj s
      obtain ⟨k,v,hv⟩ := C.exists_eq u
      obtain ⟨w, hw⟩ := (C.X k).isoSpec.inv.surjective v
      refine ⟨k, w, ?_⟩
      change (((C.X k).isoSpec.inv ≫ C.f k) ≫ f.base) w = _
      exact congrArg (fun r => f.base r) ((congrArg (fun q => C.f k q) hw).trans hv)
    · intro k
      let r : y.base ⟶ x.base := f.base
      have : Flat r := hf
      have : LocallyOfFinitePresentation r := hp
      change Flat (((C.X k).isoSpec.inv ≫ C.f k) ≫ r) ∧ LocallyOfFinitePresentation (((C.X k).isoSpec.inv ≫ C.f k) ≫ r)
      constructor <;> infer_instance
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
  erw [Sieve.generate_le_iff]
  rintro _ _ ⟨k⟩
  exact ⟨_, m k, 𝟙 _, Presieve.in_coverByImage (inducedFunctor p)
    (Y := (j k : InducedCategory _ p)) (m k), (Category.id_comp _).symm⟩
end HodgeAtoms
