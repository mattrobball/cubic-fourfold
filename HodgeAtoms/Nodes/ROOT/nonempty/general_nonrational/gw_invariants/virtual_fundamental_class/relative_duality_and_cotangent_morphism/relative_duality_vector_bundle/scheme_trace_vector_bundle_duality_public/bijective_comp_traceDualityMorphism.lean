module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
import StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaDual

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Composing with the trace-duality morphism is bijective on maps out of a dualizable object,
when the pairing and the trace are perfect on the pullback of that object. -/
theorem bijective_comp_traceDualityMorphism
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.Monoidal] {X T E : A} {U : B}
    (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U) (Z Z' : B) [ExactPairing Z Z']
    (hev : Function.Bijective (fun t : L.obj Z ⟶ T => (t ▷ X) ≫ ev))
    (htr : Function.Bijective (fun t : L.obj Z ⊗ X ⟶ E => R.map t ≫ tr)) :
    Function.Bijective (fun s : Z ⟶ R.obj T => s ≫ traceDualityMorphism adj ev tr) := by
  letI := adj.rightAdjointLaxMonoidal
  haveI : IsIso (Stacks.CategoryTheory.ProjectionFormula.projection L adj Z) :=
    Stacks.CategoryTheory.ProjectionFormula.isIso_projection L adj Z Z'
  haveI : IsIso ((Stacks.CategoryTheory.ProjectionFormula.projection L adj Z).app X) :=
    NatIso.isIso_app_of_isIso _ _
  let π : Z ⊗ R.obj X ≅ R.obj (L.obj Z ⊗ X) :=
    asIso ((Stacks.CategoryTheory.ProjectionFormula.projection L adj Z).app X)
  let e : R.obj X ⊗ Z ≅ R.obj (L.obj Z ⊗ X) := β_ (R.obj X) Z ≪≫ π
  have hπ : π.hom = adj.homEquiv (Z ⊗ R.obj X) (L.obj Z ⊗ X)
      (Functor.OplaxMonoidal.δ L Z (R.obj X) ≫ L.obj Z ◁ adj.counit.app X) := by
    change (Stacks.CategoryTheory.ProjectionFormula.projection L adj Z).app X = _
    rw [Stacks.CategoryTheory.ProjectionFormula.projection_app, adj.homEquiv_unit,
      Functor.map_comp]
  have hπc : L.map π.hom ≫ adj.counit.app (L.obj Z ⊗ X) =
      Functor.OplaxMonoidal.δ L Z (R.obj X) ≫ L.obj Z ◁ adj.counit.app X := by
    rw [hπ]
    exact (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  have hkey (t : L.obj Z ⟶ T) :
      adj.homEquiv Z T t ▷ R.obj X ≫ Functor.LaxMonoidal.μ R T X =
        π.hom ≫ R.map (t ▷ X) := by
    have ht : L.map (adj.homEquiv Z T t) ≫ adj.counit.app T = t :=
      (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit]
    calc L.map (adj.homEquiv Z T t ▷ R.obj X ≫ Functor.LaxMonoidal.μ R T X) ≫
          adj.counit.app (T ⊗ X)
        = L.map (adj.homEquiv Z T t ▷ R.obj X) ≫
            Functor.OplaxMonoidal.δ L (R.obj T) (R.obj X) ≫
            (adj.counit.app T ⊗ₘ adj.counit.app X) := by
          rw [Functor.map_comp, Category.assoc, adj.map_μ_comp_counit_app_tensor]
      _ = Functor.OplaxMonoidal.δ L Z (R.obj X) ≫
            (L.map (adj.homEquiv Z T t) ▷ L.obj (R.obj X)) ≫
            (adj.counit.app T ⊗ₘ adj.counit.app X) := by
          rw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
      _ = Functor.OplaxMonoidal.δ L Z (R.obj X) ≫ L.obj Z ◁ adj.counit.app X ≫ t ▷ X := by
          rw [whiskerRight_comp_tensorHom, ht, tensorHom_def']
          rfl
      _ = L.map (π.hom ≫ R.map (t ▷ X)) ≫ adj.counit.app (T ⊗ X) := by
          rw [Functor.map_comp, Category.assoc]
          erw [adj.counit_naturality]
          rw [reassoc_of% hπc]
  have hfun : (fun s : Z ⟶ R.obj T => s ≫ traceDualityMorphism adj ev tr) =
      (ihom.adjunction (R.obj X)).homEquiv Z U ∘ (fun φ => e.hom ≫ φ) ∘
        (fun t : L.obj Z ⊗ X ⟶ E => R.map t ≫ tr) ∘
        (fun t : L.obj Z ⟶ T => (t ▷ X) ≫ ev) ∘ (adj.homEquiv Z T).symm := by
    funext s
    obtain ⟨t, rfl⟩ := (adj.homEquiv Z T).surjective s
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    apply ((ihom.adjunction (R.obj X)).homEquiv Z U).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm,
      traceDualityMorphism_uncurry]
    change R.obj X ◁ adj.homEquiv Z T t ≫ _ = _
    rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% (hkey t)]
    simp only [e, Iso.trans_hom, Functor.map_comp, Category.assoc]
  have hcomp : Function.Bijective (fun φ : R.obj (L.obj Z ⊗ X) ⟶ U => e.hom ≫ φ) :=
    ⟨fun _ _ h => (cancel_epi e.hom).1 h, fun ψ => ⟨e.inv ≫ ψ, e.hom_inv_id_assoc ψ⟩⟩
  rw [hfun]
  exact (Equiv.bijective _).comp
    (hcomp.comp (htr.comp (hev.comp (adj.homEquiv Z T).symm.bijective)))

end HodgeAtoms
