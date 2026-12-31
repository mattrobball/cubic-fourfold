module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.kaehler_flat_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.stalk_h1_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation.stalk_kaehler_finite

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

/-- Smoothness of `f` after precomposition by a smooth morphism implies smoothness
at each point in the image of that morphism, provided `f` is locally of finite
presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective.pointwise_smooth_cancellation"]
theorem pointwise_smooth_cancellation {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
    (he : Smooth e) (hcomp : Smooth (e ≫ f)) (hf : LocallyOfFinitePresentation f)
    (x : W) : e x ∈ f.smoothLocus := by
  rw [Scheme.Hom.mem_smoothLocus]
  -- the three stalks and the two stalk maps
  let φ := (f.stalkMap (e x)).hom
  let ψ := (e.stalkMap x).hom
  have hψs : ψ.FormallySmooth :=
    Scheme.Hom.mem_smoothLocus.mp (by rw [e.smoothLocus_eq_top]; trivial)
  have hcs : (ψ.comp φ).FormallySmooth := by
    have h := Scheme.Hom.mem_smoothLocus.mp
      (show x ∈ (e ≫ f).smoothLocus by rw [(e ≫ f).smoothLocus_eq_top]; trivial)
    rwa [Scheme.Hom.stalkMap_comp] at h
  have hψf : ψ.Flat := Flat.stalkMap e x
  have hfin := stalk_kaehler_finite f (e x)
  algebraize [(f.stalkMap (e x)).hom, (e.stalkMap x).hom,
    (e.stalkMap x).hom.comp (f.stalkMap (e x)).hom]
  have : IsLocalHom (algebraMap (U.presheaf.stalk (e x)) (W.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (e.stalkMap x).hom)
  have : Module.FaithfullyFlat (U.presheaf.stalk (e x)) (W.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  show Algebra.FormallySmooth (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x))
  rw [Algebra.formallySmooth_iff]
  refine ⟨?_, ?_⟩
  · have := kaehler_flat_descent (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x))
      (W.presheaf.stalk x)
    have : Module.Free (U.presheaf.stalk (e x))
        Ω[U.presheaf.stalk (e x)⁄V.presheaf.stalk (f (e x))] :=
      Module.free_of_flat_of_isLocalRing
    infer_instance
  · have hinj := stalk_h1_injective e f x
    have : Subsingleton (Algebra.H1Cotangent (V.presheaf.stalk (f (e x))) (W.presheaf.stalk x)) :=
      ((Algebra.formallySmooth_iff _ _).mp inferInstance).2
    have : Subsingleton (W.presheaf.stalk x ⊗[U.presheaf.stalk (e x)]
        Algebra.H1Cotangent (V.presheaf.stalk (f (e x))) (U.presheaf.stalk (e x))) :=
      hinj.subsingleton
    exact Module.FaithfullyFlat.lTensor_reflects_triviality (U.presheaf.stalk (e x))
      (W.presheaf.stalk x) _
