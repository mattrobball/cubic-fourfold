module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.bundle_point
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Modules.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
import Hironaka.Scheme.Modules.Sections

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

/-- The projective bundle of a quasi-coherent module over an affine open subset is the projective
bundle of the module of sections, compatibly with restriction. -/
theorem exists_bundleChart :
    ∃ j : ∀ U : X.affineOpens, affineProjectiveBundle Γ(X, U) Γ(E, U) ⟶ E.projectiveBundle,
      (∀ U : X.affineOpens, IsPullback (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) (j U)
        U.2.fromSpec E.projectiveBundleπ) ∧
      ∀ (U V : X.affineOpens) (h : U.1 ≤ V.1)
        (hs : Submodule.span Γ(X, U) (Set.range (E.restrictionMap h)) = ⊤),
        affineProjectiveBundle.map (X.presheaf.map (homOfLE h).op).hom (E.restrictionMap h) hs ≫
          j V = j U := by
  refine ⟨fun U => colimit.ι (projectiveBundleGluingData E).functor U, fun U => ?_,
    fun U V h hs => ?_⟩
  · have h : IsPullback (affineProjectiveBundle.π Γ(X, U) Γ(E, U) ≫ U.2.isoSpec.inv)
        (colimit.ι (projectiveBundleGluingData E).functor U) U.1.ι E.projectiveBundleπ :=
      (projectiveBundleGluingData E).isPullback_natTrans_ι_toBase U
    refine h.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (IsAffineOpen.isoSpec_hom_fromSpec U.2).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hUV : U ≤ V := h
    exact colimit.w (projectiveBundleGluingData E).functor (homOfLE hUV)

/-- The point with values in the function field given by an affine open subset. -/
theorem specMap_algebraMap_fromSpec [IsIntegral X] (U : X.affineOpens) [Nonempty U.1] :
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField)) ≫ U.2.fromSpec =
      X.fromSpecStalk (genericPoint X) :=
  U.2.fromSpecStalk_eq_fromSpecStalk
    (((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr (by simpa using ‹Nonempty U.1›))

/-- A point over the generic point of `X` of a scheme over the projective bundle of `E` is given
over every affine open subset by a linear map on the sections of `E`; these linear maps agree
under restriction up to nonzero constants. -/
theorem exists_generic_linearMap [IsIntegral X] {Y : Scheme.{u}} (i : Y ⟶ E.projectiveBundle)
    (q : Spec (.of X.functionField) ⟶ Y)
    (hq : q ≫ i ≫ E.projectiveBundleπ = X.fromSpecStalk (genericPoint X)) :
    ∃ (j : ∀ U : X.affineOpens, affineProjectiveBundle Γ(X, U) Γ(E, U) ⟶ E.projectiveBundle)
      (l : ∀ (U : X.affineOpens) [Nonempty U.1], Γ(E, U) →ₗ[Γ(X, U)] X.functionField),
      (∀ U : X.affineOpens, IsPullback (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) (j U)
        U.2.fromSpec E.projectiveBundleπ) ∧
      (∀ (U : X.affineOpens) [Nonempty U.1], ∃ (s : Γ(E, U)) (hs : l U s ≠ 0),
        bundlePoint (l U) s hs ≫ j U = q ≫ i) ∧
      ∀ (U V : X.affineOpens) [Nonempty U.1] [Nonempty V.1] (h : U.1 ≤ V.1),
        ∃ c : X.functionField, c ≠ 0 ∧ ∀ m, l U (E.restrictionMap h m) = c * l V m := by
  obtain ⟨j, hj, hjj⟩ := exists_bundleChart E
  have hl : ∀ (U : X.affineOpens) [Nonempty U.1],
      ∃ (l : Γ(E, U) →ₗ[Γ(X, U)] X.functionField) (s : Γ(E, U)) (hs : l s ≠ 0),
        bundlePoint l s hs ≫ j U = q ≫ i := by
    intro U _
    obtain ⟨p, hp1, hp2⟩ := (hj U).exists_lift
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField))) (q ≫ i)
      (by rw [specMap_algebraMap_fromSpec, Category.assoc, hq])
    obtain ⟨l, s, hs, rfl⟩ := exists_bundlePoint p hp1
    exact ⟨l, s, hs, hp2⟩
  choose l s hs hls using hl
  refine ⟨j, l, hj, fun U _ => ⟨s U, hs U, hls U⟩, fun U V _ _ h => ?_⟩
  have hspan := Scheme.Modules.span_range_restrictionMap_eq_top E U.2 V.2 h
  have hφ (r : Γ(X, V)) : algebraMap Γ(X, U) X.functionField
      ((X.presheaf.map (homOfLE h).op).hom r) = algebraMap Γ(X, V) X.functionField r :=
    X.presheaf.germ_res_apply (homOfLE h) _ _ r
  let l' : Γ(E, V) →ₗ[Γ(X, V)] X.functionField :=
    { toFun := fun m => l U (E.restrictionMap h m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r a => by
        rw [map_smulₛₗ, map_smul, Algebra.smul_def, hφ, RingHom.id_apply, Algebra.smul_def] }
  obtain ⟨m, hm⟩ : ∃ m, l U (E.restrictionMap h m) ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : Submodule.span Γ(X, U) (Set.range (E.restrictionMap h)) ≤ LinearMap.ker (l U) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      exact h0 m
    rw [hspan] at h1
    exact hs U (h1 (Submodule.mem_top (x := s U)))
  have hm' : l' m ≠ 0 := hm
  have e1 := bundlePoint_comp_map (X.presheaf.map (homOfLE h).op).hom (E.restrictionMap h) hspan
    hφ l' (l U) (fun _ => rfl) m hm' hm
  have e2 : bundlePoint (l V) (s V) (hs V) = bundlePoint l' m hm' := by
    refine (hj V).hom_ext ?_ ?_
    · rw [bundlePoint_π, bundlePoint_π]
    · rw [← e1, Category.assoc, hjj, bundlePoint_eq (l U) hm (hs U), hls, hls]
  exact exists_mul_of_bundlePoint_eq (hs V) hm' e2

end HodgeAtoms
