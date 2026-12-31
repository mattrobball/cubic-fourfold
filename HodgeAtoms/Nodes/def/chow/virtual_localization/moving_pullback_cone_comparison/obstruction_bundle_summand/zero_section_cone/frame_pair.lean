module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.frames
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.equation

public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory HomologicalComplex
open TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Extend a presentation by a summand `P` in degree minus one on which the differential and the arrow
vanish, and extend its bundle by the dual `N` of `P`. A chart with a conormal frame for the extended
presentation has frames for the original and for the extended one such that the equation of the cone for
the extended one is the equation for the first component together with the vanishing of the second. -/
theorem exists_conormalFrame_pair {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (C : RelativeDmCotangentPresentation f)
    {A B P : DifferentialStackModules X} (d : A ⟶ B)
    (ψ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      C.cotangentObject hX hS)
    {M N N₀ : StackFiniteLocallyFreeModule X}
    (e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ A.dual)
    (g : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual)
    (u : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod M N)) ≅ (A ⊞ P).dual)
    (hu1 : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)) ≫ e.hom =
      u.hom ≫ (MonoidalClosed.pre (biprod.inl : A ⟶ A ⊞ P)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))))
    (hu2 : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N)) ≫ g.hom =
      u.hom ≫ (MonoidalClosed.pre (biprod.inr : P ⟶ A ⊞ P)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))))
    (δ : N₀.carrier ⟶ M.carrier) (δ' : N₀.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier)
    (h1 : δ' ≫ stackFiniteLocallyFree_biprod_fst M N = δ)
    (h2 : δ' ≫ stackFiniteLocallyFree_biprod_snd M N = 0)
    (φ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (biprod.desc d 0 : A ⊞ P ⟶ B) (by decide)) ⟶ C.cotangentObject hX hS)
    (hφ : φ = Q.map (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)
      (biprod.fst : A ⊞ P ⟶ A) (𝟙 B) (by apply biprod.hom_ext' <;> simp)) ≫ ψ)
    (W : RelativeConeEmbeddingChart f) {n : ℕ}
    (w₀ : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s₀ : Fin n → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op W.point))
    (h : IsConormalFrame hX hS C (biprod.desc d 0 : A ⊞ P ⟶ B) φ _ u W w₀ s₀) :
    ∃ (l : ℕ) (w : letI := W.isClosedImmersion; Fin l → Γ(W.i.conormal.obj, ⊤))
      (s : Fin l → M.carrier.val.obj (op W.point)) (n' : ℕ)
      (w' : letI := W.isClosedImmersion; Fin n' → Γ(W.i.conormal.obj, ⊤))
      (s' : Fin n' → (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op W.point)),
      IsConormalFrame hX hS C d ψ M e W w s ∧
      IsConormalFrame hX hS C (biprod.desc d 0 : A ⊞ P ⟶ B) φ _ u W w' s' ∧
      ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (θ : x ⟶ W.point)
        (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op x)),
        ConePointEquationAt W w' δ' s' θ m ↔
          ConePointEquationAt W w δ s θ ((stackFiniteLocallyFree_biprod_fst M N).val.app (op x) m) ∧
            (stackFiniteLocallyFree_biprod_snd M N).val.app (op x) m = 0 := by
  have := W.isClosedImmersion
  let o : DifferentialStackModules X := 0
  have hc1 : (biprod.inl : A ⟶ A ⊞ P) ≫ biprod.desc d 0 = d ≫ 𝟙 B := by simp
  have hc2 : (biprod.inr : P ⟶ A ⊞ P) ≫ biprod.desc d 0 = (0 : P ⟶ o) ≫ (0 : o ⟶ B) := by simp
  have ha1 : Q.map (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)
      (biprod.inl : A ⟶ A ⊞ P) (𝟙 B) hc1) ≫ φ = ψ := by
    rw [hφ, ← Functor.map_comp_assoc, ← doubleMap_comp]
    simp
  have ha2 : Q.map (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)
      (biprod.inr : P ⟶ A ⊞ P) (0 : o ⟶ B) hc2) ≫ φ = 0 := by
    rw [hφ, ← Functor.map_comp_assoc, ← doubleMap_comp]
    have h0 : doubleMap (c := ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)
        ((biprod.inr : P ⟶ A ⊞ P) ≫ biprod.fst) ((0 : o ⟶ B) ≫ 𝟙 B)
        (show (biprod.inr ≫ biprod.fst) ≫ d = (0 : P ⟶ o) ≫ (0 : o ⟶ B) ≫ 𝟙 B by simp) = 0 := by
      ext <;> simp
    rw [h0, Functor.map_zero, zero_comp]
  have hrep := h.hasConormalRepresentative
  obtain ⟨l, w, s, hs⟩ := exists_conormalFrameSections hX hS C d ψ M e W
    (hrep.restrict_summand hX hS C d _ ψ φ biprod.inl (𝟙 B) hc1 biprod.fst biprod.inl_fst ha1 W)
  obtain ⟨r, v, t, ht⟩ := exists_conormalFrameSections hX hS C (0 : P ⟶ o) 0 N g W
    (hrep.restrict_summand hX hS C _ _ 0 φ biprod.inr (0 : o ⟶ B) hc2 biprod.snd biprod.inr_snd ha2 W)
  have ht' := ht.zero_arrow hX hS C _ _ N g W v t (0 : P ⟶ o)
  have hz : IsIso (biprod.desc (𝟙 B) (0 : o ⟶ B)) :=
    ⟨biprod.inl, by
      apply biprod.hom_ext'
      · simp
      · exact (isZero_zero _).eq_of_src _ _, by simp⟩
  have hn : IsIso (biprod.desc (biprod.inl : A ⟶ A ⊞ P) (biprod.inr : P ⟶ A ⊞ P)) := by
    have h1 : biprod.desc (biprod.inl : A ⟶ A ⊞ P) (biprod.inr : P ⟶ A ⊞ P) = 𝟙 _ := by
      apply biprod.hom_ext' <;> simp
    rw [h1]; infer_instance
  obtain ⟨s', hs', hs1, hs2⟩ := bigJFixed_frame_sum
    ({ neg := biprod.inl, zero := 𝟙 B, comm := hc1, arrow := ha1, dual := hu1 } :
      BigJFixedTermInclusion d (biprod.desc d 0 : A ⊞ P ⟶ B) ψ φ (stackFiniteLocallyFree_biprod_fst M N) e u)
    ({ neg := biprod.inr, zero := 0, comm := hc2, arrow := ha2, dual := hu2 } :
      BigJFixedTermInclusion (0 : P ⟶ o) (biprod.desc d 0 : A ⊞ P ⟶ B) 0 φ
        (stackFiniteLocallyFree_biprod_snd M N) g u) hn hz W hs ht'
  exact ⟨l, w, s, l + r, _, s', hs, hs', fun x θ m =>
    conePointEquationAt_append_zero h1 h2 W w s t s' hs1 hs2 θ m⟩

end HodgeAtoms
