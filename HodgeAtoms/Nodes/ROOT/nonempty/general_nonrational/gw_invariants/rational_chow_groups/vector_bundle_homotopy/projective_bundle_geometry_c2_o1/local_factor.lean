module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A morphism of modules whose pullback along an open immersion vanishes is zero on the sections
over every open inside the image. -/
theorem app_opensFunctor_eq_zero_of_pullback_map {V Y : Scheme.{u}} (ι : V ⟶ Y)
    [IsOpenImmersion ι] {A B : Y.Modules} (f : A ⟶ B)
    (hf : (Scheme.Modules.pullback ι).map f = 0) (W : V.Opens) :
    f.app (ι ''ᵁ W) = 0 := by
  have hr : (Scheme.Modules.restrictFunctor ι).map f = 0 := by
    rw [← cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app B),
      (Scheme.Modules.restrictFunctorIsoPullback ι).hom.naturality, hf, comp_zero, zero_comp]
  have heq := Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom ι f W
  rw [hr] at heq
  simpa using heq.symm

/-- A morphism of scheme modules vanishes if it vanishes on the sections over small enough
neighbourhoods of every point. -/
theorem modules_hom_eq_zero_of_local {Y : Scheme.{u}} {A B : Y.Modules} (f : A ⟶ B)
    (h : ∀ x : Y, ∃ O : Y.Opens, x ∈ O ∧ ∀ W : Y.Opens, W ≤ O → f.app W = 0) : f = 0 := by
  apply Scheme.Modules.hom_ext
  intro W
  ext v
  apply TopCat.Presheaf.section_ext
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf _).obj B)
  intro x hx
  change B.presheaf.germ W x hx (f.app W v) =
    B.presheaf.germ W x hx ((0 : A ⟶ B).app W v)
  obtain ⟨O, hxO, hO⟩ := h x
  have hx' : x ∈ W ⊓ O := ⟨hx, hxO⟩
  have hzero : B.presheaf.map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op (f.app W v) = 0 := by
    rw [← Scheme.Modules.Hom.naturality_apply f, hO (W ⊓ O) inf_le_right]
    rfl
  have hz : (0 : A ⟶ B).app W v = 0 := rfl
  rw [← TopCat.Presheaf.germ_res_apply B.presheaf (homOfLE (inf_le_left : W ⊓ O ≤ W)) x hx'
    (f.app W v), hzero, hz, map_zero, map_zero]

/-- `δ ≫ (t ⊗ 𝟙)` is an epimorphism when `δ` is invertible and `t` is an epimorphism. -/
theorem epi_oplax_δ_comp_tensor {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal] (X M : C)
    [IsIso (Functor.OplaxMonoidal.δ F X M)] {L : D} (t : F.obj X ⟶ L) [Epi t]
    [(MonoidalCategory.tensorRight (F.obj M)).PreservesEpimorphisms] :
    Epi (Functor.OplaxMonoidal.δ F X M ≫ (t ⊗ₘ 𝟙 (F.obj M))) := by
  have h4 : Epi (t ⊗ₘ 𝟙 (F.obj M)) := by
    rw [MonoidalCategory.tensorHom_id]
    exact (MonoidalCategory.tensorRight (F.obj M)).map_epi t
  exact epi_comp' (IsIso.epi_of_iso _) h4

/-- Two epimorphisms onto invertible sheaves, the second onto a tensor product, with
`ker q ≫ f = 0` differ by an isomorphism. -/
theorem exists_iso_tensor_of_epi {X : Scheme.{u}} {A L L₂ N : X.Modules}
    [SheafOfModules.isInvertible X L] [SheafOfModules.isInvertible X L₂]
    [SheafOfModules.isInvertible X N] (q : A ⟶ L) [Epi q] (f : A ⟶ L₂ ⊗ N) [Epi f]
    (hker : kernel.ι q ≫ f = 0) : ∃ ψ : L ≅ L₂ ⊗ N, q ≫ ψ.hom = f := by
  haveI : SheafOfModules.isInvertible X (L₂ ⊗ N) := inferInstance
  obtain ⟨ψ, hψ, -⟩ := existsUnique_iso_of_epi_of_kernel_comp_zero q f hker
  exact ⟨ψ, hψ⟩

/-- A morphism that factors through `q` after pullback to open neighbourhoods of every point
vanishes on the kernel of `q`. -/
theorem kernel_comp_eq_zero_of_local_factor {Y : Scheme.{u}} {A O Z : Y.Modules} (q : A ⟶ O)
    (f : A ⟶ Z)
    (H : ∀ x : Y, ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι), x ∈ Set.range ι ∧
      ∃ h, (Scheme.Modules.pullback ι).map q ≫ h = (Scheme.Modules.pullback ι).map f) :
    kernel.ι q ≫ f = 0 := by
  apply modules_hom_eq_zero_of_local
  intro x
  obtain ⟨V, ι, _, hx, h, hh⟩ := H x
  refine ⟨ι.opensRange, hx, fun W hW => ?_⟩
  have hW' : ι ''ᵁ (ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_of_le_right hW]
  rw [← hW']
  apply app_opensFunctor_eq_zero_of_pullback_map
  rw [Functor.map_comp, ← hh, ← Functor.map_comp_assoc, kernel.condition, Functor.map_zero,
    zero_comp]

/-- Let `q` be a quotient of `π^*(D ⊗ M)` and `t` a quotient of `π^* D`, both onto invertible
sheaves. If `δ ≫ (t ⊗ 𝟙)` factors through `q` near every point, the two quotients differ by an
isomorphism. -/
theorem exists_iso_tensor_of_local_factor {T Y : Scheme.{u}} (π : Y ⟶ T) (D M : T.Modules)
    [SheafOfModules.isInvertible T M] {O O' : Y.Modules} [SheafOfModules.isInvertible Y O]
    [SheafOfModules.isInvertible Y O'] (q : (Scheme.Modules.pullback π).obj (D ⊗ M) ⟶ O') [Epi q]
    (t : (Scheme.Modules.pullback π).obj D ⟶ O) [Epi t]
    (H : ∀ x : Y, ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι), x ∈ Set.range ι ∧
      ∃ h, (Scheme.Modules.pullback ι).map q ≫ h = (Scheme.Modules.pullback ι).map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) D M ≫
          (t ⊗ₘ 𝟙 ((Scheme.Modules.pullback π).obj M)))) :
    ∃ ψ : O' ≅ O ⊗ (Scheme.Modules.pullback π).obj M,
      q ≫ ψ.hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) D M ≫
        (t ⊗ₘ 𝟙 ((Scheme.Modules.pullback π).obj M)) := by
  have hker := kernel_comp_eq_zero_of_local_factor q _ H
  haveI := tensorRight_preservesEpimorphisms ((Scheme.Modules.pullback π).obj M)
  haveI : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) D M) :=
    AlgebraicGeometry.Scheme.Modules.isIso_pullback_δ π D M
  haveI := epi_oplax_δ_comp_tensor (Scheme.Modules.pullback π) D M t
  haveI : SheafOfModules.isInvertible Y ((Scheme.Modules.pullback π).obj M) := inferInstance
  exact exists_iso_tensor_of_epi _ _ hker

end HodgeAtoms.Stack
