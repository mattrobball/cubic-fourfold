module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

private theorem coneSpecialization_localAffineBasis
    {M : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule M)
    (x : M.toSchPseudofunctor.CoGrothendieck) (z : x.base) :
    ∃ V : x.base.Opens, z ∈ V ∧ ∃ n : ℕ,
      ∀ {x' : M.toSchPseudofunctor.CoGrothendieck} (t : x' ⟶ x),
        Set.range t.base ⊆ (V : Set x.base) →
        Nonempty (Module.Basis (Fin n) Γ(x'.base, ⊤) (B.carrier.val.obj (op x'))) := by
  classical
  let E := B.pullback x
  obtain ⟨𝒱, h𝒱⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  obtain ⟨i, p, hp⟩ := 𝒱.exists_eq z
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 i
  let := Fintype.ofFinite I
  let e₀ : (FiniteLocallyFreeSheaf.pullback (𝒱.f i)).obj E ≅
      FiniteLocallyFreeSheaf.free (𝒱.X i) I :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
      e ≪≫ (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm)
  refine ⟨(𝒱.f i).opensRange, ⟨p, hp⟩, Fintype.card I, ?_⟩
  intro x' t ht
  let u := IsOpenImmersion.lift (𝒱.f i) t.base ht
  have hu : u ≫ 𝒱.f i = t.base := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨trans, eΓ, _⟩ := stackFiniteLocallyFree_pullback_trans B
  let iso : B.pullback x' ≅ FiniteLocallyFreeSheaf.free x'.base I :=
    (trans t).symm ≪≫ (eqToIso (congrArg FiniteLocallyFreeSheaf.pullback hu)).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp u (𝒱.f i)).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullback u).mapIso e₀ ≪≫
      FiniteLocallyFreeSheaf.pullbackFreeIso u I
  let lin : B.carrier.val.obj (op x') ≃ₗ[Γ(x'.base, ⊤)] Γ((FiniteLocallyFreeSheaf.free x'.base I).obj, ⊤) := (eΓ x' ≪≫ (SheafOfModules.evaluation x'.base.ringCatSheaf (op ⊤)).mapIso
    ((ObjectProperty.ι _).mapIso iso)).toLinearEquiv
  exact ⟨(Module.Basis.ofRepr (lin.trans
    ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := x'.base) I ⊤).trans
      (Finsupp.linearEquivFunOnFinite _ _ I).symm))).reindex (Fintype.equivFin I)⟩

/-- A single principal neighborhood gives fixed ranks and bases on both sides of
a closed immersion, uniformly under further affine open restrictions. -/
theorem coneSpecialization_simultaneousAffineBases
    {W M : StackInGroupoids.{0}} (w : StackInGroupoids.Hom W M)
    (B : StackFiniteLocallyFreeModule M) (U : StackFiniteLocallyFreeModule W)
    {x : M.toSchPseudofunctor.CoGrothendieck} {y : W.toSchPseudofunctor.CoGrothendieck}
    (φ : (map w).obj y ⟶ x) [IsAffine x.base] [IsAffine y.base] [IsClosedImmersion φ.base]
    (z : y.base) :
    ∃ r : Γ(x.base, ⊤), φ.base z ∈ x.base.basicOpen r ∧ ∃ n l : ℕ,
      ∀ {x' : M.toSchPseudofunctor.CoGrothendieck} {y' : W.toSchPseudofunctor.CoGrothendieck}
        [IsAffine x'.base] [IsAffine y'.base] (t : x' ⟶ x) (t' : y' ⟶ y),
        IsOpenImmersion t.base → IsOpenImmersion t'.base →
        Set.range t.base ⊆ (x.base.basicOpen r : Set x.base) →
        Set.range (t'.base ≫ φ.base) ⊆ (x.base.basicOpen r : Set x.base) →
        Nonempty (Module.Basis (Fin n) Γ(x'.base, ⊤) (B.carrier.val.obj (op x'))) ∧
        Nonempty (Module.Basis (Fin l) Γ(y'.base, ⊤) (U.carrier.val.obj (op y'))) := by
  obtain ⟨V, hz, n, hB⟩ := coneSpecialization_localAffineBasis B x (φ.base z)
  obtain ⟨T, ht, l, hU⟩ := coneSpecialization_localAffineBasis U y z
  obtain ⟨S, hS, hpre⟩ := φ.base.isClosedEmbedding.isInducing.isOpen_iff.mp T.isOpen
  let O : x.base.Opens := V ⊓ ⟨S, hS⟩
  have hs : φ.base z ∈ S := show z ∈ φ.base ⁻¹' S by rw [hpre]; exact ht
  obtain ⟨r, hr, hzr⟩ := (isAffineOpen_top x.base).exists_basicOpen_le
    (V := O) ⟨φ.base z, hz, hs⟩ (by trivial)
  refine ⟨r, hzr, n, l, ?_⟩
  intro x' y' _ _ t t' _ _ h₁ h₂
  refine ⟨hB t (fun _ ha => (hr (h₁ ha)).1), hU t' ?_⟩
  rw [← hpre]
  rintro _ ⟨a, rfl⟩
  exact (hr (h₂ ⟨a, rfl⟩)).2

end HodgeAtoms
