module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_stalk_kernel
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.Stalk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Right tensoring by any scheme module preserves epimorphisms. -/
theorem tensorRight_preservesEpimorphisms {X : Scheme.{u}} (N : X.Modules) :
    (MonoidalCategory.tensorRight N).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction
    ((ihom.adjunction N).ofNatIsoLeft
      (NatIso.ofComponents (fun Y => β_ N Y) (fun {_ _} f =>
        BraidedCategory.braiding_naturality_right N f)))

/-- Two epimorphisms from a scheme module into invertible sheaves whose stalk kernels satisfy
`ker q₁ ⊆ ker q₂` at every point factor uniquely through an isomorphism `L₁ ≅ L₂`. -/
theorem existsUnique_iso_of_epi_of_stalk_ker_le
    {X : Scheme.{u}} {A L₁ L₂ : X.Modules}
    (q₁ : A ⟶ L₁) (q₂ : A ⟶ L₂)
    [Epi q₁] [Epi q₂]
    [SheafOfModules.isInvertible X L₁] [SheafOfModules.isInvertible X L₂]
    (hstalk : ∀ x : X, LinearMap.ker (q₁.stalkₗ x) ≤ LinearMap.ker (q₂.stalkₗ x)) :
    ∃! ψ : L₁ ≅ L₂, q₁ ≫ ψ.hom = q₂ := by
  have hker : kernel.ι q₁ ≫ q₂ = 0 := by
    have h (x : X) (v) : (kernel.ι q₁ ≫ q₂).stalkₗ x v = 0 := by
      rw [Scheme.Modules.Hom.stalkₗ_comp, LinearMap.comp_apply]
      apply hstalk x
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp,
        kernel.condition, Scheme.Modules.Hom.stalkₗ_zero, LinearMap.zero_apply]
    apply Scheme.Modules.hom_ext
    intro U
    ext v
    apply TopCat.Presheaf.section_ext
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf _).obj L₂)
    intro x hx
    change L₂.presheaf.germ U x hx ((kernel.ι q₁ ≫ q₂).app U v) =
      L₂.presheaf.germ U x hx ((0 : kernel q₁ ⟶ L₂).app U v)
    rw [← Scheme.Modules.Hom.stalkₗ_germ, ← Scheme.Modules.Hom.stalkₗ_germ,
      Scheme.Modules.Hom.stalkₗ_zero, LinearMap.zero_apply]
    exact h x _
  let m := Abelian.epiDesc q₁ q₂ hker
  have hm : q₁ ≫ m = q₂ := Abelian.comp_epiDesc q₁ q₂ hker
  have : Epi m := epi_of_epi_fac hm
  have : IsIso m := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible m
  refine ⟨asIso m, hm, ?_⟩
  intro ψ hψ
  apply Iso.ext
  exact (cancel_epi q₁).mp (hψ.trans hm.symm)

/-- Two epimorphisms from a scheme module into invertible sheaves with `kernel.ι q₁ ≫ q₂ = 0`
factor uniquely through an isomorphism `L₁ ≅ L₂`. -/
theorem existsUnique_iso_of_epi_of_kernel_comp_zero
    {X : Scheme.{u}} {A L₁ L₂ : X.Modules}
    (q₁ : A ⟶ L₁) (q₂ : A ⟶ L₂)
    [Epi q₁] [Epi q₂]
    [SheafOfModules.isInvertible X L₁] [SheafOfModules.isInvertible X L₂]
    (hker : kernel.ι q₁ ≫ q₂ = 0) :
    ∃! ψ : L₁ ≅ L₂, q₁ ≫ ψ.hom = q₂ := by
  let m := Abelian.epiDesc q₁ q₂ hker
  have hm : q₁ ≫ m = q₂ := Abelian.comp_epiDesc q₁ q₂ hker
  have : Epi m := epi_of_epi_fac hm
  have : IsIso m := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible m
  refine ⟨asIso m, hm, ?_⟩
  intro ψ hψ
  apply Iso.ext
  exact (cancel_epi q₁).mp (hψ.trans hm.symm)

/-- For any base change `g : T' ⟶ T` and iso `e : g^* D ≅ D'`, there is an isomorphism
`f^* 𝒪_{P(D)}(1) ≅ 𝒪_{P(D')}(1)` intertwining the pulled-back degree-one quotients. -/
theorem schemeO1_baseChange_iso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    let q := (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
      (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
      (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
      (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D)
    let q' := (Scheme.Modules.pullback π').map e.hom ≫
      schemeQuasicoherentDegreeOneQuotient D'
    ∃ ψ : (Scheme.Modules.pullback f).obj (schemeTautologicalO1 D).obj ≅
        (schemeTautologicalO1 D').obj,
      q ≫ ψ.hom = q' := by
  intro f π π' hsq q q'
  obtain ⟨φ, hφ, he, k, hk, hf⟩ := projectiveBundleMap_relativeProj_square g D D' e
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback g D D' φ e.hom he k hk
  obtain ⟨Ψ, hΨ⟩ := tautologicalQuotient_factorization_transport g D D' e.hom f hsq k hf w ψ hψ
  let Ψ' : (Scheme.Modules.pullback f).obj (schemeTautologicalO1 D).obj ⟶
      (schemeTautologicalO1 D').obj :=
    eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫ Ψ
  have hΨ' : q ≫ Ψ' = q' := by
    simpa only [Ψ', q, q', Category.assoc] using hΨ
  have : Epi (schemeQuasicoherentDegreeOneQuotient D') := schemeTautologicalQuotient_epi D'
  have : IsIso ((Scheme.Modules.pullback π').map e.hom) :=
    ((Scheme.Modules.pullback π').mapIso e).isIso_hom
  have : Epi q' := epi_comp' (IsIso.epi_of_iso _) inferInstance
  have : Epi Ψ' := epi_of_epi_fac hΨ'
  have : SheafOfModules.isInvertible _
      ((Scheme.Modules.pullback f).obj (schemeTautologicalO1 D).obj) := by
    rw [← InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)]
    exact ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).property
  have : SheafOfModules.isInvertible _ (schemeTautologicalO1 D').obj :=
    (schemeTautologicalO1 D').property
  have : IsIso Ψ' := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible Ψ'
  exact ⟨asIso Ψ', hΨ'⟩

/-- Existential wrapper around `schemeO1_baseChange_iso` exposing `f` and `hsq` so callers
avoid re-elaborating `projectiveBundleMap` instances across module boundaries. -/
theorem schemeO1_baseChange_iso_exists {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    ∃ (f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
          Scheme.Modules.projectiveBundle (D.obj : T.Modules))
      (hsq : f ≫ Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
          Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules) ≫ g)
      (ψ : (Scheme.Modules.pullback f).obj (schemeTautologicalO1 D).obj ≅
          (schemeTautologicalO1 D').obj),
      f = @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)) ∧
      ((Scheme.Modules.pullbackComp (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)) g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D)) ≫ ψ.hom =
      (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules))).map e.hom ≫
        schemeQuasicoherentDegreeOneQuotient D' := by
  exact ⟨_, (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w,
    (schemeO1_baseChange_iso g D D' e).choose,
    rfl,
    (schemeO1_baseChange_iso g D D' e).choose_spec⟩

end HodgeAtoms.Stack
