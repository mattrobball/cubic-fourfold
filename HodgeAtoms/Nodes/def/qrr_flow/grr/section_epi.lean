module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
public section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Over a field a morphism of modules whose image contains a spanning family on global sections is an epimorphism. -/
theorem qrrFieldEpi {K : Type} [Field K] {M N : (Spec (.of K)).Modules} (f : M ⟶ N)
    {I : Type} (s : I → Γ(N, ⊤))
    (h : Submodule.span Γ(Spec (.of K), ⊤) (Set.range s) = ⊤)
    (hf : ∀ i, ∃ t, f.app ⊤ t = s i) : Epi f := by
  apply Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis f (B := fun _ : Unit => ⊤)
  · rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    refine ⟨⊤, ⟨(), rfl⟩, trivial, ?_⟩
    intro y _
    rwa [Subsingleton.elim y x]
  · intro _
    rw [← Scheme.Modules.Hom.coe_appₗ]
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := hf i
    exact ⟨t, (f.appₗ_apply ⊤ t).trans ht⟩

/-- A finite family of sections spanning after restriction to every field point presents a quasi-coherent finite type module as a quotient of a finite free module. -/
theorem qrrSectionEpi {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    {I : Type} [Finite I] (s : I → Γ(M, ⊤))
    (h : ∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ X),
      Submodule.span Γ(Spec (.of K), ⊤) (Set.range (fun i => g.pullbackSections M ⊤ (s i))) = ⊤) :
    ∃ φ : SheafOfModules.free I ⟶ M, Epi φ := by
  let F : X.Modules := SheafOfModules.free I
  let φ : F ⟶ M := M.freeHomEquiv.symm fun i => M.sectionsEquivTop.symm (s i)
  refine ⟨φ, epi_of_residueField_pullbacks_epi F M φ ?_⟩
  intro x
  let g := X.fromSpecResidueField x
  refine qrrFieldEpi _ _ (h _ g) ?_
  intro i
  let b := F.sectionsEquivTop (SheafOfModules.freeSection i)
  refine ⟨g.pullbackSections F ⊤ b, ?_⟩
  exact (g.pullbackSections_naturality F ⊤ φ b).trans
    (congrArg (g.pullbackSections M ⊤) (M.app_freeHomEquiv_symm_freeSection s i))

/-- Sections over the identity in the big presheaf that span on field tests generate the underlying module. -/
theorem qrrBigEpi {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    {I : Type} [Finite I] (b : I → Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤))
    (h : ∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ X),
      let p : Over.mk g ⟶ Over.mk (𝟙 X) := Over.homMk g (Category.comp_id g)
      Submodule.span Γ(Spec (.of K), ⊤) (Set.range (fun i => M.bigSectionsRestrict p (b i))) = ⊤) :
    ∃ φ : SheafOfModules.free I ⟶ M, Epi φ := by
  let s := fun i => ((Scheme.Modules.pullbackId X).hom.app M).app ⊤ (b i)
  have he (i : I) : Scheme.Hom.pullbackSections (𝟙 X) M ⊤ (s i) = b i := by
    have eq := Scheme.Hom.pullbackSections_id M ⊤ (s i)
    apply (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullbackId X).hom.app M).app ⊤)).1
    exact eq
  apply qrrSectionEpi M s
  intro K _ g
  let p : Over.mk g ⟶ Over.mk (𝟙 X) := Over.homMk g (Category.comp_id g)
  have eq : (fun i => g.pullbackSections M ⊤ (s i)) =
      (fun i => M.bigSectionsRestrict p (b i)) := by
    funext i
    rw [← he i]
    simpa only [Scheme.Hom.pullbackSectionsLE_top, Over.mk_hom] using! (M.bigSectionsRestrict_pullbackSectionsLE p ⊤ le_rfl le_rfl (s i)).symm
  rw [eq]
  exact h K g

end HodgeAtoms
