module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_cartesian_map_of_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.CommRingCat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Affine-compatible base change of the dual projective bundle preserves its tautological
Serre twisting sheaf. -/
@[blueprint "fiber_iso_o1_compat"]
theorem fiber_iso_o1_compat
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : T.Modules) (hE : Scheme.Modules.isFiniteLocallyFree T E) :
    let E₀ : FiniteLocallyFreeSheaf T := ⟨E, hE⟩
    let E' : FiniteLocallyFreeSheaf T' := (FiniteLocallyFreeSheaf.pullback g).obj E₀
    let D := HodgeAtoms.Stack.dualQuasicoherent E₀
    let D' := HodgeAtoms.Stack.dualQuasicoherent E'
    let F : T.Modules := D.obj
    let F' : T'.Modules := D'.obj
    letI : F.IsQuasicoherent := D.property
    letI : F'.IsQuasicoherent := D'.property
    let φ : (Scheme.Modules.pullback g).obj F ≅ F' :=
      HodgeAtoms.Stack.dualPullbackIsoOfIso g E₀ E' (Iso.refl _)
    let relativeO1 := HodgeAtoms.Stack.schemeTautologicalO1 D
    let fiberO1 := HodgeAtoms.Stack.schemeTautologicalO1 D'
    ∀ (θ : F'.projectiveBundle ≅ pullback F.projectiveBundleπ g)
      (k : F'.projectiveBundle ⟶ F.projectiveBundle),
      θ.hom ≫ pullback.fst F.projectiveBundleπ g = k →
      HodgeAtoms.Stack.ProjectiveBundleMapAgreesOnAffines g F F' φ k →
      Nonempty ((InvertibleSheaf.pullback k).obj relativeO1 ≅
        fiberO1) := by
  intro E₀ E' D D' F F' φ relativeO1 fiberO1 θ k hk hagree
  classical
  -- Source charts that sit over some affine of `T`. Their projective-bundle charts cover `P(F')`.
  let Good : Type _ :=
    {V : T'.affineOpens // ∃ U : T.affineOpens, (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)}
  let chosenU : Good → T.affineOpens := fun i => Classical.choose i.2
  have chosenU_spec (i : Good) : (i.1 : T'.Opens) ≤ g ⁻¹ᵁ (chosenU i : T.Opens) :=
    Classical.choose_spec i.2
  let 𝒰 : Scheme.OpenCover F'.projectiveBundle :=
    { I₀ := Good
      X := fun i => (projectiveBundleFunctor F').obj i.1
      f := fun i => colimit.ι (projectiveBundleGluingData F').functor i.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => (projectiveBundleGluingData F').cover.map_prop i.1⟩
        obtain ⟨U, hUaff, hfxU, -⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
            (TopologicalSpace.Opens.mem_top (g (F'.projectiveBundleπ x)))
        obtain ⟨V, hVaff, hxV, hVU⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens
            (show F'.projectiveBundleπ x ∈ g ⁻¹ᵁ U from hfxU)
        refine ⟨⟨⟨V, hVaff⟩, ⟨⟨U, hUaff⟩, hVU⟩⟩, ?_⟩
        have hxrange : x ∈ (projectiveBundleGluingData F').toBase ⁻¹'
            Set.range (T'.directedAffineCover.f ⟨V, hVaff⟩) :=
          ⟨⟨F'.projectiveBundleπ x, hxV⟩, rfl⟩
        rwa [(projectiveBundleGluingData F').preimage_toBase_eq_range_ι ⟨V, hVaff⟩] at hxrange }
  -- On each qualifying chart, `k` and the canonical projective-bundle map of `φ`
  -- are both induced by maps of sections agreeing by their defining formulas.
  have hkf : k = Scheme.Modules.projectiveBundleMap g F F' φ.hom := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    obtain ⟨σ, hσ, hs, heqk⟩ := hagree (chosenU i) i.1 (chosenU_spec i)
    obtain ⟨m, hm, hsm, heqf⟩ :=
      Scheme.Modules.projectiveBundleMap_chart g F F' φ.hom (chosenU i) i.1 (chosenU_spec i)
    have hσm : σ = m := by
      ext s
      rw [hσ s, hm s, Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]; rfl
    subst hσm
    change colimit.ι (projectiveBundleGluingData F').functor i.1 ≫ k =
      colimit.ι (projectiveBundleGluingData F').functor i.1 ≫
        Scheme.Modules.projectiveBundleMap g F F' φ.hom
    rw [heqk, heqf]
  rw [hkf]
  exact ⟨HodgeAtoms.Stack.schemeTautologicalO1BaseChange g D D' φ⟩

end HodgeAtoms
