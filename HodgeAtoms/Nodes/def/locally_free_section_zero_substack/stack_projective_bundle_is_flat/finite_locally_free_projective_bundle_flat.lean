module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.affine_projective_bundle_free_flat
import Hironaka.Scheme.Modules.AffineLocal
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For any scheme `T` and finite locally free `𝒪_T`-module `M`, the projective bundle projection
`M.obj.projectiveBundleπ : P_T(M) ⟶ T` is flat. -/
@[blueprint "finite_locally_free_projective_bundle_flat"]
theorem finiteLocallyFree_projectiveBundle_isFlat
    {T : Scheme.{u}} (M : FiniteLocallyFreeSheaf T) :
    Flat M.obj.projectiveBundleπ := by
  have hloc : ∀ x : T, ∃ (V : T.Opens) (_ : IsAffineOpen V),
      x ∈ V ∧ Module.Finite Γ(T, V) Γ(M.obj, V) ∧ Module.Free Γ(T, V) Γ(M.obj, V) := by
    intro x
    obtain ⟨W, hxW, σ, hσIso, hσFin⟩ := M.exists_generatingSections x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    have hV : IsAffineOpen V := hV
    have hVW : V ≤ W := hVW
    let j : Spec Γ(T, V) ⟶ W.toScheme := hV.isoSpec.inv ≫ T.homOfLE hVW
    have hj : j ≫ W.ι = hV.fromSpec := by
      rw [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.fromSpec]
    let Φ := (Scheme.Modules.overEquiv W).functor ⋙ Scheme.Modules.restrictFunctor j
    have : PreservesColimitsOfSize.{u, u} Φ :=
      ((Scheme.Modules.overEquiv W).toAdjunction.comp
        (Scheme.Modules.restrictAdjunction j)).leftAdjoint_preservesColimits
    let η : SheafOfModules.unit _ ≅ Φ.obj (SheafOfModules.unit _) :=
      ((Scheme.Modules.restrictFunctor j).mapIso
        (Opens.sheafOfModulesEquivOverUnit W T.ringCatSheaf) ≪≫
        Scheme.Modules.restrictUnitIso j).symm
    let eRestrict : Φ.obj (M.obj.over W) ≅ M.obj.restrict hV.fromSpec :=
      (Scheme.Modules.restrictFunctor j).mapIso ((Scheme.Modules.overFunctorEquiv W).app M.obj) ≪≫
        ((Scheme.Modules.restrictFunctorComp j W.ι).app M.obj).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hj).app M.obj
    have : IsIso σ.π := hσIso
    let eFree : SheafOfModules.free σ.I ≅ M.obj.restrict hV.fromSpec :=
      SheafOfModules.mapFreeIso Φ σ.I η ≪≫ Φ.mapIso (asIso σ.π) ≪≫ eRestrict
    let eMod : ModuleCat.of Γ(T, V) (σ.I →₀ Γ(T, V)) ≅
        moduleSpecΓFunctor.obj (M.obj.restrict hV.fromSpec) :=
      tilde.toTildeΓNatIso.app (ModuleCat.of Γ(T, V) (σ.I →₀ Γ(T, V))) ≪≫
        moduleSpecΓFunctor.mapIso (tildeFinsupp σ.I) ≪≫
        moduleSpecΓFunctor.mapIso eFree
    let eLin : (σ.I →₀ Γ(T, V)) ≃ₗ[Γ(T, V)] Γ(M.obj, V) :=
      eMod.toLinearEquiv.trans (M.obj.topSectionsEquiv hV).symm
    exact ⟨V, hV, hxV, Module.Finite.equiv eLin, Module.Free.of_equiv eLin⟩
  choose V hV hxV hfin hfree using hloc
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := @RingHom.Flat.{u})
  refine IsZariskiLocalAtTarget.of_iSup_eq_top V
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩) fun x => ?_
  let V' : T.affineOpens := ⟨V x, hV x⟩
  have h₁ : IsPullback ((projectiveBundleGluingData M.obj).natTrans.app V')
      (colimit.ι (projectiveBundleGluingData M.obj).functor V') (V x).ι
      M.obj.projectiveBundleπ :=
    (projectiveBundleGluingData M.obj).isPullback_natTrans_ι_toBase V'
  have h₂ := isPullback_morphismRestrict M.obj.projectiveBundleπ (V x)
  have : Module.Finite Γ(T, V x) Γ(M.obj, V x) := hfin x
  have : Module.Free Γ(T, V x) Γ(M.obj, V x) := hfree x
  have : Flat ((projectiveBundleGluingData M.obj).natTrans.app V') := by
    change Flat (affineProjectiveBundle.π Γ(T, V x) Γ(M.obj, V x) ≫ (hV x).isoSpec.inv)
    have := affineProjectiveBundle_isFlat_of_finiteFree Γ(T, V x) Γ(M.obj, V x)
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff @Flat.{u}
    (Arrow.isoMk (h₁.flip.isoIsPullback _ _ h₂.flip) (Iso.refl _)
      ((h₁.flip.isoIsPullback_hom_snd _ _ h₂.flip).trans (Category.comp_id _).symm))).mp this

end HodgeAtoms.Stack
