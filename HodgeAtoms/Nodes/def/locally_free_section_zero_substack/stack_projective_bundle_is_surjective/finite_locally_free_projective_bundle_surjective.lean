module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_surjective.affine_projective_bundle_free_surjective
import Hironaka.Scheme.Modules.AffineLocal
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For any scheme `T` and finite locally free `𝒪_T`-module `M` of everywhere positive rank,
the projective bundle projection `M.obj.projectiveBundleπ : P_T(M) ⟶ T` is surjective:
surjectivity is Zariski-local on the target, and over an affine open where the sections are
free of positive rank the affine projective bundle projection is surjective. -/
@[blueprint "finite_locally_free_projective_bundle_surjective"]
theorem finiteLocallyFree_projectiveBundle_isSurjective
    {T : Scheme.{u}} (M : FiniteLocallyFreeSheaf T) (hr : ∀ x, 1 ≤ FiniteLocallyFreeSheaf.rank M x) :
    Surjective M.obj.projectiveBundleπ := by
  have hloc : ∀ x : T, ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
      (V : T.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      Module.Finite Γ(T, V) Γ(M.obj, V) ∧ Nonempty (Module.Basis ι Γ(T, V) Γ(M.obj, V)) := by
    intro x
    obtain ⟨W, hxW, σ, hσIso, hσFin⟩ := M.exists_generatingSections x
    haveI : IsIso σ.π := hσIso
    have hne : Nonempty σ.I := by
      have hcard := FiniteLocallyFreeSheaf.rank_apply_eq_natCard M hxW σ
      have hpos : 0 < Nat.card σ.I := hcard.symm ▸ hr x
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have hzero : Nat.card σ.I = 0 := Nat.card_eq_zero.mpr (Or.inl hcon)
      omega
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
    let eFree : SheafOfModules.free σ.I ≅ M.obj.restrict hV.fromSpec :=
      SheafOfModules.mapFreeIso Φ σ.I η ≪≫ Φ.mapIso (asIso σ.π) ≪≫ eRestrict
    let eMod : ModuleCat.of Γ(T, V) (σ.I →₀ Γ(T, V)) ≅
        moduleSpecΓFunctor.obj (M.obj.restrict hV.fromSpec) :=
      tilde.toTildeΓNatIso.app (ModuleCat.of Γ(T, V) (σ.I →₀ Γ(T, V))) ≪≫
        moduleSpecΓFunctor.mapIso (tildeFinsupp σ.I) ≪≫
        moduleSpecΓFunctor.mapIso eFree
    let eLin : (σ.I →₀ Γ(T, V)) ≃ₗ[Γ(T, V)] Γ(M.obj, V) :=
      eMod.toLinearEquiv.trans (M.obj.topSectionsEquiv hV).symm
    exact ⟨σ.I, hσFin, hne, V, hV, hxV, Module.Finite.equiv eLin,
      ⟨Finsupp.basisSingleOne.map eLin⟩⟩
  choose ι hιfin hιne V hV hxV hfinM hb using hloc
  have : IsZariskiLocalAtTarget @Surjective.{u} := inferInstance
  refine IsZariskiLocalAtTarget.of_iSup_eq_top V
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩) fun x => ?_
  haveI : Finite (ι x) := hιfin x
  haveI : Nonempty (ι x) := hιne x
  haveI : Module.Finite Γ(T, V x) Γ(M.obj, V x) := hfinM x
  obtain ⟨b⟩ := hb x
  let V' : T.affineOpens := ⟨V x, hV x⟩
  have h₁ : IsPullback ((projectiveBundleGluingData M.obj).natTrans.app V')
      (colimit.ι (projectiveBundleGluingData M.obj).functor V') (V x).ι
      M.obj.projectiveBundleπ :=
    (projectiveBundleGluingData M.obj).isPullback_natTrans_ι_toBase V'
  have h₂ := isPullback_morphismRestrict M.obj.projectiveBundleπ (V x)
  have hsurjA : Surjective (affineProjectiveBundle.π Γ(T, V x) Γ(M.obj, V x)) :=
    affineProjectiveBundle_free_surjective b
  have hcomp : Surjective ((projectiveBundleGluingData M.obj).natTrans.app V') := by
    change Surjective (affineProjectiveBundle.π Γ(T, V x) Γ(M.obj, V x) ≫ (hV x).isoSpec.inv)
    haveI := hsurjA
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff @Surjective.{u}
    (Arrow.isoMk (h₁.flip.isoIsPullback _ _ h₂.flip) (Iso.refl _)
      ((h₁.flip.isoIsPullback_hom_snd _ _ h₂.flip).trans (Category.comp_id _).symm))).mp hcomp

end HodgeAtoms.Stack
