module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.coherent_kernel_condition_iff
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

/-!
# Quasi-coherent modules of finite type on locally Noetherian schemes

On each affine open, a kernel with finite free source is the associated sheaf
of a submodule of a finite free module over a Noetherian ring. Finite generating
families for these modules give the local generators required by `SheafOfModules.IsCoherent`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopCat

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module"]
theorem qc_finite_type_is_coherent_module
    {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] : SheafOfModules.IsCoherent F := by
  classical
  have htilde (R : CommRingCat.{u}) : PreservesFiniteLimits (tilde.functor R) := by
    have : (tilde.functor R).PreservesMonomorphisms := by
      refine ⟨fun {M N} f hf => ?_⟩
      apply (SheafOfModules.forget _).mono_of_mono_map
      apply PresheafOfModules.mono_of_injective
      intro U s t h
      apply Subtype.ext
      funext x
      apply IsLocalizedModule.map_injective x.1.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl M)
        (LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl N) f.hom
        ((ModuleCat.mono_iff_injective f).mp hf)
      exact congrArg (fun z => z.1 x) h
    have := Functor.preservesHomology_of_preservesMonos_and_cokernels (tilde.functor R)
    exact Functor.preservesFiniteLimits_of_preservesHomology (tilde.functor R)
  have hrestrict {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] :
      PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
    have : PreservesFiniteLimits (Scheme.Modules.toPresheaf Z) :=
      PreservesLimitsOfSize.preservesFiniteLimits (Scheme.Modules.toPresheaf Z)
    have : PreservesFiniteLimits
        ((Functor.whiskeringLeft _ _ Ab).obj f.opensFunctor.op) := by
      have : PreservesLimitsOfSize.{u, u}
          ((Functor.whiskeringLeft _ _ Ab).obj f.opensFunctor.op) := inferInstance
      exact PreservesLimitsOfSize.preservesFiniteLimits _
    have : PreservesFiniteLimits
        (Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf Y) := by
      change PreservesFiniteLimits (Scheme.Modules.toPresheaf Z ⋙
        (Functor.whiskeringLeft _ _ _).obj f.opensFunctor.op)
      infer_instance
    exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf Y)
  have hgenerators (R : CommRingCat.{u}) (M : ModuleCat.{u} R) [Module.Finite R M] :
      ∃ G : (tilde M).GeneratingSections, G.IsFiniteType := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    let P := presentationTilde M (↑s) hs
      (LinearMap.ker (Finsupp.linearCombination R ((↑) : (↑s : Set M) → M)))
      (Submodule.span_eq _)
    refine ⟨P.generators, ⟨?_⟩⟩
    change Finite (↑s : Set M)
    infer_instance
  refine SheafOfModules.IsCoherent.mk (M := F) inferInstance
    ((forall_hasFiniteTypeRelations_iff F).2 ?_)
  intro U ι _ s
  let Y : Scheme.{u} := U.toScheme
  let G : Y.Modules := (Scheme.Modules.restrictFunctor U.ι).obj F
  let ψ : SheafOfModules.free (R := Y.ringCatSheaf) ι ⟶ G := G.freeHomEquiv.symm s
  change SheafOfModules.IsFiniteType.{u, u, u} (kernel (C := Y.Modules) ψ)
  have hlocal (V : Y.affineOpens) :
      ∃ Q : ((kernel (C := Y.Modules) ψ).over V.1).GeneratingSections, Q.IsFiniteType := by
    let R : CommRingCat.{u} := Γ(Y, V.1)
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
    let p : Spec R ⟶ V.1.toScheme := V.2.isoSpec.inv
    let q : V.1.toScheme ⟶ Spec R := V.2.isoSpec.hom
    let D := Scheme.Modules.restrictFunctor V.1.ι
    let E := Scheme.Modules.restrictFunctor p
    have : PreservesColimitsOfSize.{u, u} D := by
      dsimp [D]
      infer_instance
    have : PreservesColimitsOfSize.{u, u} E := by
      dsimp [E]
      infer_instance
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor q) := by
      infer_instance
    have : PreservesFiniteLimits D := hrestrict V.1.ι
    have : PreservesFiniteLimits E := hrestrict p
    have : PreservesFiniteLimits (tilde.functor R) := htilde R
    let GM : (Spec R).Modules := E.obj (D.obj G)
    have : GM.IsQuasicoherent := by
      dsimp [GM, E, D, G]
      infer_instance
    let M := (moduleSpecΓFunctor (R := R)).obj GM
    let A := ModuleCat.of R (ι →₀ R)
    let eA : tilde A ≅ E.obj (D.obj (SheafOfModules.free (R := Y.ringCatSheaf) ι)) :=
      tildeFinsupp ι ≪≫ SheafOfModules.mapFreeIso E ι (Scheme.Modules.restrictUnitIso p).symm ≪≫
        E.mapIso (SheafOfModules.mapFreeIso D ι (Scheme.Modules.restrictUnitIso V.1.ι).symm)
    let eM : tilde M ≅ GM := asIso GM.fromTildeΓ
    let g : A ⟶ M := (tilde.functor R).preimage (eA.hom ≫ E.map (D.map ψ) ≫ eM.inv)
    have hg : (tilde.functor R).map g ≫ eM.hom = eA.hom ≫ E.map (D.map ψ) := by
      simp only [g, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have : Module.Finite R (kernel (C := ModuleCat R) g) :=
      Module.Finite.of_injective (kernel.ι g).hom
        ((ModuleCat.mono_iff_injective (kernel.ι g)).mp inferInstance)
    obtain ⟨Q, hQ⟩ := hgenerators R (kernel (C := ModuleCat R) g)
    let K : V.1.toScheme.Modules := D.obj (kernel (C := Y.Modules) ψ)
    let eK : tilde (kernel (C := ModuleCat R) g) ≅ E.obj K :=
      PreservesKernel.iso (tilde.functor R) g ≪≫
        kernel.mapIso ((tilde.functor R).map g) (E.map (D.map ψ)) eA eM hg ≪≫
          (PreservesKernel.iso E (D.map ψ)).symm ≪≫
            E.mapIso (PreservesKernel.iso D ψ).symm
    let Q₁ := Q.ofEpi eK.hom
    let Q₂ := Q₁.map (Scheme.Modules.restrictFunctor q) (Scheme.Modules.restrictUnitIso q).symm
    have hqp : q ≫ p = 𝟙 V.1.toScheme := by simp [q, p]
    let eBack : K ≅ (Scheme.Modules.restrictFunctor q).obj (E.obj K) :=
      (Scheme.Modules.restrictFunctorId.app K).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hqp).symm.app K ≪≫
          (Scheme.Modules.restrictFunctorComp q p).app K
    let Q₃ := Q₂.ofEpi eBack.inv
    let Q₄ := Q₃.map (Scheme.Modules.overEquiv V.1).inverse
      (V.1.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm
    let eOver : (Scheme.Modules.overEquiv V.1).inverse.obj K ≅
        (kernel (C := Y.Modules) ψ).over V.1 :=
      (Scheme.Modules.overEquiv V.1).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv V.1).app (kernel (C := Y.Modules) ψ)).symm ≪≫
          ((Scheme.Modules.overEquiv V.1).unitIso.app _).symm
    refine ⟨Q₄.ofEpi eOver.hom, ⟨?_⟩⟩
    change Finite Q.I
    exact hQ.finite
  choose Q hQ using hlocal
  let L : (kernel (C := Y.Modules) ψ).LocalGeneratorsData :=
    { I := Y.affineOpens
      X := fun V => V.1
      coversTop := (Opens.coversTop_iff Y _).mpr (iSup_affineOpens_eq_top Y)
      generators := Q }
  refine { exists_localGeneratorsData := ⟨L, ?_⟩ }
  exact { isFiniteType := fun V => hQ V }

end HodgeAtoms
