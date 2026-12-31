module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.AnalyticSpace.RestrictOverLemmas
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Scheme.Modules

universe u

namespace HodgeAtoms

namespace CoherentKernelCondition

variable {X : Scheme.{u}}

/-- The equivalence between modules on the slice site over an open `U` and modules on the open
subscheme `U` sends modules of finite type to modules of finite type. -/
theorem isFiniteType_overEquiv_functor (U : X.Opens)
    (M : SheafOfModules (X.ringCatSheaf.over U)) [hM : M.IsFiniteType] :
    ((Scheme.Modules.overEquiv U).functor.obj M).IsFiniteType := by
  have := U.instIsDenseSubsiteSubtypeMemOverGrothendieckTopologyOverInverseOverEquivalence
  let G := (Opens.overEquivalence U).inverse
  have hcont (V : Opens ↥U) : (CategoryTheory.Over.post (X := V) G).IsContinuous
      ((Opens.grothendieckTopology ↥U).over V)
      (((Opens.grothendieckTopology X).over U).over (G.obj V)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous G _ _).overPost V)
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (G := G)
    (φ := (U.overPullbackSheafEquivOver.app X.ringCatSheaf).inv)
    (U.sheafOfModulesEquivOverUnit X.ringCatSheaf) (hφ := Iso.isIso_inv _) (hG := hcont)
    (M := M) (hM := hM)

/-- A map from a free module to `F` on the slice site over `U`, read as a map of modules on the
open subscheme `U`. -/
noncomputable def toU (F : X.Modules) (U : X.Opens) {I : Type u}
    (φ : SheafOfModules.free I ⟶ F.over U) :
    SheafOfModules.free I ⟶ (restrictFunctor U.ι).obj F :=
  (overEquivFunctorObjFreeIso U I).inv ≫ (overEquiv U).functor.map φ ≫
    (overFunctorEquiv U).hom.app F

/-- Every map from a free module to `F|_U` comes from a map on the slice site over `U`. -/
theorem toU_surj (F : X.Modules) (U : X.Opens) {I : Type u}
    (ψ : SheafOfModules.free I ⟶ (restrictFunctor U.ι).obj F) :
    ∃ φ : SheafOfModules.free I ⟶ F.over U, toU F U φ = ψ := by
  refine ⟨(overEquiv U).fullyFaithfulFunctor.preimage
    ((overEquivFunctorObjFreeIso U I).hom ≫ ψ ≫ ((overFunctorEquiv U).app F).inv), ?_⟩
  unfold toU
  erw [Functor.FullyFaithful.map_preimage]
  exact CategoryTheory.conj_conj_inv
    (a := (overEquivFunctorObjFreeIso U I).symm)
    (b := ((overFunctorEquiv U).app F).symm) ψ

/-- The kernel of a map on the slice site is of finite type if and only if the kernel of the
corresponding map on the open subscheme is. -/
theorem isFiniteType_kernel_iff (F : X.Modules) (U : X.Opens) {I : Type u}
    (φ : SheafOfModules.free I ⟶ F.over U) :
    (kernel φ).IsFiniteType ↔ (kernel (toU F U φ)).IsFiniteType := by
  let E := overEquiv U
  have hmono : Mono ((overFunctorEquiv U).hom.app F) :=
    inferInstanceAs (Mono (((overFunctorEquiv U).app F).hom))
  have hker : kernel (toU F U φ) ≅ E.functor.obj (kernel φ) :=
    (haveI := Iso.isIso_inv (overEquivFunctorObjFreeIso U I)
     kernelIsIsoComp (overEquivFunctorObjFreeIso U I).inv
      (E.functor.map φ ≫ (overFunctorEquiv U).hom.app F)) ≪≫
    kernelCompMono (E.functor.map φ) ((overFunctorEquiv U).hom.app F) ≪≫
    (PreservesKernel.iso E.functor φ).symm
  constructor
  · intro h
    have := isFiniteType_overEquiv_functor U (kernel φ)
    exact _root_.SheafOfModules.IsFiniteType.of_iso (R := (U : Scheme.{u}).ringCatSheaf) hker.symm
  · intro h
    have : (E.inverse.obj (kernel (toU F U φ))).IsFiniteType :=
      TauCeti.AlgebraicGeometry.isFiniteType_overEquiv_inverse U _ (hM := h)
    exact _root_.SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf.over U)
      (M := E.inverse.obj (kernel (toU F U φ))) (N := kernel φ)
      ((E.unitIso.app (kernel φ)) ≪≫ E.inverse.mapIso hker.symm).symm

end CoherentKernelCondition

open CoherentKernelCondition in
/-- For an `𝒪_X`-module `F`, the relation condition of coherence on every open `U` (kernels of
maps `𝒪^I → F` over `U`, `I` finite, are of finite type) holds if and only if, for every open `U`
and every finite family of sections `s` of `F` over `U`, the kernel of the map `𝒪_U^I → F|_U` on
the open subscheme `U` sending the `i`-th basis vector to `sᵢ` is of finite type. -/
@[blueprint "coherent_kernel_condition_iff"]
theorem forall_hasFiniteTypeRelations_iff {X : Scheme.{u}} (F : X.Modules) :
    (∀ U : X.Opens, F.HasFiniteTypeRelations U) ↔
      ∀ (U : X.Opens) (ι : Type u) [Finite ι]
        (s : ι → ((Scheme.Modules.restrictFunctor U.ι).obj F).sections),
        SheafOfModules.IsFiniteType.{u, u, u}
          (kernel (C := (↑U : Scheme.{u}).Modules)
            (((Scheme.Modules.restrictFunctor U.ι).obj F).freeHomEquiv.symm s)) := by
  constructor
  · intro h U I _ s
    obtain ⟨φ, hφ⟩ := toU_surj F U (((restrictFunctor U.ι).obj F).freeHomEquiv.symm s)
    rw [← hφ]
    exact (isFiniteType_kernel_iff F U φ).1 (h U φ)
  · intro h U I _ φ
    have := h U I (((restrictFunctor U.ι).obj F).freeHomEquiv (toU F U φ))
    rw [Equiv.symm_apply_apply] at this
    exact (isFiniteType_kernel_iff F U φ).2 this

end HodgeAtoms
