module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Affine open sections of the direct image are sections on an affine étale object,
with the corresponding identification of scalar rings. -/
@[blueprint "etale_affine_open_sections_comparison"]
theorem etaleAffineOpenSectionsComparison
    {P : Scheme.{u}}
    (H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (U : P.Opens) (hU : IsAffineOpen U) :
    ∃ V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor,
      IsAffineEtaleObject V ∧
      ∃ e : (structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj.obj (op V) ≃+*
          Γ(P, U),
        Nonempty (@LinearEquiv _ _ _ _ e.toRingHom e.symm.toRingHom
          (RingHomInvPair.of_ringEquiv e) (RingHomInvPair.of_ringEquiv_symm e)
          (H.val.obj (op V)) ((schemeEtaleZariskiModulePresheaf P H).obj (op U))
          _ _ _ _) := by
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
  let V : AlgebraicSpaceEtaleObject Y := G.obj U
  let S : Scheme.{u} := (P.restrictFunctor ⋙ Over.forget P).obj U
  have hVaff : IsAffineEtaleObject V := by
    refine ⟨S, ?_, ⟨Iso.refl _⟩⟩
    exact hU
  have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y)
    (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat) (forget RingCat)).1
    (structurePresheaf_isSheaf (schemeStack P))
  have hSheaf : Presheaf.IsSheaf (etaleTopology Y) (structurePresheaf Y) :=
    (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y)
      (structurePresheaf Y) (forget CommRingCat)).2 h1
  let isoSheaf : structurePresheaf Y ≅ (structureSheafCommRing Y).obj :=
    @asIso _ _ _ _ (toSheafify (etaleTopology Y) (structurePresheaf Y))
      (isIso_toSheafify (etaleTopology Y) hSheaf)
  let eSheaf : (structurePresheaf Y).obj (op V) ≃+* (structureSheafCommRing Y).obj.obj (op V) :=
    (isoSheaf.app (op V)).commRingCatIsoToRingEquiv
  let eΓinv : Γ(P, U) ≃+* Γ(S, ⊤) :=
    (P.restrictFunctorΓ.app (op U)).symm.commRingCatIsoToRingEquiv
  let eRepInv : Γ(S, ⊤) ≃+* (structurePresheaf Y).obj (op V) :=
    (representedGlobalSectionsEvaluation S).symm
  let eInv : Γ(P, U) ≃+* (structureSheafCommRing Y).obj.obj (op V) :=
    (eΓinv.trans eRepInv).trans eSheaf
  let e : (structureSheafCommRing Y).obj.obj (op V) ≃+* Γ(P, U) := eInv.symm
  refine ⟨V, hVaff, e, ⟨?_⟩⟩
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  refine LinearEquiv.ofLinearMap (⟨⟨id, ?_⟩, ?_⟩ : H.val.obj (op V) →ₛₗ[e.toRingHom]
      (schemeEtaleZariskiModulePresheaf P H).obj (op U))
    (⟨⟨id, ?_⟩, ?_⟩ : (schemeEtaleZariskiModulePresheaf P H).obj (op U) →ₛₗ[e.symm.toRingHom]
      H.val.obj (op V)) ?_ ?_
  · intro x y
    exact (SchemeEtaleZariski.etaleZariskiDirectImage_add P H
      (op (AsSmall.equiv.functor.obj U)) x y).symm
  · intro r m
    have h : ∀ t : H.val.obj (op V),
        @SMul.smul ((ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (op (AsSmall.equiv.functor.obj U)))
          (((CategoryTheory.Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj H).val.obj
            (op (AsSmall.equiv.functor.obj U))) _ (ULift.up (e r)) t =
          @SMul.smul _ (H.val.obj (op V)) _ (eInv (e r)) t :=
      SchemeEtaleZariski.etaleZariskiDirectImage_smul P H
        (op (AsSmall.equiv.functor.obj U)) (ULift.up (e r))
    have hr : eInv (e r) = r := RingEquiv.apply_symm_apply eInv r
    rw [hr] at h
    exact (h m).symm
  · intro x y
    exact SchemeEtaleZariski.etaleZariskiDirectImage_add P H
      (op (AsSmall.equiv.functor.obj U)) x y
  · intro a m
    have h : ∀ t : H.val.obj (op V),
        @SMul.smul ((ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (op (AsSmall.equiv.functor.obj U)))
          (((CategoryTheory.Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj H).val.obj
            (op (AsSmall.equiv.functor.obj U))) _ (ULift.up a) t =
          @SMul.smul _ (H.val.obj (op V)) _ (eInv a) t :=
      SchemeEtaleZariski.etaleZariskiDirectImage_smul P H
        (op (AsSmall.equiv.functor.obj U)) (ULift.up a)
    exact h m
  · apply LinearMap.ext
    intro x
    rfl
  · apply LinearMap.ext
    intro x
    rfl

end HodgeAtoms.Stack
