module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.map_iso_twist_section
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import Hironaka.Scheme.ProjectiveBundle.Defs

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A map `g` to an arbitrary scheme `P` which admits an isomorphism from polynomial
projective space over `K` (indexed by `I : Type u`), with twisting-sheaf data sending
the pulled-back coordinates first to sections `q` of a module `O1` on `P` and then,
along `g`, to the generating sections `s` of `L`, is itself the projective map of `s`
after the isomorphism. The projective bundle is replaced by the arbitrary scheme `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap"]
theorem fibreIso_eq_projectiveMap
    {K : Type u} [Field K] {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) (c : K →+* Γ(X, ⊤))
    {P : Scheme.{u}} (Φ : Proj (MvPolynomial.homogeneousSubmodule I K) ≅ P)
    (O1 : P.Modules)
    (τ : (Scheme.Modules.pullback Φ.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ≅ O1)
    (g : X ⟶ P)
    (δ : (Scheme.Modules.pullback g).obj O1 ≅ L.obj)
    (q : I → Γ(O1, ⊤))
    (htau : ∀ a : I, τ.hom.app ⊤
        (Φ.inv.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule I K) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = q a)
    (hdelta : ∀ a : I, δ.hom.app ⊤
        (g.pullbackSectionsLE O1 ⊤ ⊤ (by simp) (q a)) = s a)
    (hbase : (g ≫ Φ.inv) ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I K) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (hcover' : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤) :
    g ≫ Φ.inv = L.projectiveMap s c hcover' := by
  set ε : (Scheme.Modules.pullback (g ≫ Φ.inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ≅ L.obj :=
    (Scheme.Modules.pullbackComp g Φ.inv).symm.app _ ≪≫
      (Scheme.Modules.pullback g).mapIso τ ≪≫ δ with hεdef
  have hε : ∀ a : I, ε.hom.app ⊤
      ((g ≫ Φ.inv).pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule I K) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = s a := by
    intro a
    set w : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1, ⊤) :=
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule I K) rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩ with hw
    have hcompStep : ((Scheme.Modules.pullbackComp g Φ.inv).symm.app
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1)).hom.app ⊤
        ((g ≫ Φ.inv).pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w) =
        g.pullbackSectionsLE
          ((Scheme.Modules.pullback Φ.inv).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1)) ⊤ ⊤ (by simp)
          (Φ.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w) :=
      Scheme.Hom.pullbackSectionsLE_comp Φ.inv _ ⊤ g ⊤ (by simp) (by simp) w
    have hnatStep : ((Scheme.Modules.pullback g).mapIso τ).hom.app ⊤
        (g.pullbackSectionsLE
          ((Scheme.Modules.pullback Φ.inv).obj
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1)) ⊤ ⊤ (by simp)
          (Φ.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w)) =
        g.pullbackSectionsLE O1 ⊤ ⊤ (by simp)
          (τ.hom.app ⊤
            (Φ.inv.pullbackSectionsLE
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w)) :=
      Scheme.Hom.pullbackSectionsLE_naturality g _ ⊤ ⊤ (by simp) τ.hom _
    have htau' : τ.hom.app ⊤
        (Φ.inv.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w) =
        q a := htau a
    calc ε.hom.app ⊤
          ((g ≫ Φ.inv).pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤ (by simp) w)
        = δ.hom.app ⊤
            (((Scheme.Modules.pullback g).mapIso τ).hom.app ⊤
              (g.pullbackSectionsLE
                ((Scheme.Modules.pullback Φ.inv).obj
                  (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1)) ⊤ ⊤ (by simp)
                (Φ.inv.pullbackSectionsLE
                  (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤
                  (by simp) w))) := by
          simp only [hεdef, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
            ConcreteCategory.comp_apply]
          exact congrArg _ (congrArg _ hcompStep)
      _ = δ.hom.app ⊤
            (g.pullbackSectionsLE O1 ⊤ ⊤ (by simp)
              (τ.hom.app ⊤
                (Φ.inv.pullbackSectionsLE
                  (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I K) 1) ⊤ ⊤
                  (by simp) w))) :=
          congrArg _ hnatStep
      _ = δ.hom.app ⊤ (g.pullbackSectionsLE O1 ⊤ ⊤ (by simp) (q a)) :=
          congrArg _ (congrArg _ htau')
      _ = s a := hdelta a
  refine L.eq_projectiveMap_of_pullback s c (g ≫ Φ.inv) hbase ε (fun i => ?_)
  have hcoord : (Proj.polynomialCoordinateSection (R := K) (I := I) ⊤ i) =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule I K) rfl ⊤
        ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩ := by
    rw [Proj.polynomialCoordinateSection_def]
  rw [hcoord]
  exact hε i

/-- Transport of the tautological-section formula along the rename isomorphism
`isoR : Proj (Fin (r+1)) ≅ Proj (ULift (Fin (r+1)))`: composing the twisting
isomorphism `τ` with the twisting transport `stepA'` along `isoR` sends each
pulled-back ULift coordinate to the universal-quotient section of `v` at the
underlying index. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.tau_ulift"]
theorem fibreIso_tau_ulift {K : Type u} [Field K] {r : ℕ}
    {E : (Spec (.of K)).Modules} [E.IsQuasicoherent]
    {Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {τ : (Scheme.Modules.pullback Φ.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1) ≅
      (twistingSheaf (Spec (.of K)) E 1).obj}
    {v : Fin (r + 1) → Γ(E, ⊤)}
    (hτ : ∀ a : Fin (r + 1), τ.hom.app ⊤
        (Φ.inv.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
            rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
        (universalQuotient (Spec (.of K)) E).app ⊤
          ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp) (v a)))
    {isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)}
    {stepA' : (Scheme.Modules.pullback isoR.hom).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1}
    (hstepA' : ∀ a : Fin (r + 1), stepA'.hom.app ⊤
        (isoR.hom.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
            rfl ⊤ ⟨MvPolynomial.X (ULift.up a),
              MvPolynomial.isHomogeneous_X K (ULift.up a)⟩)) =
        Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
          rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩) :
    ∀ i : ULift.{u} (Fin (r + 1)),
      (((Scheme.Modules.pullbackComp Φ.inv isoR.hom).symm.app _ ≪≫
          (Scheme.Modules.pullback Φ.inv).mapIso stepA' ≪≫ τ).hom.app ⊤
        ((Φ.inv ≫ isoR.hom).pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
            rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩))) =
        (universalQuotient (Spec (.of K)) E).app ⊤
          ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp) (v i.down)) := by
  intro i
  obtain ⟨a⟩ := i
  set w : Γ(Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1, ⊤) :=
    Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
      rfl ⊤ ⟨MvPolynomial.X (ULift.up a), MvPolynomial.isHomogeneous_X K (ULift.up a)⟩ with hw
  have hcompStep : ((Scheme.Modules.pullbackComp Φ.inv isoR.hom).symm.app
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)).hom.app ⊤
      ((Φ.inv ≫ isoR.hom).pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
        ⊤ ⊤ (by simp) w) =
      Φ.inv.pullbackSectionsLE
        ((Scheme.Modules.pullback isoR.hom).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1))
        ⊤ ⊤ (by simp)
        (isoR.hom.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
          ⊤ ⊤ (by simp) w) :=
    Scheme.Hom.pullbackSectionsLE_comp isoR.hom _ ⊤ Φ.inv ⊤ (by simp) (by simp) w
  have hnatStep : ((Scheme.Modules.pullback Φ.inv).mapIso stepA').hom.app ⊤
      (Φ.inv.pullbackSectionsLE
        ((Scheme.Modules.pullback isoR.hom).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1))
        ⊤ ⊤ (by simp)
        (isoR.hom.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
          ⊤ ⊤ (by simp) w)) =
      Φ.inv.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1)
        ⊤ ⊤ (by simp)
        (stepA'.hom.app ⊤
          (isoR.hom.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
            ⊤ ⊤ (by simp) w)) :=
    Scheme.Hom.pullbackSectionsLE_naturality Φ.inv _ ⊤ ⊤ (by simp) stepA'.hom _
  calc (((Scheme.Modules.pullbackComp Φ.inv isoR.hom).symm.app _ ≪≫
          (Scheme.Modules.pullback Φ.inv).mapIso stepA' ≪≫ τ).hom.app ⊤
        ((Φ.inv ≫ isoR.hom).pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
          ⊤ ⊤ (by simp) w))
      = τ.hom.app ⊤
          (((Scheme.Modules.pullback Φ.inv).mapIso stepA').hom.app ⊤
            (Φ.inv.pullbackSectionsLE
              ((Scheme.Modules.pullback isoR.hom).obj
                (Proj.twistingSheaf
                  (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1))
              ⊤ ⊤ (by simp)
              (isoR.hom.pullbackSectionsLE
                (Proj.twistingSheaf
                  (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
                ⊤ ⊤ (by simp) w))) := by
        simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        exact congrArg _ (congrArg _ hcompStep)
    _ = τ.hom.app ⊤
          (Φ.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1)
            ⊤ ⊤ (by simp)
            (stepA'.hom.app ⊤
              (isoR.hom.pullbackSectionsLE
                (Proj.twistingSheaf
                  (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
                ⊤ ⊤ (by simp) w))) :=
        congrArg _ hnatStep
    _ = τ.hom.app ⊤
          (Φ.inv.pullbackSectionsLE
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1)
            ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) :=
        congrArg _ (congrArg _ (hstepA' a))
    _ = (universalQuotient (Spec (.of K)) E).app ⊤
          ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp)
            (v (ULift.up.{u} a).down)) := hτ a

/-- Fibre-side assembly over the ULift index: with the rename isomorphism `isoR`
transported twisting data, the map `gmap` to the projective bundle, followed by the
inverse of the ULift basis identification, is the projective map of the sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.ulift_eq_projectiveMap"]
theorem fibreIso_ulift_eq_projectiveMap {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {r : ℕ}
    {E : (Spec (.of K)).Modules} [E.IsQuasicoherent]
    {Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {τ : (Scheme.Modules.pullback Φ.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1) ≅
      (twistingSheaf (Spec (.of K)) E 1).obj}
    {v : Fin (r + 1) → Γ(E, ⊤)} {s : Fin (r + 1) → Γ(L.obj, ⊤)}
    {c : K →+* Γ(X, ⊤)}
    (hτ : ∀ a : Fin (r + 1), τ.hom.app ⊤
        (Φ.inv.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
            rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
        (universalQuotient (Spec (.of K)) E).app ⊤
          ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp) (v a)))
    {gmap : X ⟶ ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {dlt' : (Scheme.Modules.pullback gmap).obj (twistingSheaf (Spec (.of K)) E 1).obj ≅
      L.obj}
    (hδ' : ∀ a : Fin (r + 1), dlt'.hom.app ⊤
        (gmap.pullbackSectionsLE (twistingSheaf (Spec (.of K)) E 1).obj ⊤ ⊤ (by simp)
          ((universalQuotient (Spec (.of K)) E).app ⊤
            ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp) (v a)))) =
          s a)
    (hgπ : gmap ≫ projection (Spec (.of K)) E = X ↘ Spec (.of K))
    (hΦinv : Φ.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) =
      projection (Spec (.of K)) E)
    (hp_eq : (X ↘ Spec (.of K)) = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    {Fdown : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K}
    {hFdown : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)).map Fdown}
    {isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)}
    (hisoRhom : isoR.hom = Proj.map Fdown hFdown)
    (hcoverU : (⨆ i, Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
      (MvPolynomial.X i)) = ⊤)
    (hFXdown : ∀ a : Fin (r + 1), Fdown (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X a)
    (hconstR : ∀ c0 : K, Fdown.gradedZeroRingHom (algebraMap K
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K 0) c0) =
      algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K 0) c0)
    (hcover' : (⨆ i : ULift.{u} (Fin (r + 1)), L.obj.nonvanishingLocus (s i.down)) = ⊤) :
    ∃ ΦU : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) ≅
        ProjectiveBundles.projectiveBundle (Spec (.of K)) E,
      ΦU.inv = Φ.inv ≫ isoR.hom ∧
      gmap ≫ ΦU.inv = L.projectiveMap (fun i => s i.down) c hcover' := by
  have hisoR_toSpec : isoR.hom ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
    rw [hisoRhom]
    exact Proj.map_toSpecCoeff _ Fdown hFdown hconstR
  set ΦU : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E :=
    isoR.symm ≪≫ Φ with hΦU_def
  have hΦUinv : ΦU.inv = Φ.inv ≫ isoR.hom := rfl
  set stepA' : (Scheme.Modules.pullback isoR.hom).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 1 :=
    (Scheme.Modules.pullbackCongr hisoRhom).app _ ≪≫
      Proj.pullbackTwistingSheafIso Fdown hFdown (fun i => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X K i)) hcoverU 1 with hstepA'_def
  have hstepA' : ∀ a : Fin (r + 1), stepA'.hom.app ⊤
      (isoR.hom.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
        ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          rfl ⊤ ⟨MvPolynomial.X (ULift.up a),
            MvPolynomial.isHomogeneous_X K (ULift.up a)⟩)) =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
        rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩ := fun a =>
    pullbackMapIsoTwistSection Fdown hFdown isoR.symm hisoRhom (fun i => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X K i)) hcoverU (hFXdown a)
  set τU : (Scheme.Modules.pullback ΦU.inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1) ≅
      (twistingSheaf (Spec (.of K)) E 1).obj :=
    (Scheme.Modules.pullbackComp Φ.inv isoR.hom).symm.app _ ≪≫
      (Scheme.Modules.pullback Φ.inv).mapIso stepA' ≪≫ τ with hτU_def
  have htauU : ∀ i : ULift.{u} (Fin (r + 1)), τU.hom.app ⊤
      (ΦU.inv.pullbackSectionsLE
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) 1)
        ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
          rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩)) =
      (universalQuotient (Spec (.of K)) E).app ⊤
        ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp)
          (v i.down)) :=
    fibreIso_tau_ulift hτ hstepA'
  have hdeltaU : ∀ i : ULift.{u} (Fin (r + 1)), dlt'.hom.app ⊤
      (gmap.pullbackSectionsLE (twistingSheaf (Spec (.of K)) E 1).obj ⊤ ⊤ (by simp)
        ((universalQuotient (Spec (.of K)) E).app ⊤
          ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp)
            (v i.down)))) = s i.down := by
    intro i
    obtain ⟨a⟩ := i
    exact hδ' a
  have hΦUinv_toSpec : ΦU.inv ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
      projection (Spec (.of K)) E := by
    rw [hΦUinv, Category.assoc, hisoR_toSpec]
    exact hΦinv
  have hbaseU : (gmap ≫ ΦU.inv) ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
    rw [Category.assoc, hΦUinv_toSpec, hgπ, hp_eq]
  refine ⟨ΦU, hΦUinv, ?_⟩
  exact fibreIso_eq_projectiveMap L (fun i => s i.down) c ΦU
    (twistingSheaf (Spec (.of K)) E 1).obj τU gmap dlt'
    (fun i => (universalQuotient (Spec (.of K)) E).app ⊤
      ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp) (v i.down)))
    htauU hdeltaU hbaseU hcover'


/-- The rename isomorphism between Fin-indexed and ULift-indexed polynomial
projective spaces over `K`, packaged with its graded homomorphisms, cover,
coordinate formula, and coefficient-ring compatibility. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.comparison_rename"]
theorem renameIsoULiftExists (r : ℕ) (K : Type u) [CommRing K] :
    ∃ (Fdown : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (hFdown : HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≤
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)).map Fdown)
      (isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
        Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)),
      isoR.hom = Proj.map Fdown hFdown ∧
      (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
        (MvPolynomial.X i)) = ⊤ ∧
      (∀ a : Fin (r + 1), Fdown (MvPolynomial.X (ULift.up a)) = MvPolynomial.X a) ∧
      (∀ c0 : K, Fdown.gradedZeroRingHom (algebraMap K
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K 0) c0) =
        algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K 0) c0) ∧
      isoR.hom ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
  -- Rename transport between the `Fin (r+1)` and `ULift (Fin (r+1))` polynomial rings.
  let Fup : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K :=
    { toRingHom := (MvPolynomial.rename ULift.up).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  let Fdown : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K :=
    { toRingHom := (MvPolynomial.rename ULift.down).toRingHom
      map_mem := by
        intro d x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.rename_isHomogeneous }
  have hupdown : (ULift.up ∘ ULift.down :
      ULift.{u} (Fin (r + 1)) → ULift.{u} (Fin (r + 1))) = id :=
    funext fun ⟨a⟩ ↦ rfl
  have hdownup : (ULift.down ∘ ULift.up : Fin (r + 1) → Fin (r + 1)) = id :=
    funext fun a ↦ rfl
  have hFG : Function.RightInverse Fdown Fup := by
    intro x
    show MvPolynomial.rename ULift.up (MvPolynomial.rename ULift.down x) = x
    rw [MvPolynomial.rename_rename, hupdown]
    simp
  have hGF : Function.LeftInverse Fdown Fup := by
    intro x
    show MvPolynomial.rename ULift.down (MvPolynomial.rename ULift.up x) = x
    rw [MvPolynomial.rename_rename, hdownup]
    simp
  have hFup : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)).map Fup :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective Fup hFG.surjective
  have hFdown : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)).map Fdown :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective Fdown hGF.surjective
  set isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) :=
    (Proj.mapIso Fup Fdown hFG hGF).symm with hisoR_def
  have hisoRinv : isoR.inv = Proj.map Fup hFup :=
    Proj.mapIso_hom Fup Fdown hFG hGF
  have hisoRhom : isoR.hom = Proj.map Fdown hFdown :=
    Proj.mapIso_inv Fup Fdown hFG hGF
  have hcoverU : (⨆ i, Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)
      (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (ULift.{u} (Fin (r + 1))) K).le
  have hFXdown : ∀ a : Fin (r + 1),
      Fdown (MvPolynomial.X (ULift.up a)) = MvPolynomial.X a := fun a => by
    simp [Fdown, MvPolynomial.rename_X]
  have hconstR : ∀ c0 : K, Fdown.gradedZeroRingHom (algebraMap K
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K 0) c0) =
      algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K 0) c0 := by
    intro c0
    apply Subtype.ext
    simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      MvPolynomial.algebraMap_eq]
    show MvPolynomial.rename ULift.down (MvPolynomial.C c0) = MvPolynomial.C c0
    rw [MvPolynomial.rename_C]
  have hisoR_toSpec : isoR.hom ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
    rw [hisoRhom]
    exact Proj.map_toSpecCoeff _ Fdown hFdown hconstR
  exact ⟨Fdown, hFdown, isoR, hisoRhom, hcoverU, hFXdown, hconstR, hisoR_toSpec⟩

/-- Final assembly: if the composite `gmap` to the projective bundle agrees with a
closed immersion `j` after the basis identification and its ULift transport, then
`inv π ≫ projectiveBundleMap ev` is a closed immersion by cancellation against the
separated identification. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.comparison_final"]
theorem veryAmple_evaluation_isClosedImmersion_final
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {r : ℕ}
    {p : X ⟶ Spec (.of K)} {E : (Spec (.of K)).Modules}
    {ev : (Scheme.Modules.pullback p).obj E ⟶ L.obj} [Epi ev]
    [IsIso (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj)]
    {Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {ΦU : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K)}
    {ιrel : AlgebraicGeometry.Scheme.Modules.projectiveBundle E ⟶ ProjectiveBundles.projectiveBundle (Spec (.of K)) E} [IsIso ιrel]
    {gmap : X ⟶ ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    {sU : ULift.{u} (Fin (r + 1)) → Γ(L.obj, ⊤)} {c : K →+* Γ(X, ⊤)}
    {hcoverU' : (⨆ i, L.obj.nonvanishingLocus (sU i)) = ⊤}
    (hgmap : gmap = inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj) ≫
      AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev ≫ ιrel)
    (hΦUinv : ΦU.inv = Φ.inv ≫ isoR.hom)
    (hhmapEq : gmap ≫ ΦU.inv = L.projectiveMap sU c hcoverU')
    {j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)}
    (hjEqU : j ≫ isoR.hom = L.projectiveMap sU c hcoverU')
    (hjClosed : IsClosedImmersion j) :
    IsClosedImmersion
      (inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj) ≫ AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev) := by
  have hEq : gmap ≫ ΦU.inv = j ≫ isoR.hom := hhmapEq.trans hjEqU.symm
  have hEq' : gmap ≫ Φ.inv = j := by
    have h2 : gmap ≫ (Φ.inv ≫ isoR.hom) = j ≫ isoR.hom := by
      rw [← hΦUinv]
      exact hEq
    have h3 := congrArg (· ≫ isoR.inv) h2
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
    exact h3
  haveI : IsClosedImmersion
      ((inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj) ≫ AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev) ≫
        (ιrel ≫ Φ.inv)) := by
    have hphi : (inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj) ≫
        AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev) ≫ (ιrel ≫ Φ.inv) = j := by
      rw [← Category.assoc (inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj) ≫
          AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev) ιrel Φ.inv,
        Category.assoc (inv (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ L.obj))
          (AlgebraicGeometry.Scheme.Modules.projectiveBundleMap p E L.obj ev) ιrel, ← hgmap]
      exact hEq'
    rw [hphi]
    exact hjClosed
  haveI : IsIso (ιrel ≫ Φ.inv) := inferInstance
  haveI : IsSeparated (ιrel ≫ Φ.inv) :=
    IsSeparated.comp_iff (f := ιrel) (g := Φ.inv) |>.mpr inferInstance
  exact IsClosedImmersion.of_comp _ (ιrel ≫ Φ.inv)


/-- Pullback conclusion along an isomorphism of schemes: transported pullback
sections along equal morphisms agree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.pullbackCongr_section"]
theorem pullbackCongr_hom_app_pullbackSectionsLE {X : Scheme.{u}} {Y : Scheme.{u}}
    {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂) {M : Y.Modules} {N : X.Modules}
    (δ₁ : (Scheme.Modules.pullback g₂).obj M ≅ N) (x : Γ(M, ⊤)) :
    (((Scheme.Modules.pullbackCongr hg).app _ ≪≫ δ₁).hom.app ⊤
      (g₁.pullbackSectionsLE _ ⊤ ⊤ (by simp) x)) =
    δ₁.hom.app ⊤ (g₂.pullbackSectionsLE _ ⊤ ⊤ (by simp) x) := by
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Iso.app_hom]
  exact congrArg _ (Scheme.Hom.pullbackSectionsLE_congr g₁ _ ⊤ ⊤ (by simp) hg x)

/-- The structure morphism of a scheme over `Spec K` is the composite of its
toSpecΓ with the Spec map of the global-sections coefficient map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.toSpecGamma_eq"]
theorem toSpecGamma_eq_appTop_comp {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) :
    p = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)) := by
  have hnat := Scheme.toSpecΓ_naturality p
  rw [CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc,
    CommRingCat.ofHom_hom, ← hnat, CommRingCat.ofHom_hom, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The composite of the inverse projective-bundle projection, the
projective-bundle map of evaluation, and the relative-Proj comparison lies over
the structure morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.comp_projection_eq"]
theorem projectiveBundleMap_comp_projection_aux {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {E : (Spec (.of K)).Modules} [E.IsQuasicoherent]
    {p : X ⟶ Spec (.of K)} {ev : (Scheme.Modules.pullback p).obj E ⟶ L.obj} [Epi ev]
    [IsIso L.obj.projectiveBundleπ]
    {ιrel : AlgebraicGeometry.Scheme.Modules.projectiveBundle E ⟶
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    (hιπ : ιrel ≫ projection (Spec (.of K)) E = E.projectiveBundleπ) :
    (inv L.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap p E L.obj ev ≫ ιrel) ≫
      projection (Spec (.of K)) E = p := by
  simp only [Category.assoc, hιπ,
    AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
    IsIso.inv_hom_id_assoc]

/-- The inverse of a basis identification of projective spaces, followed by the
coefficient projection, is the projective-bundle projection. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap.inv_toSpecCoeff"]
theorem fibreIso_inv_toSpecCoeff {K : Type u} [Field K] {r : ℕ}
    {E : (Spec (.of K)).Modules} [E.IsQuasicoherent]
    {Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
      ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    (hΦover : Φ.hom ≫ projection (Spec (.of K)) E =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K 0)))) :
    Φ.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) =
      projection (Spec (.of K)) E := by
  rw [Proj.toSpecCoeff_def, ← hΦover, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]


end HodgeAtoms
