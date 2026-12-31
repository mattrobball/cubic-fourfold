module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_affine_coequalizer_sections

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Global sections of an initial affine coarse scheme are the invariant sections of the
relation groupoid (Stacks Project, Tag 0DUP). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_invariant_sections"]
theorem wellNighAffine_coarseInduced_etale_invariantSections
    (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u}) (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (ofPresheafHom d.hom)) h))
    (Bs : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme Bs)
    (eU : G.objects.left ≅ V)
    (hGobj : IsAffine G.objects.left) (hGarr : IsAffine G.arrows.left)
    (hGsrc : Stacks.Morphisms.IsFiniteLocallyFree G.source.left)
    (hGtgt : Stacks.Morphisms.IsFiniteLocallyFree G.target.left)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ G.arrows.left,
        warr ≫ G.source.left = u₁ ≫ eU.inv ∧ warr ≫ G.target.left = u₂ ≫ eU.inv) ↔
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))))) :
    ∃ q : G.objects.left ⟶ U,
      Function.Injective q.appTop.hom ∧
      (∀ x : ↥(Γ(G.objects.left, ⊤)),
        G.source.left.appTop.hom x = G.target.left.appTop.hom x →
          ∃ a : ↥(Γ(U, ⊤)), q.appTop.hom a = x) ∧
      (∀ a : ↥(Γ(U, ⊤)),
        G.source.left.appTop.hom (q.appTop.hom a) =
          G.target.left.appTop.hom (q.appTop.hom a)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w)
        (ofPresheafHom (yoneda.map (eU.inv ≫ q)))) := by
  classical
  haveI : IsAffine G.objects.left := hGobj
  haveI : IsAffine V := hV
  haveI : IsAffine U := hU
  obtain ⟨qV, hmodVW⟩ := schemeStackStrongTrans_exists_yonedaMap (v.vcomp w)
  have hmodq : ∀ (Y : Scheme.{u}) (x : (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩),
      pt (yoneda.obj U) ((w.app ⟨op Y⟩).toFunctor.obj ((v.app ⟨op Y⟩).toFunctor.obj x)) =
        pt (yoneda.obj V) x ≫ qV := by
    intro Y x
    have h := modification_pointwise_iff.mp hmodVW Y x
    exact h
  have haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) h) := by
    intro A _hA h
    obtain ⟨dAlg, hdAlg, hdUniq⟩ := hw_init (AlgSpace.ofScheme.obj A) h
    refine ⟨yoneda.preimage dAlg.hom, ?_, ?_⟩
    · obtain ⟨m⟩ := hdAlg
      have hmap : yoneda.map (yoneda.preimage dAlg.hom) = dAlg.hom :=
        yoneda.map_preimage _
      rw [hmap]
      exact ⟨m⟩
    · intro d hdmod
      have hmodAlg : Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map d).hom)) h) := by
        rw [AlgSpace.ofScheme_map_hom]
        exact hdmod
      have heq := hdUniq (AlgSpace.ofScheme.map d) hmodAlg
      have hpre := congrArg (fun f : AlgSpace.ofScheme.obj U ⟶ AlgSpace.ofScheme.obj A =>
        yoneda.preimage f.hom) heq
      rw [AlgSpace.ofScheme_map_hom, yoneda.preimage_map] at hpre
      exact hpre
  let U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom))
  let q0 : G.objects.left ⟶ U0 :=
    G.objects.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom)))
  let qV0 : V ⟶ U0 := eU.inv ≫ q0
  have hU0 : IsAffine U0 := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections_descent W V hV v hv Bs G eU hrep
  obtain ⟨d, hd, -⟩ := haff U0 hU0 w0
  obtain ⟨d', hd', -⟩ := haff0 U hU w
  have hpd : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) ≫ d =
        pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := hd
    exact hom_eq (yoneda.obj U0) ((m.app ⟨op T⟩).toNatTrans.app x)
  have hpd' : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ d' =
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := hd'
    exact hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app x)
  have hdd' : d ≫ d' = 𝟙 U := by
    refine (haff U hU w).unique ?_ ?_
    · apply modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) ≫ (d ≫ d') =
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)
      rw [← Category.assoc, hpd, hpd']
    · apply modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 U =
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)
      exact Category.comp_id _
  have hd'd : d' ≫ d = 𝟙 U0 := by
    refine (haff0 U0 hU0 w0).unique ?_ ?_
    · apply modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ (d' ≫ d) =
        pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x)
      rw [← Category.assoc, hpd', hpd]
    · apply modification_pointwise_iff.mpr
      intro T x
      change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 U0 =
        pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj x)
      exact Category.comp_id _
  have hqdV : qV ≫ d = qV0 := by
    let x : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨𝟙 V⟩⟩
    obtain ⟨m⟩ := hmod0
    have h0 := hom_eq (yoneda.obj U0) ((m.app ⟨op V⟩).toNatTrans.app x)
    change pt (yoneda.obj U0) ((w0.app ⟨op V⟩).toFunctor.obj
      ((v.app ⟨op V⟩).toFunctor.obj x)) = 𝟙 V ≫ qV0 at h0
    rw [← hpd, hmodq] at h0
    change (𝟙 V ≫ qV) ≫ d = 𝟙 V ≫ qV0 at h0
    simpa using h0
  have hdIso : IsIso d := ⟨d', hdd', hd'd⟩
  have hqd : (eU.hom ≫ qV) ≫ d = q0 := by
    rw [Category.assoc, hqdV]
    show eU.hom ≫ qV0 = q0
    rw [show qV0 = eU.inv ≫ q0 from rfl, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨hqinj, hqeq, hqinv⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections_affineCoequalizer_sections
      G.source.left G.target.left (eU.hom ≫ qV) d hdIso hqd
  refine ⟨eU.hom ≫ qV, hqinj, hqeq, hqinv, ?_⟩
  have hqVeq : eU.inv ≫ (eU.hom ≫ qV) = qV := by
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hqVeq]
  exact hmodVW

end HodgeAtoms.Stack
