module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_descent_w0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections_descent_initial
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Descent of the coarse map to the spectrum of the invariant sections of the relation
groupoid, initial among morphisms to affine schemes (Stacks Project, Tag 0DUP). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_invariant_sections_descent"]
theorem wellNighAffine_coarseInduced_etale_invariantSections_descent
    (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (Bs : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme Bs)
    [IsAffine G.objects.left]
    (eU : G.objects.left ≅ V)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ G.arrows.left,
        warr ≫ G.source.left = u₁ ≫ eU.inv ∧ warr ≫ G.target.left = u₂ ≫ eU.inv) ↔
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))))) :
    ∃ w0 : StackInGroupoids.Hom W
        (schemeStack (Spec (.of ↥(G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom)))),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w0)
        (ofPresheafHom (yoneda.map (eU.inv ≫ (G.objects.left.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (Subring.subtype
            (G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom)))))))) ∧
      (∀ (A : Scheme.{u}) (_hA : IsAffine A)
        (h : StackInGroupoids.Hom W (schemeStack A)),
        ∃! d : Spec (.of ↥(G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom)) ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (w0.vcomp (ofPresheafHom (yoneda.map d))) h)) := by
  classical
  set C := G.source.left.appTop.hom.eqLocus G.target.left.appTop.hom with hC
  set U0 : Scheme.{u} := Spec (.of ↥C) with hU0
  set q0 : G.objects.left ⟶ U0 :=
    G.objects.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (Subring.subtype C)) with hq0
  set qV0 : V ⟶ U0 := eU.inv ≫ q0 with hqV0
  have hq0inv : G.source.left ≫ q0 = G.target.left ≫ q0 := by
    have h := Scheme.Hom.affineCoequalizer_condition G.source.left G.target.left
    rw [Scheme.Hom.affineCoequalizerπ_def] at h
    exact h
  have hobj : ∀ (S : Scheme.{u}) (b : S ⟶ V),
      ((((ofPresheafHom (yoneda.map b)).vcomp v).app ⟨op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 S)))) =
        (v.app ⟨op S⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨b⟩⟩) := by
    intro S b
    have hinner : ((ofPresheafHom (yoneda.map b)).app ⟨op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 S))) =
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨b⟩⟩) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show ((yoneda.map b).app (Opposite.op S)) (𝟙 S) = b
      simp
    exact congrArg (v.app ⟨op S⟩).toFunctor.obj hinner
  have hFactor0 : ∀ (A : Scheme.{u}) [IsAffine A] (psi : G.objects.left ⟶ A),
      G.source.left ≫ psi = G.target.left ≫ psi → ∃! d : U0 ⟶ A, q0 ≫ d = psi := by
    intro A _ psi hEq
    have hRing : G.source.left.appTop.hom.comp psi.appTop.hom =
        G.target.left.appTop.hom.comp psi.appTop.hom := by
      have h1 := congrArg (fun f => f.appTop.hom) hEq
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h1
      exact h1
    have hMem : ∀ c, psi.appTop.hom c ∈ C := by
      intro c
      have h2 := RingHom.congr_fun hRing c
      simp only [RingHom.comp_apply] at h2
      exact RingHom.mem_eqLocus.mpr h2
    let dRing : Γ(A, ⊤) →+* ↥C := psi.appTop.hom.codRestrict C hMem
    have hSub : C.subtype.comp dRing = psi.appTop.hom := by
      ext c
      rfl
    let d : U0 ⟶ A := Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv
    have hd : q0 ≫ d = psi := by
      calc q0 ≫ d = (G.objects.left.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom C.subtype)) ≫
            (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := rfl
        _ = G.objects.left.toSpecΓ ≫ ((Spec.map (CommRingCat.ofHom C.subtype) ≫
              Spec.map (CommRingCat.ofHom dRing)) ≫ A.isoSpec.inv) := by
            simp only [CategoryTheory.Category.assoc]
        _ = G.objects.left.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (C.subtype.comp dRing)) ≫ A.isoSpec.inv := by
            rw [← Spec.map_comp]
            simp
        _ = psi := by
            rw [hSub]
            have h' : Spec.map (CommRingCat.ofHom psi.appTop.hom) ≫ A.isoSpec.inv =
                G.objects.left.isoSpec.inv ≫ psi :=
              Scheme.isoSpec_inv_naturality psi
            rw [h', ← CategoryTheory.Category.assoc, Scheme.toSpecΓ_isoSpec_inv,
              CategoryTheory.Category.id_comp]
    refine ⟨d, hd, ?_⟩
    intro d' hd'
    have hq0top : q0.appTop = (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom ≫
        CommRingCat.ofHom C.subtype := by
      have h : q0 = G.objects.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype) := rfl
      rw [h, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      exact Scheme.ΓSpecIso_naturality _
    have hInj : Function.Injective q0.appTop.hom := by
      intro a b hab
      rw [hq0top] at hab
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hab
      have h3 : (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom a =
          (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom b :=
        Subtype.val_injective hab
      exact (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom).1 h3
    have hAppEq : d'.appTop.hom = d.appTop.hom := by
      ext c
      apply hInj
      have e1 : (q0 ≫ d').appTop.hom c = (q0 ≫ d).appTop.hom c := by rw [hd', hd]
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using e1
    haveI : IsAffine U0 := inferInstanceAs (IsAffine (Spec (.of ↥C)))
    have key : ∀ f : U0 ⟶ A, U0.isoSpec.hom ≫ Spec.map f.appTop ≫ A.isoSpec.inv = f := by
      intro f
      rw [Scheme.isoSpec_inv_naturality]
      simp
    calc d' = U0.isoSpec.hom ≫ Spec.map d'.appTop ≫ A.isoSpec.inv := (key d').symm
      _ = U0.isoSpec.hom ≫ Spec.map d.appTop ≫ A.isoSpec.inv := by
          rw [CommRingCat.hom_ext hAppEq]
      _ = d := key d
  have hFact : ∀ {S : Scheme.{u}} {b₁ b₂ : S ⟶ V}
      {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩},
      pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
      ((v.app ⟨op S⟩).toFunctor.obj M₁ ≅ (v.app ⟨op S⟩).toFunctor.obj M₂) →
      b₁ ≫ qV0 = b₂ ≫ qV0 := by
    intro S b₁ b₂ M₁ M₂ hb₁ hb₂ iso
    have e₁ : M₁ = (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨b₁⟩⟩) :=
      ULift.ext (CategoryTheory.Discrete.ext hb₁)
    have e₂ : M₂ = (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨b₂⟩⟩) :=
      ULift.ext (CategoryTheory.Discrete.ext hb₂)
    have hne : Nonempty
        ((((ofPresheafHom (yoneda.map b₁)).vcomp v).app ⟨op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 S))) ≅
          (((ofPresheafHom (yoneda.map b₂)).vcomp v).app ⟨op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 S)))) := by
      rw [hobj S b₁, hobj S b₂, ← e₁, ← e₂]
      exact ⟨iso⟩
    obtain ⟨warr, hs, ht⟩ := (hrep S b₁ b₂).mpr hne
    have key : ∀ {b : S ⟶ V} {s : G.arrows.left ⟶ G.objects.left}
        (h : warr ≫ s = b ≫ eU.inv), b ≫ qV0 = warr ≫ (s ≫ q0) := by
      intro b s h
      have h1 : b = (warr ≫ s) ≫ eU.hom := by
        rw [h, CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]
      calc b ≫ qV0 = ((warr ≫ s) ≫ eU.hom) ≫ (eU.inv ≫ q0) := by rw [h1, hqV0]
        _ = (warr ≫ s) ≫ ((eU.hom ≫ eU.inv) ≫ q0) := by
            rw [CategoryTheory.Category.assoc (warr ≫ s) eU.hom (eU.inv ≫ q0),
              ← CategoryTheory.Category.assoc eU.hom eU.inv q0]
        _ = (warr ≫ s) ≫ q0 := by
            rw [Iso.hom_inv_id, CategoryTheory.Category.id_comp]
        _ = warr ≫ (s ≫ q0) := CategoryTheory.Category.assoc _ _ _
    have e1 := key hs
    have e2 := key ht
    rw [e1, e2, hq0inv]
  have hFactor : ∀ (A : Scheme.{u}) (_hA : IsAffine A) (phi' : V ⟶ A),
      (∀ {S : Scheme.{u}} {b₁ b₂ : S ⟶ V}
        {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩},
        pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
        ((v.app ⟨op S⟩).toFunctor.obj M₁ ≅ (v.app ⟨op S⟩).toFunctor.obj M₂) →
        b₁ ≫ phi' = b₂ ≫ phi') →
      ∃! d : U0 ⟶ A, qV0 ≫ d = phi' := by
    intro A hA phi' hagree
    haveI : IsAffine A := hA
    have hinv : G.source.left ≫ (eU.hom ≫ phi') = G.target.left ≫ (eU.hom ≫ phi') := by
      apply (inferInstance : CategoryTheory.Functor.Faithful yoneda).map_injective
      apply CategoryTheory.NatTrans.ext
      ext T r
      obtain ⟨T⟩ := T
      have hne : Nonempty
          ((v.app ⟨op T⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨r ≫ G.source.left ≫ eU.hom⟩⟩) ≅
            (v.app ⟨op T⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
                ⟨⟨r ≫ G.target.left ≫ eU.hom⟩⟩)) := by
        rw [← hobj T (r ≫ G.source.left ≫ eU.hom), ← hobj T (r ≫ G.target.left ≫ eU.hom)]
        exact (hrep T _ _).mp ⟨r, by
          simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id,
            CategoryTheory.Category.comp_id], by
          simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id,
            CategoryTheory.Category.comp_id]⟩
      have h := hagree (M₁ := (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨r ≫ G.source.left ≫ eU.hom⟩⟩))
        (M₂ := (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from
            ⟨⟨r ≫ G.target.left ≫ eU.hom⟩⟩)) rfl rfl hne.some
      simp only [CategoryTheory.yoneda_map_app, CategoryTheory.Category.assoc] at h ⊢
      exact h
    obtain ⟨d, hd, hduniq⟩ := hFactor0 A (eU.hom ≫ phi') hinv
    have hhom : eU.hom ≫ qV0 = q0 := by
      rw [hqV0, ← CategoryTheory.Category.assoc, Iso.hom_inv_id,
        CategoryTheory.Category.id_comp]
    refine ⟨d, ?_, ?_⟩
    · calc qV0 ≫ d = eU.inv ≫ (q0 ≫ d) := by rw [hqV0, CategoryTheory.Category.assoc]
        _ = phi' := by
            rw [hd, ← CategoryTheory.Category.assoc, Iso.inv_hom_id,
              CategoryTheory.Category.id_comp]
    · intro d' hd'
      apply hduniq
      calc q0 ≫ d' = (eU.hom ≫ qV0) ≫ d' := by rw [hhom]
        _ = eU.hom ≫ (qV0 ≫ d') := CategoryTheory.Category.assoc _ _ _
        _ = eU.hom ≫ phi' := by rw [hd']
  obtain ⟨w0, hmod0, hcompat⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections_descent_w0 W V v hv U0 qV0 hFact
  refine ⟨w0, hmod0, ?_⟩
  exact wellNighAffine_coarseInduced_etale_invariantSections_descent_initial
    W V v hv U0 qV0 w0 hcompat hFactor


end HodgeAtoms.Stack
