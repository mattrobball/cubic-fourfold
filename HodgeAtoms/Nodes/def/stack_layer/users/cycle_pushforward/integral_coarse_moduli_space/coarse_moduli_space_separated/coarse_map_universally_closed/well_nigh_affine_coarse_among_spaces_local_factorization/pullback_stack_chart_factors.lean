module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import Mathlib.RingTheory.Flat.Equalizer
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_cartesian_invariants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleInvariantRingMapAssembly
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleQuotientMorphism

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces TensorProduct
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat base change of an affine coequalizer, tested against affine schemes: if `q : V ⟶ U`
identifies the functions on `U` with the functions on `V` equalized by `s, t : R ⟶ V`, and
`S ⟶ U` is flat, then an invariant morphism from `V ×_U S` to an affine scheme factors
uniquely through `S`. -/
@[blueprint "HodgeAtoms.Stack.affineQuotient_flat_baseChange"]
theorem affineQuotient_flat_baseChange
    {V R U S T : Scheme.{u}} [IsAffine V] [IsAffine R] [IsAffine U] [IsAffine S] [IsAffine T]
    (s t : R ⟶ V) (q : V ⟶ U) (hst : s ≫ q = t ≫ q)
    (hinj : Function.Injective q.appTop.hom)
    (hex : ∀ c, s.appTop.hom c = t.appTop.hom c → c ∈ Set.range q.appTop.hom)
    (eS : S ⟶ U) [Flat eS] (ψ : pullback q eS ⟶ T)
    (hψ : ∀ (Y : Scheme.{u}) (a b : Y ⟶ pullback q eS) (r : Y ⟶ R),
      a ≫ pullback.fst q eS = r ≫ s → b ≫ pullback.fst q eS = r ≫ t →
      a ≫ pullback.snd q eS = b ≫ pullback.snd q eS → a ≫ ψ = b ≫ ψ) :
    ∃! d : S ⟶ T, pullback.snd q eS ≫ d = ψ := by
  letI : Algebra Γ(U, ⊤) Γ(V, ⊤) := q.appTop.hom.toAlgebra
  letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s ≫ q).appTop.hom.toAlgebra
  letI : Algebra Γ(U, ⊤) Γ(S, ⊤) := eS.appTop.hom.toAlgebra
  haveI : Module.Flat Γ(U, ⊤) Γ(S, ⊤) :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp (inferInstance : Flat eS)
  let sA : Γ(V, ⊤) →ₐ[Γ(U, ⊤)] Γ(R, ⊤) :=
    { s.appTop.hom with
      commutes' := fun _ => rfl }
  let tA : Γ(V, ⊤) →ₐ[Γ(U, ⊤)] Γ(R, ⊤) :=
    { t.appTop.hom with
      commutes' := fun x => by
        change t.appTop.hom (q.appTop.hom x) = (s ≫ q).appTop.hom x
        rw [hst]
        rfl }
  let C' := Γ(S, ⊤) ⊗[Γ(U, ⊤)] Γ(V, ⊤)
  let D' := Γ(S, ⊤) ⊗[Γ(U, ⊤)] Γ(R, ⊤)
  let κ : Γ(S, ⊤) →ₐ[Γ(U, ⊤)] C' := Algebra.TensorProduct.includeLeft
  let ι : Γ(V, ⊤) →ₐ[Γ(U, ⊤)] C' := Algebra.TensorProduct.includeRight
  let sB : C' →ₐ[Γ(U, ⊤)] D' := Algebra.TensorProduct.map (AlgHom.id _ _) sA
  let tB : C' →ₐ[Γ(U, ⊤)] D' := Algebra.TensorProduct.map (AlgHom.id _ _) tA
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap Γ(U, ⊤) Γ(V, ⊤)))
      (CommRingCat.ofHom (algebraMap Γ(U, ⊤) Γ(S, ⊤)))
      (CommRingCat.ofHom ι.toRingHom) (CommRingCat.ofHom κ.toRingHom) :=
    (CommRingCat.isPushout_tensorProduct Γ(U, ⊤) Γ(S, ⊤) Γ(V, ⊤)).flip
  have hp : IsPullback (Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ V.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ S.isoSpec.inv) q eS := by
    refine (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).of_iso (Iso.refl _) V.isoSpec.symm
      S.isoSpec.symm U.isoSpec.symm (by simp) (by simp) ?_ ?_
    · exact (Scheme.isoSpec_inv_naturality q)
    · exact (Scheme.isoSpec_inv_naturality eS)
  let m := hp.isoPullback
  have hm1 : m.hom ≫ pullback.fst q eS =
      Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ V.isoSpec.inv := hp.isoPullback_hom_fst
  have hm2 : m.hom ≫ pullback.snd q eS =
      Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ S.isoSpec.inv := hp.isoPullback_hom_snd
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(T, ⊤) ⟶ CommRingCat.of C', Spec.map φ = m.hom ≫ ψ ≫ T.isoSpec.hom :=
    ⟨Spec.preimage (m.hom ≫ ψ ≫ T.isoSpec.hom), Spec.map_preimage _⟩
  have hψm : m.hom ≫ ψ = Spec.map φ ≫ T.isoSpec.inv := by
    rw [hφ]
    simp
  -- invariance of `φ`
  have hinv : ∀ x, sB (φ.hom x) = tB (φ.hom x) := by
    have key : ∀ (f : Γ(V, ⊤) →ₐ[Γ(U, ⊤)] Γ(R, ⊤)) (f₀ : R ⟶ V), f₀.appTop.hom = f.toRingHom →
        (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id Γ(U, ⊤) Γ(S, ⊤)) f).toRingHom) ≫ m.hom) ≫
          pullback.fst q eS =
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : Γ(R, ⊤) →ₐ[Γ(U, ⊤)] D').toRingHom) ≫
            R.isoSpec.inv) ≫ f₀ ∧
        (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id Γ(U, ⊤) Γ(S, ⊤)) f).toRingHom) ≫ m.hom) ≫
          pullback.snd q eS =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : Γ(S, ⊤) →ₐ[Γ(U, ⊤)] D').toRingHom) ≫
            S.isoSpec.inv := by
      intro f f₀ hf
      constructor
      · rw [Category.assoc, hm1, Category.assoc, ← Scheme.isoSpec_inv_naturality f₀,
          ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 2
        apply CommRingCat.hom_ext
        rw [CommRingCat.hom_comp, CommRingCat.hom_comp, hf]
        ext x
        exact Algebra.TensorProduct.map_tmul _ _ _ _
      · rw [Category.assoc, hm2, ← Category.assoc, ← Spec.map_comp]
        congr 2
        apply CommRingCat.hom_ext
        ext x
        change (Algebra.TensorProduct.map (AlgHom.id Γ(U, ⊤) Γ(S, ⊤)) f) (x ⊗ₜ[Γ(U, ⊤)] 1) =
          x ⊗ₜ[Γ(U, ⊤)] 1
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl
    have hs := key sA s rfl
    have ht := key tA t rfl
    have h := hψ _ _ _ _ hs.1 ht.1 (hs.2.trans ht.2.symm)
    rw [Category.assoc, Category.assoc, hψm, ← Category.assoc, ← Category.assoc,
      cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h
    have h' := Spec.map_injective h
    intro x
    exact congrArg (fun k : Γ(T, ⊤) ⟶ CommRingCat.of D' => k.hom x) h'
  have hrange : ∀ x, φ.hom x ∈ κ.range := by
    intro x
    have hx : φ.hom x ∈ LinearMap.eqLocus
        ((AlgebraTensorModule.lTensor Γ(U, ⊤) Γ(S, ⊤)) sA.toLinearMap)
        ((AlgebraTensorModule.lTensor Γ(U, ⊤) Γ(S, ⊤)) tA.toLinearMap) := hinv x
    rw [Module.Flat.eqLocus_lTensor_eq] at hx
    obtain ⟨z, hz⟩ := hx
    rw [← hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | tmul a c =>
      obtain ⟨α, hα⟩ := hex c.1 c.2
      refine ⟨α • a, ?_⟩
      change (α • a) ⊗ₜ[Γ(U, ⊤)] (1 : Γ(V, ⊤)) = a ⊗ₜ[Γ(U, ⊤)] (c.1 : Γ(V, ⊤))
      rw [TensorProduct.smul_tmul, ← hα, Algebra.smul_def, mul_one]
      rfl
  have hκ : Function.Injective κ := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := Γ(S, ⊤))
      (Algebra.linearMap Γ(U, ⊤) Γ(V, ⊤)) hinj
    intro a b hab
    have h' : (a ⊗ₜ[Γ(U, ⊤)] (1 : Γ(U, ⊤))) = b ⊗ₜ[Γ(U, ⊤)] (1 : Γ(U, ⊤)) := by
      apply h
      simp only [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
      exact hab
    simpa using congrArg (TensorProduct.rid Γ(U, ⊤) Γ(S, ⊤)) h'
  let E := AlgEquiv.ofInjective κ hκ
  let θ : Γ(T, ⊤) ⟶ Γ(S, ⊤) := CommRingCat.ofHom
    (E.symm.toRingEquiv.toRingHom.comp (φ.hom.codRestrict κ.range.toSubring hrange))
  have hθ : θ ≫ CommRingCat.ofHom κ.toRingHom = φ := by
    ext x
    change κ (E.symm ⟨φ.hom x, hrange x⟩) = φ.hom x
    exact congrArg Subtype.val (E.apply_symm_apply ⟨φ.hom x, hrange x⟩)
  refine ⟨S.isoSpec.hom ≫ Spec.map θ ≫ T.isoSpec.inv, ?_, ?_⟩
  · dsimp only
    rw [← cancel_epi m.hom, hψm, ← Category.assoc, hm2, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, ← Spec.map_comp, hθ]
  · intro d hd
    have h1 : Spec.map (CommRingCat.ofHom κ.toRingHom) ≫ S.isoSpec.inv ≫ d ≫ T.isoSpec.hom =
        Spec.map φ := by
      rw [hφ, ← hd]
      simp only [← Category.assoc]
      rw [hm2]
    obtain ⟨η, hη⟩ : ∃ η : Γ(T, ⊤) ⟶ Γ(S, ⊤), Spec.map η = S.isoSpec.inv ≫ d ≫ T.isoSpec.hom :=
      ⟨Spec.preimage (S.isoSpec.inv ≫ d ≫ T.isoSpec.hom), Spec.map_preimage _⟩
    rw [← hη, ← Spec.map_comp] at h1
    have h2 := Spec.map_injective h1
    have h3 : η = θ := by
      ext x
      apply hκ
      exact congrArg (fun k : Γ(T, ⊤) ⟶ CommRingCat.of C' => k.hom x) (h2.trans hθ.symm)
    rw [← h3, hη]
    simp

/-- The affine coarse space `U` of a well-nigh affine stack is the affine coequalizer of the
finite flat groupoid presenting the stack: there is a relation scheme `R ⇉ V` whose points give
isomorphisms in `W`, and `q : V ⟶ U` identifies the functions on `U` with the invariant
functions on `V`. -/
private theorem wellNighAffine_affineCoarse_invariants
    (W : StackInGroupoids.{u}) (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U)
    (hmodq : ∀ (Y : Scheme.{u}) (x : (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩),
      pt (yoneda.obj U) ((w.app ⟨op Y⟩).toFunctor.obj ((v.app ⟨op Y⟩).toFunctor.obj x)) =
        pt (yoneda.obj V) x ≫ q)
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h)) :
    ∃ (R : Scheme.{u}) (_ : IsAffine R) (s t : R ⟶ V),
      s ≫ q = t ≫ q ∧ Function.Injective q.appTop.hom ∧
      (∀ c, s.appTop.hom c = t.appTop.hom c → c ∈ Set.range q.appTop.hom) ∧
      ∀ (Y : Scheme.{u}) (r : Y ⟶ R),
        Nonempty ((v.app ⟨op Y⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨r ≫ s⟩⟩) ≅
          (v.app ⟨op Y⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨r ≫ t⟩⟩)) := by
  classical
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v :=
    ⟨hv.1, hv.2.1, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv.2.2 T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  haveI := hV
  haveI := hU
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
      htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data W hW V (hV := hV) v hvMap
  haveI := hR
  haveI := hsFin
  haveI := hsFlat
  haveI := htFin
  haveI := htFlat
  let U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))
  let q0 : V ⟶ U0 :=
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))
  have hq0π : q0 = G.source.affineCoequalizerπ G.target := by
    rw [Scheme.Hom.affineCoequalizerπ_def]
    simp only [q0, Scheme.isoSpec_hom, Subring.subtype]
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarse_among_affines W hW V hV v hv Rrep R ε G.source G.target G.unit
      ht_id hs_id G.unit_source G.unit_target hR hsFin hsFlat hsLfp hsSurj
      htFin htFlat htLfp htSurj U0 q0 rfl (by
        change q0 ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact hq0π)
  have hU0 : IsAffine U0 := inferInstanceAs (IsAffine (Spec _))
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
  have hqd : q ≫ d = q0 := by
    let x : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨𝟙 V⟩⟩
    obtain ⟨m⟩ := hmod0
    have h0 := hom_eq (yoneda.obj U0) ((m.app ⟨op V⟩).toNatTrans.app x)
    change pt (yoneda.obj U0) ((w0.app ⟨op V⟩).toFunctor.obj
      ((v.app ⟨op V⟩).toFunctor.obj x)) = 𝟙 V ≫ q0 at h0
    rw [← hpd, hmodq] at h0
    change (𝟙 V ≫ q) ≫ d = 𝟙 V ≫ q0 at h0
    simpa using h0
  have hq : q = q0 ≫ d' := by
    rw [← hqd, Category.assoc, hdd', Category.comp_id]
  have hst0 : G.source ≫ q0 = G.target ≫ q0 := by
    rw [hq0π]
    exact Scheme.Hom.affineCoequalizer_condition _ _
  refine ⟨R, hR, G.source, G.target, ?_, ?_, ?_, ?_⟩
  · rw [hq]
    simp only [← Category.assoc]
    exact congrArg (fun k => k ≫ d') (by simpa only [Category.assoc] using hst0)
  all_goals
    haveI : IsIso d' := ⟨d, hd'd, hdd'⟩
    have hd'bij : Function.Bijective d'.appTop.hom :=
      have : IsIso d'.appTop := by
        change IsIso (Scheme.Γ.map d'.op)
        infer_instance
      ConcreteCategory.bijective_of_isIso d'.appTop
    let j : CommRingCat.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom) ⟶ Γ(V, ⊤) :=
      CommRingCat.ofHom (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))
    have hq0top : q0.appTop = (Scheme.ΓSpecIso _).hom ≫ j := by
      have h : q0 = V.toSpecΓ ≫ Spec.map j := rfl
      rw [h, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      exact Scheme.ΓSpecIso_naturality j
    have hqtop : ∀ a, q.appTop.hom a =
        j.hom ((Scheme.ΓSpecIso _).hom.hom (d'.appTop.hom a)) := by
      intro a
      rw [hq, Scheme.Hom.comp_appTop, hq0top]
      rfl
  · intro a b hab
    rw [hqtop, hqtop] at hab
    have h1 := Subtype.val_injective hab
    exact hd'bij.1
      ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1 h1)
  · intro c hc
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of
      ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))).hom).2 ⟨c, hc⟩
    obtain ⟨a, ha⟩ := hd'bij.2 y
    refine ⟨a, ?_⟩
    rw [hqtop, ha]
    exact congrArg Subtype.val hy
  · intro Y r
    let ξ : Rrep.space.obj (op Y) := ε.hom.app (op Y) r
    let c := Rrep.objOf ξ
    have hsrc : pt (yoneda.obj V) c.fst = r ≫ G.source := by
      have h1 : Rrep.toSource.app (op Y) ξ = r ≫ G.source :=
        congrArg (fun k : yoneda.obj R ⟶ yoneda.obj V => k.app (op Y) r) hs_id
      rw [SpaceRep.toSource_app] at h1
      exact h1
    have htgt : pt (yoneda.obj V) c.snd = r ≫ G.target := by
      have h1 : Rrep.toBase.app (op Y) ξ = r ≫ G.target :=
        congrArg (fun k : yoneda.obj R ⟶ yoneda.obj V => k.app (op Y) r) ht_id
      rw [SpaceRep.toBase_app] at h1
      exact h1
    have e1 : c.fst = (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from
        ⟨⟨r ≫ G.source⟩⟩) := by
      rw [← hsrc]
      rfl
    have e2 : c.snd = (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from
        ⟨⟨r ≫ G.target⟩⟩) := by
      rw [← htgt]
      rfl
    exact ⟨eqToIso (by rw [e1]) ≪≫ c.iso ≪≫ eqToIso (by rw [e2])⟩

/-- Flat base change of the affine coarse space, on the presentation chart: for the 2-cartesian
pullback `Ws` of a well-nigh affine stack `W` along a flat map `S ⟶ U` from an affine scheme,
the map on `P`-points of a morphism `Ws ⟶ h_T` with `T` affine factors uniquely through the
chart leg `p1 : P ⟶ S`. -/
@[blueprint "well_nigh_affine_pullback_stack_chart_factors"]
theorem wellNighAffine_pullbackStack_chartFactors
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS)
    (Ws : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom Ws W)
    (snd : StackInGroupoids.Hom Ws (schemeStack S))
    (hCartWs : HodgeAtoms.Stack.IsTwoCartesian fst snd w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)))
    (P : Scheme.{u}) (e1 : P ⟶ V) (p1 : P ⟶ S)
    (hpull : e1 ≫ q = p1 ≫ eS)
    (vS : StackInGroupoids.Hom (schemeStack P) Ws)
    (hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS)
    (hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)))
    (T : Scheme.{u}) (hT : IsAffine T)
    (g : StackInGroupoids.Hom Ws (schemeStack T))
    (φ : P ⟶ T)
    (hφ : ∀ (Y : Scheme.{u}) (a : Y ⟶ P),
      pt (yoneda.obj T) (((vS.vcomp g).app ⟨op Y⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)) = a ≫ φ) :
    ∃! d : S ⟶ T, p1 ≫ d = φ := by
  classical
  haveI := hV
  haveI := hU
  haveI := hS
  haveI := hT
  haveI := hFlS
  have hmodq : ∀ (Y : Scheme.{u}) (x : (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩),
      pt (yoneda.obj U) ((w.app ⟨op Y⟩).toFunctor.obj ((v.app ⟨op Y⟩).toFunctor.obj x)) =
        pt (yoneda.obj V) x ≫ q := by
    intro Y x
    obtain ⟨m⟩ := hmod
    exact hom_eq (yoneda.obj U) ((m.app ⟨op Y⟩).toNatTrans.app x)
  obtain ⟨R, hR, s, t, hst, hinj, hex, hrel⟩ :=
    wellNighAffine_affineCoarse_invariants W hW V hV v hv U w q hU hmodq haff
  haveI := hR
  obtain ⟨cell, hequiv⟩ := hCartWs.exists_lift_isEquivalence
  let vpt : ∀ (Y : Scheme.{u}), (Y ⟶ V) → W.toSchPseudofunctor.obj ⟨op Y⟩ := fun Y a =>
    (v.app ⟨op Y⟩).toFunctor.obj
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)
  let sp : ∀ (Y : Scheme.{u}), Ws.toSchPseudofunctor.obj ⟨op Y⟩ → (Y ⟶ S) := fun Y y =>
    pt (yoneda.obj S) ((snd.app ⟨op Y⟩).toFunctor.obj y)
  let gp : ∀ (Y : Scheme.{u}), Ws.toSchPseudofunctor.obj ⟨op Y⟩ → (Y ⟶ T) := fun Y y =>
    pt (yoneda.obj T) ((g.app ⟨op Y⟩).toFunctor.obj y)
  have gp_iso : ∀ (Y : Scheme.{u}) (y y' : Ws.toSchPseudofunctor.obj ⟨op Y⟩),
      Nonempty (y ≅ y') → gp Y y = gp Y y' := by
    rintro Y y y' ⟨i⟩
    exact hom_eq (yoneda.obj T) ((g.app ⟨op Y⟩).toFunctor.mapIso i).hom
  have sp_iso : ∀ (Y : Scheme.{u}) (y y' : Ws.toSchPseudofunctor.obj ⟨op Y⟩),
      Nonempty (y ≅ y') → sp Y y = sp Y y' := by
    rintro Y y y' ⟨i⟩
    exact hom_eq (yoneda.obj S) ((snd.app ⟨op Y⟩).toFunctor.mapIso i).hom
  -- full faithfulness of `(fst, snd)` on fibres
  have huniq : ∀ (Y : Scheme.{u}) (y y' : Ws.toSchPseudofunctor.obj ⟨op Y⟩),
      Nonempty ((fst.app ⟨op Y⟩).toFunctor.obj y ≅ (fst.app ⟨op Y⟩).toFunctor.obj y') →
      sp Y y = sp Y y' → Nonempty (y ≅ y') := by
    rintro Y y y' ⟨i⟩ hs
    have hsnd : (snd.app ⟨op Y⟩).toFunctor.obj y = (snd.app ⟨op Y⟩).toFunctor.obj y' := by
      apply ULift.ext
      apply Discrete.ext
      exact hs
    let F := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)) fst snd cell).app ⟨op Y⟩).toFunctor
    haveI : F.IsEquivalence := hequiv (op Y)
    have j : F.obj y ≅ F.obj y' := by
      refine CategoricalPullback.mkIso i (eqToIso hsnd) ?_
      exact Discrete.hom_eq
    exact ⟨F.preimageIso j⟩
  -- essential surjectivity of `(fst, snd)` on fibres
  have hex' : ∀ (Y : Scheme.{u}) (a : Y ⟶ V) (b : Y ⟶ S), a ≫ q = b ≫ eS →
      ∃ z : Ws.toSchPseudofunctor.obj ⟨op Y⟩,
        Nonempty ((fst.app ⟨op Y⟩).toFunctor.obj z ≅ vpt Y a) ∧ sp Y z = b := by
    intro Y a b hab
    let F := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)) fst snd cell).app ⟨op Y⟩).toFunctor
    haveI : F.IsEquivalence := hequiv (op Y)
    let bS : (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ :=
      show ULift.{u + 1} (Discrete (Y ⟶ S)) from ⟨⟨b⟩⟩
    have hw : (w.app ⟨op Y⟩).toFunctor.obj (vpt Y a) =
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)).app ⟨op Y⟩).toFunctor.obj bS := by
      apply ULift.ext
      apply Discrete.ext
      change pt (yoneda.obj U) ((w.app ⟨op Y⟩).toFunctor.obj (vpt Y a)) = b ≫ eS
      exact (hmodq Y _).trans hab
    let c : CategoricalPullback (w.app ⟨op Y⟩).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)).app ⟨op Y⟩).toFunctor :=
      { fst := vpt Y a
        snd := bS
        iso := eqToIso hw }
    let j : F.obj (F.objPreimage c) ≅ c := F.objObjPreimageIso c
    refine ⟨F.objPreimage c, ⟨?_⟩, ?_⟩
    · exact
        { hom := j.hom.fst
          inv := j.inv.fst
          hom_inv_id := congrArg CategoricalPullback.Hom.fst j.hom_inv_id
          inv_hom_id := congrArg CategoricalPullback.Hom.fst j.inv_hom_id }
    · exact hom_eq (yoneda.obj S) j.hom.snd
  -- restriction of points
  let res : ∀ {Y Z : Scheme.{u}} (c : Y ⟶ Z), Ws.toSchPseudofunctor.obj ⟨op Z⟩ →
      Ws.toSchPseudofunctor.obj ⟨op Y⟩ := fun c z =>
    (Ws.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj z
  have res_sp : ∀ {Y Z : Scheme.{u}} (c : Y ⟶ Z) (z : Ws.toSchPseudofunctor.obj ⟨op Z⟩),
      sp Y (res c z) = c ≫ sp Z z := by
    intro Y Z c z
    have hnat := hom_eq (yoneda.obj S)
      (((Cat.Hom.toNatIso (snd.naturality c.op.toLoc)).app z).hom)
    calc sp Y (res c z)
        = pt (yoneda.obj S)
            (((Ws.toSchPseudofunctor.map c.op.toLoc ≫ snd.app ⟨op Y⟩).toFunctor).obj z) := rfl
      _ = pt (yoneda.obj S)
            (((snd.app ⟨op Z⟩ ≫
              (schemeStack S).toSchPseudofunctor.map c.op.toLoc).toFunctor).obj z) := hnat
      _ = c ≫ sp Z z := rfl
  have res_gp : ∀ {Y Z : Scheme.{u}} (c : Y ⟶ Z) (z : Ws.toSchPseudofunctor.obj ⟨op Z⟩),
      gp Y (res c z) = c ≫ gp Z z := by
    intro Y Z c z
    have hnat := hom_eq (yoneda.obj T)
      (((Cat.Hom.toNatIso (g.naturality c.op.toLoc)).app z).hom)
    calc gp Y (res c z)
        = pt (yoneda.obj T)
            (((Ws.toSchPseudofunctor.map c.op.toLoc ≫ g.app ⟨op Y⟩).toFunctor).obj z) := rfl
      _ = pt (yoneda.obj T)
            (((g.app ⟨op Z⟩ ≫
              (schemeStack T).toSchPseudofunctor.map c.op.toLoc).toFunctor).obj z) := hnat
      _ = c ≫ gp Z z := rfl
  have res_fst : ∀ {Y Z : Scheme.{u}} (c : Y ⟶ Z) (z : Ws.toSchPseudofunctor.obj ⟨op Z⟩)
      (a : Z ⟶ V), Nonempty ((fst.app ⟨op Z⟩).toFunctor.obj z ≅ vpt Z a) →
      Nonempty ((fst.app ⟨op Y⟩).toFunctor.obj (res c z) ≅ vpt Y (c ≫ a)) := by
    rintro Y Z c z a ⟨i⟩
    exact ⟨(Cat.Hom.toNatIso (fst.naturality c.op.toLoc)).app z ≪≫
      (W.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso i ≪≫
      ((Cat.Hom.toNatIso (v.naturality c.op.toLoc)).app
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩)).symm⟩
  obtain ⟨z, hzfst, hzsnd⟩ :=
    hex' (pullback q eS) (pullback.fst q eS) (pullback.snd q eS) pullback.condition
  set ψ : pullback q eS ⟶ T := gp _ z with hψdef
  have key : ∀ (Y : Scheme.{u}) (y : Ws.toSchPseudofunctor.obj ⟨op Y⟩) (c : Y ⟶ pullback q eS),
      Nonempty ((fst.app ⟨op Y⟩).toFunctor.obj y ≅ vpt Y (c ≫ pullback.fst q eS)) →
      sp Y y = c ≫ pullback.snd q eS → gp Y y = c ≫ ψ := by
    rintro Y y c ⟨i⟩ hsy
    obtain ⟨j⟩ := res_fst c z _ hzfst
    have h : Nonempty (y ≅ res c z) :=
      huniq Y y (res c z) ⟨i ≪≫ j.symm⟩ (by rw [hsy, res_sp, hzsnd])
    rw [gp_iso Y _ _ h, res_gp]
  have hψinv : ∀ (Y : Scheme.{u}) (a b : Y ⟶ pullback q eS) (r : Y ⟶ R),
      a ≫ pullback.fst q eS = r ≫ s → b ≫ pullback.fst q eS = r ≫ t →
      a ≫ pullback.snd q eS = b ≫ pullback.snd q eS → a ≫ ψ = b ≫ ψ := by
    intro Y a b r ha hb hab
    obtain ⟨j⟩ := res_fst a z _ hzfst
    obtain ⟨k⟩ := hrel Y r
    rw [← res_gp]
    refine key Y (res a z) b ⟨j ≪≫ ?_⟩ (by rw [res_sp, hzsnd, hab])
    rw [ha, hb]
    exact k
  have hfac := affineQuotient_flat_baseChange s t q hst hinj hex eS ψ hψinv
  obtain ⟨d, hd, huniqd⟩ := hfac
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨mSnd⟩ := hmodSnd
    obtain ⟨mFst⟩ := hmodFst
    let idPt : (schemeStack P).toSchPseudofunctor.obj ⟨op P⟩ :=
      show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩
    let y : Ws.toSchPseudofunctor.obj ⟨op P⟩ := (vS.app ⟨op P⟩).toFunctor.obj idPt
    have hsy : sp P y = p1 := by
      have h := hom_eq (yoneda.obj S) ((mSnd.app ⟨op P⟩).toNatTrans.app idPt)
      change sp P y = 𝟙 P ≫ p1 at h
      rwa [Category.id_comp] at h
    have hfy : Nonempty ((fst.app ⟨op P⟩).toFunctor.obj y ≅ vpt P e1) := by
      have h : Nonempty ((fst.app ⟨op P⟩).toFunctor.obj y ≅ vpt P (𝟙 P ≫ e1)) :=
        by
          have hG : IsGroupoid (W.toSchPseudofunctor.obj ⟨op P⟩) := W.isGroupoid P
          have k : (fst.app ⟨op P⟩).toFunctor.obj y ⟶ vpt P (𝟙 P ≫ e1) :=
            (mFst.app ⟨op P⟩).toNatTrans.app idPt
          have hk : IsIso k := hG.all_isIso k
          exact ⟨@asIso _ _ _ _ k hk⟩
      rwa [Category.id_comp] at h
    have hgy : gp P y = φ := by
      have h := hφ P (𝟙 P)
      rwa [Category.id_comp] at h
    have h := key P y (pullback.lift e1 p1 hpull)
      (by rwa [pullback.lift_fst]) (by rw [pullback.lift_snd, hsy])
    rw [← hd, pullback.lift_snd_assoc] at h
    exact h.symm.trans hgy
  · intro d' hd'
    apply huniqd
    let tι : (schemeStack (pullback q eS)).toSchPseudofunctor.StrongTrans Ws.toSchPseudofunctor :=
      pointTrans Ws.toSchPseudofunctor (pullback q eS) z
    obtain ⟨Rp, hRp⟩ := hvS.2.2 (pullback q eS) tι
    obtain ⟨Z, εZ, p, hεp, _, hpFlat, _, hpSurj⟩ := hRp
    haveI : Flat p := hpFlat
    haveI : Surjective p := hpSurj
    set ξ : Rp.space.obj (op Z) := εZ.hom.app (op Z) (𝟙 Z) with hξdef
    set cZ := Rp.objOf ξ with hcZdef
    set a : Z ⟶ P := pt (yoneda.obj P) cZ.fst with hadef
    have hsndpt : pt (yoneda.obj (pullback q eS)) cZ.snd = p := by
      have h1 : Rp.toBase.app (op Z) ξ = p := by
        have h2 := congrArg (fun k : yoneda.obj Z ⟶ yoneda.obj (pullback q eS) =>
          k.app (op Z) (𝟙 Z)) hεp
        simpa [hξdef] using h2
      rw [SpaceRep.toBase_app] at h1
      exact h1
    have hfst : cZ.fst = (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩) := rfl
    have hyZ : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd = res p z := by
      have h1 : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
          res (pt (yoneda.obj (pullback q eS)) cZ.snd) z := rfl
      rw [hsndpt] at h1
      exact h1
    have hiso : Nonempty ((vS.app ⟨op Z⟩).toFunctor.obj cZ.fst ≅ res p z) :=
      ⟨cZ.iso ≪≫ eqToIso hyZ⟩
    have hgZ : p ≫ ψ = a ≫ φ := by
      rw [← res_gp, ← gp_iso Z _ _ hiso, hfst]
      exact hφ Z a
    have hsZ : p ≫ pullback.snd q eS = a ≫ p1 := by
      rw [← hzsnd, ← res_sp, ← sp_iso Z _ _ hiso, hfst]
      obtain ⟨mSnd⟩ := hmodSnd
      exact hom_eq (yoneda.obj S) ((mSnd.app ⟨op Z⟩).toNatTrans.app
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩))
    haveI : Epi p := AlgebraicGeometry.Flat.epi_of_flat_of_surjective p
    rw [← cancel_epi p, hgZ, ← hd', ← Category.assoc, hsZ, Category.assoc]

/-- The quotient properties of the chart map, transported to the object scheme of a finite flat
groupoid whose arrows are the isomorphisms of the presentation. -/
private theorem coarseAtlas_groupoidQuotient
    (W : StackInGroupoids.{u}) (V U : Scheme.{u}) [IsAffine V] [IsAffine U]
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (Bs : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme Bs) (eU : G.objects.left ≅ V)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ G.arrows.left,
        warr ≫ G.source.left = u₁ ≫ eU.inv ∧ warr ≫ G.target.left = u₂ ≫ eU.inv) ↔
      Nonempty
        ((v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨u₁⟩⟩) ≅
          (v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨u₂⟩⟩)))
    (hqv : ∀ (T : Scheme.{u}) (a : T ⟶ V),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj ((v.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩))) = a ≫ q)
    (hinv : ∃ (R : Scheme.{u}) (_ : IsAffine R) (s t : R ⟶ V),
      s ≫ q = t ≫ q ∧ Function.Injective q.appTop.hom ∧
      (∀ c, s.appTop.hom c = t.appTop.hom c → c ∈ Set.range q.appTop.hom) ∧
      ∀ (Y : Scheme.{u}) (r : Y ⟶ R),
        Nonempty ((v.app ⟨op Y⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨r ≫ s⟩⟩) ≅
          (v.app ⟨op Y⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨r ≫ t⟩⟩))) :
    G.source.left ≫ eU.hom ≫ q = G.target.left ≫ eU.hom ≫ q ∧
    Function.Injective (eU.hom ≫ q).appTop.hom ∧
    (∀ x : Γ(G.objects.left, ⊤), G.source.left.appTop.hom x = G.target.left.appTop.hom x →
      ∃ a, (eU.hom ≫ q).appTop.hom a = x) := by
  obtain ⟨R, _, s, t, _, hinj, hex, hrel⟩ := hinv
  have happ : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Γ(Z, ⊤)),
      (f ≫ g).appTop.hom a = f.appTop.hom (g.appTop.hom a) := by
    intro X Y Z f g a
    rw [Scheme.Hom.comp_appTop]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := (hrep G.arrows.left (G.source.left ≫ eU.hom) (G.target.left ≫ eU.hom)).mp
      ⟨𝟙 _, by simp, by simp⟩
    obtain ⟨i⟩ := h
    have h' := hom_eq (yoneda.obj U) ((w.app ⟨op G.arrows.left⟩).toFunctor.mapIso i).hom
    rw [hqv, hqv] at h'
    simpa only [Category.assoc] using h'
  · have : IsIso eU.hom.appTop := by
      change IsIso (Scheme.Γ.map eU.hom.op)
      infer_instance
    intro a b hab
    rw [happ, happ] at hab
    exact hinj ((ConcreteCategory.bijective_of_isIso eU.hom.appTop).1 hab)
  · intro x hx
    obtain ⟨warr, hs, ht⟩ := (hrep R s t).mpr (by
      have h := hrel R (𝟙 R)
      rwa [Category.id_comp, Category.id_comp] at h)
    obtain ⟨a, ha⟩ := hex (eU.inv.appTop.hom x) (by
      rw [← happ, ← happ, ← hs, ← ht, happ, happ, hx])
    refine ⟨a, ?_⟩
    rw [happ, ha, ← happ, Iso.hom_inv_id]
    simp

/-- The affine coarse space of an affine-target initial morphism, as the spectrum of the
invariant ring of a groupoid on a chart. -/
private theorem coarseAtlas_isoSpecInvariantRing
    {Bs U : Scheme.{u}} (G : Stacks.Groupoids.GroupoidScheme Bs) [IsAffine U]
    (q : G.objects.left ⟶ U)
    (hst : G.source.left ≫ q = G.target.left ≫ q)
    (hinj : Function.Injective q.appTop.hom)
    (hex : ∀ x : Γ(G.objects.left, ⊤), G.source.left.appTop.hom x = G.target.left.appTop.hom x →
      ∃ a, q.appTop.hom a = x) :
    ∃ θ : U ≅ Spec (.of (Stacks.AlgebraicGeometry.invariantRing G)), q ≫ θ.hom = Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum G := by
  have hmem : ∀ a, q.appTop.hom a ∈ Stacks.AlgebraicGeometry.invariantRing G := by
    intro a
    change G.source.left.appTop.hom (q.appTop.hom a) = G.target.left.appTop.hom (q.appTop.hom a)
    have h := congrArg (fun k : G.arrows.left ⟶ U => k.appTop.hom a) hst
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    exact h
  let f : Γ(U, ⊤) →+* Stacks.AlgebraicGeometry.invariantRing G := q.appTop.hom.codRestrict (Stacks.AlgebraicGeometry.invariantRing G) hmem
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun x => ?_⟩
    obtain ⟨a, ha⟩ := hex x.1 x.2
    exact ⟨a, Subtype.ext ha⟩
  let ef : Γ(U, ⊤) ≅ CommRingCat.of (Stacks.AlgebraicGeometry.invariantRing G) :=
    (RingEquiv.ofBijective f hf).toCommRingCatIso
  refine ⟨U.isoSpec ≪≫ Scheme.Spec.mapIso ef.symm.op, ?_⟩
  change q ≫ U.toSpecΓ ≫ Spec.map ef.inv =
    G.objects.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.invariantRing G).subtype)
  have hsub : CommRingCat.ofHom (Stacks.AlgebraicGeometry.invariantRing G).subtype = ef.inv ≫ q.appTop := by
    rw [Iso.eq_inv_comp]
    rfl
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, hsub]

/-- Étale chart description of the map induced on affine coarse spaces by a representably étale
stabilizer-preserving morphism of well-nigh affine stacks: the map `e : B ⟶ U` is étale, and
there is an affine chart `P` of `W0`, étale over the chart `V` of `W`, with `P = B ×_U V`, on
which equal coarse points and isomorphic images in `W` give isomorphic images in `W0`
(Stacks Project, Lemma 106.13.5, Tag 0DUQ, via Lemma 39.23.7, Tag 0DT9). -/
@[blueprint "well_nigh_affine_coarse_etale_atlas"]
theorem wellNighAffine_coarse_etaleAtlas
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    Etale e ∧ ∃ (P : Scheme.{u}) (gP : P ⟶ V) (vP : StackInGroupoids.Hom (schemeStack P) W0),
      IsAffine P ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0),
        ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (ε : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          ε.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∀ (T : Scheme.{u}) (c : T ⟶ P),
        Nonempty ((g.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩)) ≅
          (v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c ≫ gP⟩⟩))) ∧
      (∀ (T : Scheme.{u}) (a : T ⟶ V) (b : T ⟶ B), a ≫ q = b ≫ e →
        ∃ c : T ⟶ P, c ≫ gP = a ∧
          pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩))) = b) ∧
      (∀ (T : Scheme.{u}) (c₁ c₂ : T ⟶ P),
        pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₁⟩⟩))) =
          pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj ((vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₂⟩⟩))) →
        Nonempty ((v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₁ ≫ gP⟩⟩) ≅
          (v.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₂ ≫ gP⟩⟩)) →
        Nonempty ((vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₁⟩⟩) ≅
          (vP.app ⟨op T⟩).toFunctor.obj
            (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c₂⟩⟩))) := by
  classical
  haveI := hV
  haveI := hU
  haveI := hB
  obtain ⟨P, gP, vP, hP, hgP, hvP, hcart, hsq⟩ :=
    wellNighAffine_coarseInduced_etale_pullbackScheme W0 W V0 V hV0 hV π0 v hv0.2.2 hv.2.2
      g hg_et
  haveI := hP
  obtain ⟨Bs, G, G', F, eU, eP, hGo, hGa, hG'o, hG'a, hs, ht, hs', ht', hFet, hsqs, hsqt,
      hstab, hFobj, hrepV, hrepP⟩ :=
    wellNighAffine_coarseInduced_etale_groupoidHom W0 W V P hV hP v vP hv.2.2 hvP g gP hgP
      hg_stab hcart hsq
  haveI := hGo
  haveI := hGa
  haveI := hG'o
  haveI := hG'a
  haveI := hs
  haveI := ht
  haveI := hs'
  haveI := ht'
  haveI := hFet
  let vpt : ∀ (T : Scheme.{u}), (T ⟶ V) → W.toSchPseudofunctor.obj ⟨op T⟩ := fun T a =>
    (v.app ⟨op T⟩).toFunctor.obj
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩)
  let ppt : ∀ (T : Scheme.{u}), (T ⟶ P) → W0.toSchPseudofunctor.obj ⟨op T⟩ := fun T c =>
    (vP.app ⟨op T⟩).toFunctor.obj
      (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩)
  have hrepV' : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ G.arrows.left,
        warr ≫ G.source.left = u₁ ≫ eU.inv ∧ warr ≫ G.target.left = u₂ ≫ eU.inv) ↔
      Nonempty (vpt T u₁ ≅ vpt T u₂) := by
    intro T u₁ u₂
    refine (hrepV T u₁ u₂).trans ?_
    change Nonempty (vpt T (𝟙 T ≫ u₁) ≅ vpt T (𝟙 T ≫ u₂)) ↔ _
    rw [Category.id_comp, Category.id_comp]
  have hrepP' : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      (∃ warr : T ⟶ G'.arrows.left,
        warr ≫ G'.source.left = u₁ ≫ eP.inv ∧ warr ≫ G'.target.left = u₂ ≫ eP.inv) ↔
      Nonempty (ppt T u₁ ≅ ppt T u₂) := by
    intro T u₁ u₂
    refine (hrepP T u₁ u₂).trans ?_
    change Nonempty (ppt T (𝟙 T ≫ u₁) ≅ ppt T (𝟙 T ≫ u₂)) ↔ _
    rw [Category.id_comp, Category.id_comp]
  obtain ⟨qP, hqP⟩ : ∃ qP : P ⟶ B, ∀ (T : Scheme.{u}) (c : T ⟶ P),
      pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj (ppt T c)) = c ≫ qP := by
    obtain ⟨φ, hφ, -⟩ := schemeStackHom_representation (vP.vcomp w0)
    refine ⟨φ, fun T c => ?_⟩
    change pt (yoneda.obj B) (((vP.vcomp w0).app ⟨op T⟩).toFunctor.obj
      (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩)) = c ≫ φ
    rw [hφ]
    rfl
  have hqv : ∀ (T : Scheme.{u}) (a : T ⟶ V),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj (vpt T a)) = a ≫ q := by
    intro T a
    obtain ⟨m⟩ := hmod
    exact hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩))
  have hgv : ∀ (T : Scheme.{u}) (c : T ⟶ P),
      Nonempty ((g.app ⟨op T⟩).toFunctor.obj (ppt T c) ≅ vpt T (c ≫ gP)) := by
    intro T c
    obtain ⟨m⟩ := hsq
    have : IsGroupoid (W.toSchPseudofunctor.obj ⟨op T⟩) := W.isGroupoid T
    have k : (g.app ⟨op T⟩).toFunctor.obj (ppt T c) ⟶ vpt T (c ≫ gP) :=
      (m.app ⟨op T⟩).toNatTrans.app
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩)
    have hk : IsIso k := this.all_isIso k
    exact ⟨@asIso _ _ _ _ k hk⟩
  have hqe : qP ≫ e = gP ≫ q := by
    obtain ⟨m⟩ := heMod
    have h1 := hom_eq (yoneda.obj U) ((m.app ⟨op P⟩).toNatTrans.app (ppt P (𝟙 P)))
    change pt (yoneda.obj B) ((w0.app ⟨op P⟩).toFunctor.obj (ppt P (𝟙 P))) ≫ e =
      pt (yoneda.obj U) ((w.app ⟨op P⟩).toFunctor.obj
        ((g.app ⟨op P⟩).toFunctor.obj (ppt P (𝟙 P)))) at h1
    obtain ⟨i⟩ := hgv P (𝟙 P)
    have h2 := hom_eq (yoneda.obj U) ((w.app ⟨op P⟩).toFunctor.mapIso i).hom
    change pt (yoneda.obj U) ((w.app ⟨op P⟩).toFunctor.obj
        ((g.app ⟨op P⟩).toFunctor.obj (ppt P (𝟙 P)))) =
      pt (yoneda.obj U) ((w.app ⟨op P⟩).toFunctor.obj (vpt P (𝟙 P ≫ gP))) at h2
    rw [hqP, h2, hqv] at h1
    simpa only [Category.id_comp] using h1
  have hinvV := wellNighAffine_affineCoarse_invariants W hW V hV v hv U w q hU
    (fun Y x => hqv Y (pt (yoneda.obj V) x)) haff
  have hinvP := wellNighAffine_affineCoarse_invariants W0 hW0 P hP vP
    ⟨(schemeStack P).isGroupoid, W0.isGroupoid, hvP⟩ B w0 qP hB
    (fun Y x => hqP Y (pt (yoneda.obj P) x)) haff0
  obtain ⟨hstV, hinjV, hexV⟩ :=
    coarseAtlas_groupoidQuotient W V U v w q Bs G eU hrepV' hqv hinvV
  obtain ⟨hstP, hinjP, hexP⟩ :=
    coarseAtlas_groupoidQuotient W0 P B vP w0 qP Bs G' eP hrepP' hqP hinvP
  have hcompat : (eP.hom ≫ qP) ≫ e = F.mapObjects.left ≫ eU.hom ≫ q := by
    rw [hFobj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hqe]
  have heet : Etale e := by
    refine wellNighAffine_coarseInduced_etale_ofCartesianInvariants Bs G G' F U B hU hB
      hGo hGa hG'o hG'a (eU.hom ≫ q) (eP.hom ≫ qP) e hs ht hs' ht' hFet hsqs hsqt hstab
      hcompat hinjV hinjP hexV hexP ?_ ?_
    · intro a
      have h := congrArg (fun k : G.arrows.left ⟶ U => k.appTop.hom a) hstV
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop (G.target.left)] at h
      exact h
    · intro a
      have h := congrArg (fun k : G'.arrows.left ⟶ B => k.appTop.hom a) hstP
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop (G'.target.left)] at h
      exact h
  have hpb := Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_mapObjects_of_etale_invariantRingMap
    F hsqt hstab
    (Stacks.AlgebraicGeometry.GroupoidScheme.etale_invariantRingMap F hsqs hsqt hstab)
  obtain ⟨θU, hθU⟩ := coarseAtlas_isoSpecInvariantRing G (eU.hom ≫ q) hstV hinjV hexV
  obtain ⟨θB, hθB⟩ := coarseAtlas_isoSpecInvariantRing G' (eP.hom ≫ qP) hstP hinjP hexP
  have hθ : e ≫ θU.hom =
      θB.hom ≫ Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.GroupoidScheme.invariantRingMap F)) := by
    have h : (eP.hom ≫ qP) ≫ e ≫ θU.hom =
        (eP.hom ≫ qP) ≫ θB.hom ≫
          Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.GroupoidScheme.invariantRingMap F)) := by
      rw [← Category.assoc, hcompat, Category.assoc, hθU]
      conv_rhs => rw [← Category.assoc, hθB]
      exact hpb.w
    have : IsAffine (Spec (.of (Stacks.AlgebraicGeometry.invariantRing G))) := inferInstance
    apply ext_of_isAffine
    have h' := congrArg (fun k => k.appTop) h
    simp only [Scheme.Hom.comp_appTop (eP.hom ≫ qP)] at h'
    ext x
    exact hinjP (congrArg (fun k => k.hom x) h')
  refine ⟨heet, P, gP, vP, hP, hvP, hgv, ?_, ?_⟩
  · intro T a b hab
    have h0 : (a ≫ eU.inv) ≫ Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum G =
        (b ≫ θB.hom) ≫ Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.GroupoidScheme.invariantRingMap F)) := by
      rw [← hθU]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← hθ]
      rw [← Category.assoc, hab, Category.assoc]
    obtain ⟨c0, h1, h2⟩ := hpb.exists_lift (a ≫ eU.inv) (b ≫ θB.hom) h0
    refine ⟨c0 ≫ eP.hom, ?_, ?_⟩
    · rw [hFobj] at h1
      simp only [← Category.assoc] at h1
      exact (cancel_mono eU.inv).mp h1
    · change pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj (ppt T (c0 ≫ eP.hom))) = b
      rw [hqP]
      rw [← hθB] at h2
      simp only [← Category.assoc] at h2 ⊢
      exact (cancel_mono θB.hom).mp h2
  · intro T c₁ c₂ hb ⟨i⟩
    change pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj (ppt T c₁)) =
      pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj (ppt T c₂)) at hb
    rw [hqP, hqP] at hb
    obtain ⟨warr, hws, hwt⟩ := (hrepV' T (c₁ ≫ gP) (c₂ ≫ gP)).mpr ⟨i⟩
    have h0 : warr ≫ G.source.left = (c₁ ≫ eP.inv) ≫ F.mapObjects.left := by
      rw [hws, hFobj]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    obtain ⟨r, hr1, hr2⟩ := hsqs.exists_lift warr (c₁ ≫ eP.inv) h0
    have hobj : (r ≫ G'.target.left) ≫ F.mapObjects.left = (c₂ ≫ eP.inv) ≫ F.mapObjects.left := by
      rw [Category.assoc, ← hsqt.w, ← Category.assoc, hr1, hwt, hFobj]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hcoarse : (r ≫ G'.target.left) ≫ eP.hom ≫ qP = (c₂ ≫ eP.inv) ≫ eP.hom ≫ qP := by
      rw [Category.assoc, ← hstP, ← Category.assoc, hr2]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hb]
    have htgt : r ≫ G'.target.left = c₂ ≫ eP.inv := by
      apply hpb.hom_ext hobj
      rw [← hθB, ← Category.assoc, hcoarse, Category.assoc]
    exact (hrepP' T c₁ c₂).mp ⟨r, hr2, htgt⟩

end HodgeAtoms.Stack
