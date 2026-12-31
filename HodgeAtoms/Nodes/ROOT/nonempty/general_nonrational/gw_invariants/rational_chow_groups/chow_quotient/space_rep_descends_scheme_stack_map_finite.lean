module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An étale algebra over a finite-dimensional algebra over a field is finite-dimensional over
that field. -/
private lemma module_finite_of_etale_of_finite_over_field
    {K A B : Type u} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    letI : Algebra K B := RingHom.toAlgebra ((algebraMap A B).comp (algebraMap K A))
    Module.Finite K B := by
  classical
  let _ : Algebra K B := RingHom.toAlgebra ((algebraMap A B).comp (algebraMap K A))
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have _ : IsNoetherianRing A := isNoetherian_of_tower K inferInstance
  have _ : Finite (PrimeSpectrum A) := inferInstance
  let _ : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  let I : Ideal A := nilradical A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical A
  let J : Ideal B := I.map (algebraMap A B)
  -- Step 1: Express `I` and `J` as finite intersections of maximal ideals / their extensions.
  have hmax : ∀ p : PrimeSpectrum A, p.asIdeal.IsMaximal :=
    fun p => IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  have hcop : ∀ p q : PrimeSpectrum A, p ≠ q → IsCoprime p.asIdeal q.asIdeal := by
    intro p q hpq
    have := hmax p
    have := hmax q
    exact Ideal.isCoprime_iff_sup_eq.2
      ((hmax p).coprime_of_ne (hmax q) (fun h => hpq (PrimeSpectrum.ext h)))
  have hprod_inf : ∀ (s : Finset (PrimeSpectrum A)),
      (∏ p ∈ s, p.asIdeal) = ⨅ p ∈ s, p.asIdeal := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.iInf_insert, ih]
      have hcop_s : IsCoprime a.asIdeal (∏ p ∈ s, p.asIdeal) :=
        IsCoprime.prod_right fun p hp => hcop a p (fun h => ha (h ▸ hp))
      rw [← ih]
      exact Ideal.mul_eq_inf_of_isCoprime hcop_s
  have hI_prod : I = ∏ p : PrimeSpectrum A, p.asIdeal := by
    rw [hprod_inf]
    apply le_antisymm
    · rw [le_iInf₂_iff]
      intro p _
      exact nilradical_le_prime p.asIdeal
    · intro x hx
      rw [Ideal.mem_iInf] at hx
      change x ∈ (⊥ : Ideal A).radical
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun P ⟨_, hP⟩ => ?_
      have := hx ⟨P, hP⟩
      simpa using this
  have hJ_inf : J = ⨅ p : PrimeSpectrum A, p.asIdeal.map (algebraMap A B) := by
    have hmap_prod : ∀ (s : Finset (PrimeSpectrum A)),
        (∏ p ∈ s, p.asIdeal).map (algebraMap A B) =
          ⨅ p ∈ s, p.asIdeal.map (algebraMap A B) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Ideal.map_top]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Ideal.map_mul, Finset.iInf_insert, ← ih]
        have hcop_s : IsCoprime a.asIdeal (∏ p ∈ s, p.asIdeal) :=
          IsCoprime.prod_right fun p hp => hcop a p (fun h => ha (h ▸ hp))
        have hcop_map : IsCoprime (a.asIdeal.map (algebraMap A B))
            ((∏ p ∈ s, p.asIdeal).map (algebraMap A B)) :=
          Ideal.isCoprime_iff_sup_eq.2 (by
            rw [← Ideal.map_sup, Ideal.isCoprime_iff_sup_eq.1 hcop_s, Ideal.map_top])
        exact Ideal.mul_eq_inf_of_isCoprime hcop_map
    simpa [J, hI_prod] using hmap_prod Finset.univ
  -- Step 2: `B ⧸ J` is finite over `K`.
  have hfin_p : ∀ p : PrimeSpectrum A,
      Module.Finite K (B ⧸ p.asIdeal.map (algebraMap A B)) := by
    intro p
    have : p.asIdeal.IsMaximal := hmax p
    let _ : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have : Module.Finite K (A ⧸ p.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.Etale (A ⧸ p.asIdeal) ((A ⧸ p.asIdeal) ⊗[A] B) := inferInstance
    have : Module.Finite (A ⧸ p.asIdeal) ((A ⧸ p.asIdeal) ⊗[A] B) :=
      Algebra.FormallyUnramified.finite_of_free (A ⧸ p.asIdeal) ((A ⧸ p.asIdeal) ⊗[A] B)
    have : Module.Finite K ((A ⧸ p.asIdeal) ⊗[A] B) :=
      Module.Finite.trans (A ⧸ p.asIdeal) ((A ⧸ p.asIdeal) ⊗[A] B)
    let eP : (B ⧸ p.asIdeal.map (algebraMap A B)) ≃ₐ[A] (A ⧸ p.asIdeal) ⊗[A] B :=
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B p.asIdeal).restrictScalars A).trans
        (Algebra.TensorProduct.comm A B (A ⧸ p.asIdeal))
    exact Module.Finite.of_surjective (eP.symm.toLinearMap.restrictScalars K) eP.symm.surjective
  have : Module.Finite K (B ⧸ J) := by
    let Φ : (B ⧸ J) →ₗ[K] (∀ p : PrimeSpectrum A, B ⧸ p.asIdeal.map (algebraMap A B)) :=
      LinearMap.pi fun p =>
        (Ideal.Quotient.factorₐ K (show J ≤ p.asIdeal.map (algebraMap A B) by
          rw [hJ_inf]; exact iInf_le _ p)).toLinearMap
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, hJ_inf, Ideal.mem_iInf]
      intro p
      have hp := congrFun hx p
      change Ideal.Quotient.mk (p.asIdeal.map (algebraMap A B)) b = 0 at hp
      exact Ideal.Quotient.eq_zero_iff_mem.1 hp
    exact Module.Finite.of_injective Φ hΦ_inj
  -- Step 3: By induction on `k`, `B ⧸ J ^ k` is finite over `K`.
  have hfin_pow : ∀ k : ℕ, Module.Finite K (B ⧸ J ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (B ⧸ (⊤ : Ideal B)) := Submodule.Quotient.subsingleton_iff.2 rfl
      exact inferInstance
    | succ k ih =>
      have : Module.Finite K (B ⧸ J ^ k) := ih
      let π : (B ⧸ J ^ (k + 1)) →ₗ[K] (B ⧸ J ^ k) :=
        (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (Nat.le_succ k))).toLinearMap
      have hπ_surj : Function.Surjective π :=
        Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hJk_fg : (J ^ k).FG := by
        have hIk_fg : (I ^ k).FG := IsNoetherian.noetherian (I ^ k)
        have hmap : J ^ k = (I ^ k).map (algebraMap A B) := by
          rw [Ideal.map_pow]
        rw [hmap]
        exact hIk_fg.map (algebraMap A B)
      obtain ⟨S, hS⟩ := hJk_fg
      let coord (a : S) : (B ⧸ J) →ₗ[K] LinearMap.ker π :=
        Submodule.liftQ (J.restrictScalars K)
          { toFun := fun b =>
              ⟨Ideal.Quotient.mk (J ^ (k + 1)) (a.1 * b), by
                change Ideal.Quotient.mk (J ^ k) (a.1 * b) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem]
                exact Ideal.mul_mem_right b (J ^ k) (by rw [← hS]; exact Ideal.subset_span a.2)⟩
            map_add' := fun b₁ b₂ => by
              ext; simp [mul_add]
            map_smul' := fun r b => by
              ext; simp [Algebra.smul_def]; ring_nf }
          (fun b hb => by
            ext
            change Ideal.Quotient.mk (J ^ (k + 1)) (a.1 * b) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ]
            exact Ideal.mul_mem_mul (by rw [← hS]; exact Ideal.subset_span a.2) hb)
      let ψ : (S → B ⧸ J) →ₗ[K] LinearMap.ker π :=
        ∑ a : S, coord a ∘ₗ LinearMap.proj (R := K) (φ := fun _ : S => B ⧸ J) a
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨x, hx⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hb : b ∈ J ^ k := by
          change Ideal.Quotient.mk (J ^ k) b = 0 at hx
          exact Ideal.Quotient.eq_zero_iff_mem.1 hx
        rw [← hS, Submodule.mem_span_finset] at hb
        obtain ⟨c, _, hc⟩ := hb
        refine ⟨fun a => Ideal.Quotient.mk J (c a.1), ?_⟩
        ext
        simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          Submodule.coe_sum]
        change ∑ a : S, Ideal.Quotient.mk (J ^ (k + 1)) (a.1 * c a.1) =
          Ideal.Quotient.mk (J ^ (k + 1)) b
        rw [← map_sum, ← hc, Finset.sum_coe_sort S (fun a => a * c a)]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_eq_mul, mul_comm]
      have : Module.Finite K (LinearMap.ker π) := Module.Finite.of_surjective ψ hψ_surj
      have : Module.Finite K ((B ⧸ J ^ (k + 1)) ⧸ LinearMap.ker π) :=
        Module.Finite.of_surjective (π.quotKerEquivOfSurjective hπ_surj).symm.toLinearMap
          (π.quotKerEquivOfSurjective hπ_surj).symm.surjective
      exact Module.Finite.of_submodule_quotient (LinearMap.ker π)
  have hJn : J ^ n = ⊥ := by
    have : J ^ n = (I ^ n).map (algebraMap A B) := (Ideal.map_pow _ _ _).symm
    rw [this, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  have : Module.Finite K (B ⧸ (⊥ : Ideal B)) := hJn ▸ hfin_pow n
  let eBot : (B ⧸ (⊥ : Ideal B)) →ₗ[K] B :=
    { toFun := Ideal.Quotient.lift ⊥ (RingHom.id B) (fun _ h => h)
      map_add' := map_add _
      map_smul' := fun r x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change (RingHom.id B) (algebraMap K B r * b) = r • b
        simp [Algebra.smul_def] }
  exact Module.Finite.of_surjective eBot (fun b => ⟨Ideal.Quotient.mk ⊥ b, rfl⟩)

/-- Base-change identification `R.space ≅ pullback R'.toBase (yoneda.map s)` over `L`. -/
private noncomputable def spaceRep_pullback_iso
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {B L : Scheme.{u}} (s : L ⟶ B)
    (r : StackInGroupoids.Hom (schemeStack B) X)
    (R' : SpaceRep p r)
    (R : SpaceRep p ((_root_.HodgeAtoms.schemeStackMap s).vcomp r)) :
    { e : R.space ≅ pullback R'.toBase (yoneda.map s) //
      e.hom ≫ pullback.snd R'.toBase (yoneda.map s) = R.toBase } := by
  let r' : StackInGroupoids.Hom (schemeStack L) X := (_root_.HodgeAtoms.schemeStackMap s).vcomp r
  let toObj {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (p.app ⟨b⟩).toFunctor (r'.app ⟨b⟩).toFunctor) :
      CategoricalPullback (p.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor :=
    ⟨c.fst, ((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd, c.iso⟩
  have hObj_iso : ∀ {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ : CategoricalPullback (p.app ⟨b⟩).toFunctor (r'.app ⟨b⟩).toFunctor},
      Nonempty (c₁ ≅ c₂) → Nonempty (toObj c₁ ≅ toObj c₂) := by
    rintro b c₁ c₂ ⟨e⟩
    refine ⟨CategoricalPullback.mkIso
      { hom := e.hom.fst, inv := e.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst e.inv_hom_id }
      (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.mapIso
        { hom := e.hom.snd, inv := e.inv.snd
          hom_inv_id := congrArg CategoricalPullback.Hom.snd e.hom_inv_id
          inv_hom_id := congrArg CategoricalPullback.Hom.snd e.inv_hom_id }) e.hom.w⟩
  have hpointOf_eq : ∀ {G : SchPseudofunctor.{u}} {f : S.toSchPseudofunctor.StrongTrans G}
      {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
      (Q : SpaceRep f t) {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor},
      Q.pointOf c = Q.pointOf d ↔ Nonempty (c ≅ d) := by
    intro G f T t Q b c d
    have := Q.isEquivalence b
    constructor
    · intro h
      have ec : Q.objOf (Q.pointOf c) ≅ c := (Q.equiv b).asEquivalence.counitIso.app c
      have ed : Q.objOf (Q.pointOf d) ≅ d := (Q.equiv b).asEquivalence.counitIso.app d
      exact ⟨ec.symm ≪≫ eqToIso (congrArg Q.objOf h) ≪≫ ed⟩
    · rintro ⟨e⟩
      exact hom_eq Q.space (T := b.unop) ((Q.equiv b).inv.map e.hom)
  have hmap_pointOf : ∀ {G : SchPseudofunctor.{u}} {f : S.toSchPseudofunctor.StrongTrans G}
      {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
      (Q : SpaceRep f t) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Q.space.map v (Q.pointOf c) =
        Q.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj c) := by
    intro G f T t Q b b' v c
    have := Q.isEquivalence b
    have ec : Q.objOf (Q.pointOf c) ≅ c := (Q.equiv b).asEquivalence.counitIso.app c
    rw [← Q.pointOf_objOf (Q.space.map v (Q.pointOf c)), hpointOf_eq Q]
    exact ⟨((Q.naturality v).app
        (show ULift.{u + 1} (Discrete (Q.space.obj b)) from ⟨⟨Q.pointOf c⟩⟩)) ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).mapIso ec⟩
  have htoObj_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback (p.app ⟨b⟩).toFunctor (r'.app ⟨b⟩).toFunctor),
      Nonempty (toObj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p r' v).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p r v).obj (toObj c)) := by
    intro b b' v c
    refine ⟨CategoricalPullback.mkIso (Iso.refl _)
      ((Cat.Hom.toNatIso ((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc)).app c.snd) ?_⟩
    erw [(p.app ⟨b'⟩).toFunctor.map_id _, Category.id_comp]
    have hinv : (r'.naturality v.toLoc).inv.toNatTrans.app c.snd =
        (r.naturality v.toLoc).inv.toNatTrans.app
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) ≫
        (r.app ⟨b'⟩).toFunctor.map
          (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).inv.toNatTrans.app c.snd) :=
      Pseudofunctor.StrongTrans.comp_naturality_inv_app
        (_root_.HodgeAtoms.schemeStackMap s) r v.toLoc c.snd
    change (p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
        (r.naturality v.toLoc).inv.toNatTrans.app
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) =
      ((p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
        (r'.naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
        (r.app ⟨b'⟩).toFunctor.map
          (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).hom.toNatTrans.app c.snd)
    have hcancel :
        ((r.naturality v.toLoc).inv.toNatTrans.app
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) ≫
        (r.app ⟨b'⟩).toFunctor.map
          (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
        (r.app ⟨b'⟩).toFunctor.map
          (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).hom.toNatTrans.app c.snd) =
        (r.naturality v.toLoc).inv.toNatTrans.app
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [(r.app ⟨b'⟩).toFunctor.map_id _, Category.comp_id]
    rw [hinv]
    calc (p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (r.naturality v.toLoc).inv.toNatTrans.app
              (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd)
        = (p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            ((r.naturality v.toLoc).inv.toNatTrans.app
              (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) ≫
            (r.app ⟨b'⟩).toFunctor.map
              (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
            (r.app ⟨b'⟩).toFunctor.map
              (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).hom.toNatTrans.app c.snd) :=
          congrArg _ (congrArg _ hcancel.symm)
      _ = ((p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (r.naturality v.toLoc).inv.toNatTrans.app
              (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj c.snd) ≫
            (r.app ⟨b'⟩).toFunctor.map
              (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).inv.toNatTrans.app c.snd)) ≫
            (r.app ⟨b'⟩).toFunctor.map
              (((_root_.HodgeAtoms.schemeStackMap s).naturality v.toLoc).hom.toNatTrans.app c.snd) := by
          simp only [Category.assoc]
  let fwd₁ : R.space ⟶ R'.space :=
    { app := fun b => TypeCat.ofHom fun x => R'.pointOf (toObj (R.objOf x))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro x
        change R'.pointOf (toObj (R.objOf (R.space.map v x))) =
          R'.space.map v (R'.pointOf (toObj (R.objOf x)))
        rw [hmap_pointOf R' v (toObj (R.objOf x)), hpointOf_eq R']
        have hnatR : R.objOf (R.space.map v x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p r' v).obj (R.objOf x) :=
          (R.naturality v).app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
        obtain ⟨e1⟩ := hObj_iso ⟨hnatR⟩
        obtain ⟨e2⟩ := htoObj_map v (R.objOf x)
        exact ⟨e1 ≪≫ e2⟩ }
  have hcomm : fwd₁ ≫ R'.toBase = R.toBase ≫ yoneda.map s := by
    ext b x
    change R'.toBase.app b (R'.pointOf (toObj (R.objOf x))) = (R.toBase.app b x) ≫ s
    have := R'.isEquivalence b
    have ec : R'.objOf (R'.pointOf (toObj (R.objOf x))) ≅ toObj (R.objOf x) :=
      (R'.equiv b).asEquivalence.counitIso.app (toObj (R.objOf x))
    exact hom_eq (yoneda.obj B) (T := b.unop) ec.hom.snd
  let fwd : R.space ⟶ pullback R'.toBase (yoneda.map s) := pullback.lift fwd₁ R.toBase hcomm
  have hfwd_iso : IsIso fwd := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro b
    rw [isIso_iff_bijective]
    have hpb_b := (isLimitOfPreserves ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj b)
      (limit.isLimit (cospan R'.toBase (yoneda.map s))))
    have hfwd_fst : fwd ≫ pullback.fst R'.toBase (yoneda.map s) = fwd₁ :=
      pullback.lift_fst fwd₁ R.toBase hcomm
    have hfwd_snd : fwd ≫ pullback.snd R'.toBase (yoneda.map s) = R.toBase :=
      pullback.lift_snd fwd₁ R.toBase hcomm
    constructor
    · intro x₁ x₂ hx
      have h1 : fwd₁.app b x₁ = fwd₁.app b x₂ := by
        have h_eq := congrArg ((pullback.fst R'.toBase (yoneda.map s)).app b) hx
        have hf1 := congrArg (fun k : R.space ⟶ R'.space => k.app b x₁) hfwd_fst
        have hf2 := congrArg (fun k : R.space ⟶ R'.space => k.app b x₂) hfwd_fst
        exact hf1.symm.trans (h_eq.trans hf2)
      have h2 : R.toBase.app b x₁ = R.toBase.app b x₂ := by
        have h_eq := congrArg ((pullback.snd R'.toBase (yoneda.map s)).app b) hx
        have hs1 := congrArg (fun k : R.space ⟶ yoneda.obj L => k.app b x₁) hfwd_snd
        have hs2 := congrArg (fun k : R.space ⟶ yoneda.obj L => k.app b x₂) hfwd_snd
        exact hs1.symm.trans (h_eq.trans hs2)
      obtain ⟨e'⟩ := (hpointOf_eq R').1 h1
      have hsnd : (R.objOf x₁).snd = (R.objOf x₂).snd := by
        apply ULift.ext; apply Discrete.ext; exact h2
      have hc : R.objOf x₁ ≅ R.objOf x₂ :=
        CategoricalPullback.mkIso
          { hom := e'.hom.fst, inv := e'.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst e'.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst e'.inv_hom_id }
          (eqToIso hsnd) (by
            have hw := e'.hom.w
            dsimp [toObj] at hw
            change (p.app ⟨b⟩).toFunctor.map e'.hom.fst ≫ (R.objOf x₂).iso.hom =
              (R.objOf x₁).iso.hom ≫ (r'.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
            refine hw.trans (congrArg _ ?_)
            change (r.app ⟨b⟩).toFunctor.map e'.hom.snd =
              (r.app ⟨b⟩).toFunctor.map
                (((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.map (eqToHom hsnd))
            exact congrArg (r.app ⟨b⟩).toFunctor.map Discrete.hom_eq)
      have hx_eq : R.pointOf (R.objOf x₁) = R.pointOf (R.objOf x₂) :=
        (hpointOf_eq R).2 ⟨hc⟩
      simpa [R.pointOf_objOf] using hx_eq
    · intro z
      let x' : R'.space.obj b := (pullback.fst R'.toBase (yoneda.map s)).app b z
      let u : b.unop ⟶ L := (pullback.snd R'.toBase (yoneda.map s)).app b z
      have hxu : R'.toBase.app b x' = u ≫ s :=
        congrArg (fun k : pullback R'.toBase (yoneda.map s) ⟶ yoneda.obj B => k.app b z)
          pullback.condition
      let uObj : (schemeStack L).toSchPseudofunctor.obj ⟨b⟩ :=
        show ULift.{u + 1} (Discrete (b.unop ⟶ L)) from ⟨⟨u⟩⟩
      have hsnd : (R'.objOf x').snd =
          ((_root_.HodgeAtoms.schemeStackMap s).app ⟨b⟩).toFunctor.obj uObj := by
        apply ULift.ext; apply Discrete.ext; exact hxu
      let c : CategoricalPullback (p.app ⟨b⟩).toFunctor (r'.app ⟨b⟩).toFunctor :=
        ⟨(R'.objOf x').fst, uObj,
         (R'.objOf x').iso ≪≫ (r.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd)⟩
      let x : R.space.obj b := R.pointOf c
      refine ⟨x, ?_⟩
      have := R.isEquivalence b
      have ec : R.objOf x ≅ c := (R.equiv b).asEquivalence.counitIso.app c
      have h1 : (pullback.fst R'.toBase (yoneda.map s)).app b (fwd.app b x) = x' := by
        have hf := congrArg (fun k : R.space ⟶ R'.space => k.app b x) hfwd_fst
        refine hf.trans ?_
        change R'.pointOf (toObj (R.objOf x)) = x'
        rw [← R'.pointOf_objOf x', hpointOf_eq R']
        obtain ⟨e1⟩ := hObj_iso ⟨ec⟩
        let e2 : toObj c ≅ R'.objOf x' :=
          CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd.symm) (by
            erw [(p.app ⟨b⟩).toFunctor.map_id _, Category.id_comp]
            change (R'.objOf x').iso.hom =
              ((R'.objOf x').iso.hom ≫ (r.app ⟨b⟩).toFunctor.map (eqToHom hsnd)) ≫
                (r.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.comp_id])
        exact ⟨e1 ≪≫ e2⟩
      have h2 : (pullback.snd R'.toBase (yoneda.map s)).app b (fwd.app b x) = u := by
        have hs := congrArg (fun k : R.space ⟶ yoneda.obj L => k.app b x) hfwd_snd
        refine hs.trans ?_
        exact hom_eq (yoneda.obj L) (T := b.unop) ec.hom.snd
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · exact yonedaEquiv.injective (by
          change (pullback.fst R'.toBase (yoneda.map s)).app b (yonedaEquiv (yonedaEquiv.symm (fwd.app b x))) =
            (pullback.fst R'.toBase (yoneda.map s)).app b (yonedaEquiv (yonedaEquiv.symm z))
          simpa only [Equiv.apply_symm_apply] using h1)
      · exact yonedaEquiv.injective (by
          change (pullback.snd R'.toBase (yoneda.map s)).app b (yonedaEquiv (yonedaEquiv.symm (fwd.app b x))) =
            (pullback.snd R'.toBase (yoneda.map s)).app b (yonedaEquiv (yonedaEquiv.symm z))
          simpa only [Equiv.apply_symm_apply] using h2)
  exact ⟨asIso fwd, pullback.lift_snd fwd₁ R.toBase hcomm⟩

/-- A finite nonempty scheme representation of a field-valued fibre descends once the fibre is
already known to be represented by an algebraic space over the original field. -/
@[blueprint "space_rep_descends_scheme_stack_map_finite"]
theorem spaceRep_descends_schemeStackMap_finite
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R' : SpaceRep p r)
    (R : SpaceRep p ((_root_.HodgeAtoms.schemeStackMap s).vcomp r))
    (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (hfinite : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hnonempty : Nonempty T) :
    ∃ (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧ Nonempty T' := by
  classical
  let B : Scheme.{u} := Spec (CommRingCat.of F)
  let f : T ⟶ L := yoneda.preimage (e.hom ≫ R.toBase)
  have : IsFinite f := hfinite
  have hf_map : yoneda.map f = e.hom ≫ R.toBase := yoneda.map_preimage _
  -- Step 0: Base-change iso `ePb : yoneda.obj T ≅ pullback R'.toBase (yoneda.map s)` over `L`.
  obtain ⟨eSpace, heSpace⟩ := spaceRep_pullback_iso p s r R' R
  let ePb : yoneda.obj T ≅ pullback R'.toBase (yoneda.map s) := e ≪≫ eSpace
  have hePb_snd : ePb.hom ≫ pullback.snd R'.toBase (yoneda.map s) = yoneda.map f := by
    rw [Iso.trans_hom, Category.assoc, heSpace, hf_map]
  let toR' : yoneda.obj T ⟶ R'.space := ePb.hom ≫ pullback.fst R'.toBase (yoneda.map s)
  have hpb_T : IsPullback toR' (yoneda.map f) R'.toBase (yoneda.map s) := by
    have h1 := IsPullback.of_hasPullback R'.toBase (yoneda.map s)
    refine IsPullback.of_iso h1 ePb.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [toR']
    · rw [← hePb_snd]; simp
    · simp
    · simp
  -- Step 1: `L` is affine (`Spec K` for a field `K`), and `s : L ⟶ B` is flat, surjective, qc.
  obtain ⟨K, hK, ⟨eL⟩⟩ := hL
  let _ : Field K := hK.toField
  have : IsAffine L := IsAffine.of_isIso eL.hom
  have : IsAffine T := isAffine_of_isAffineHom f
  have : QuasiCompact s := inferInstance
  have : Flat s := by
    have hφ : Flat (Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop)) := by
      rw [Flat.SpecMap_iff]
      let _ : Algebra F Γ(L, ⊤) := ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop).hom.toAlgebra
      exact Module.Flat.of_free
    have hfac : s = L.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop) ≫
        Spec.map (Scheme.ΓSpecIso (.of F)).hom ≫ B.isoSpec.inv := by
      rw [← Spec.map_comp_assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
        Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; infer_instance
  have : Surjective s := by
    refine ⟨fun y => ?_⟩
    let l₀ : L := eL.inv (Classical.arbitrary (PrimeSpectrum K))
    exact ⟨l₀, Subsingleton.elim (s l₀) y⟩
  have hs_fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) s :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  -- Step 2: `IsSeparatedHom R'.toBase`.
  have hSep : IsSeparatedHom R'.toBase := by
    have hrep_diag : yoneda.relativelyRepresentable (pullback.diagonal R'.toBase) := by
      intro W φ
      let φ₁ : yoneda.obj W ⟶ R'.space := φ ≫ pullback.fst R'.toBase R'.toBase
      let φ₂ : yoneda.obj W ⟶ R'.space := φ ≫ pullback.snd R'.toBase R'.toBase
      obtain ⟨Z₀, snd₀, fst₀, hsq_abs⟩ :=
        (representableDiagonal_iff_diag.1 R'.isAlgebraicSpace.representableDiagonal)
          (prod.lift φ₁ φ₂)
      refine ⟨Z₀, snd₀, fst₀, ?_⟩
      have hw : fst₀ ≫ pullback.diagonal R'.toBase = yoneda.map snd₀ ≫ φ := by
        apply pullback.hom_ext
        · have := congrArg (· ≫ prod.fst) hsq_abs.w
          simpa [φ₁] using this
        · have := congrArg (· ≫ prod.snd) hsq_abs.w
          simpa [φ₂] using this
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
      · intro c
        refine hsq_abs.lift c.fst c.snd ?_
        apply prod.hom_ext
        · have := congrArg (· ≫ pullback.fst R'.toBase R'.toBase) c.condition
          simpa [φ₁] using this
        · have := congrArg (· ≫ pullback.snd R'.toBase R'.toBase) c.condition
          simpa [φ₂] using this
      · intro c; exact hsq_abs.lift_fst _ _ _
      · intro c; exact hsq_abs.lift_snd _ _ _
      · intro c m hm₁ hm₂
        exact hsq_abs.hom_ext
          (hm₁.trans (hsq_abs.lift_fst _ _ _).symm)
          (hm₂.trans (hsq_abs.lift_snd _ _ _).symm)
    refine ⟨hrep_diag, fun W Z φ p₁ j hpb => ?_⟩
    -- Descend `IsClosedImmersion j` along `s_W : W ×_B L ⟶ W`.
    let wB : W ⟶ B := yoneda.preimage (φ ≫ pullback.fst R'.toBase R'.toBase ≫ R'.toBase)
    have hwB_map : yoneda.map wB = φ ≫ pullback.fst R'.toBase R'.toBase ≫ R'.toBase :=
      yoneda.map_preimage _
    let WL : Scheme.{u} := pullback wB s
    let sW : WL ⟶ W := pullback.fst wB s
    let πL : WL ⟶ L := pullback.snd wB s
    have hsW_fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) sW :=
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    -- Base change `j : Z ⟶ W` along `sW : WL ⟶ W` is a pullback of `pullback.diagonal f`.
    let φ₁L : yoneda.obj WL ⟶ yoneda.obj T :=
      (hpb_T.lift (yoneda.map sW ≫ φ ≫ pullback.fst R'.toBase R'.toBase) (yoneda.map πL) (by
        rw [Category.assoc, Category.assoc, ← hwB_map, ← Functor.map_comp, ← Functor.map_comp,
          pullback.condition]))
    let φ₂L : yoneda.obj WL ⟶ yoneda.obj T :=
      (hpb_T.lift (yoneda.map sW ≫ φ ≫ pullback.snd R'.toBase R'.toBase) (yoneda.map πL) (by
        rw [Category.assoc, Category.assoc, ← pullback.condition, ← hwB_map, ← Functor.map_comp,
          ← Functor.map_comp, pullback.condition]))
    let ψ₁ : WL ⟶ T := yoneda.preimage φ₁L
    let ψ₂ : WL ⟶ T := yoneda.preimage φ₂L
    have hψ₁ : yoneda.map ψ₁ = φ₁L := yoneda.map_preimage _
    have hψ₂ : yoneda.map ψ₂ = φ₂L := yoneda.map_preimage _
    have hψ_cond : ψ₁ ≫ f = ψ₂ ≫ f := yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hψ₁, hψ₂, hpb_T.lift_snd, hpb_T.lift_snd])
    let ψ : WL ⟶ pullback f f := pullback.lift ψ₁ ψ₂ hψ_cond
    let ZL : Scheme.{u} := pullback j sW
    -- Show `IsPullback (pullback.fst j sW ≫ ...) (pullback.snd j sW) (pullback.diagonal f) ψ`.
    have hZL_pb : IsPullback
        (yoneda.preimage (hpb_T.lift (yoneda.map (pullback.fst j sW) ≫ p₁)
            (yoneda.map (pullback.snd j sW ≫ πL)) (by
              have hw1 : p₁ ≫ R'.toBase = yoneda.map j ≫ yoneda.map wB := by
                have := congrArg (· ≫ pullback.fst R'.toBase R'.toBase ≫ R'.toBase) hpb.w
                simpa [Category.assoc, hwB_map] using this
              rw [Category.assoc, hw1, ← Functor.map_comp_assoc, pullback.condition,
                Functor.map_comp_assoc, ← Functor.map_comp, pullback.condition,
                Functor.map_comp, ← Functor.map_comp_assoc])))
        (pullback.snd j sW) (pullback.diagonal f) ψ := by
      let qZ : ZL ⟶ T := yoneda.preimage (hpb_T.lift (yoneda.map (pullback.fst j sW) ≫ p₁)
        (yoneda.map (pullback.snd j sW ≫ πL)) (by
          have hw1 : p₁ ≫ R'.toBase = yoneda.map j ≫ yoneda.map wB := by
            have := congrArg (· ≫ pullback.fst R'.toBase R'.toBase ≫ R'.toBase) hpb.w
            simpa [Category.assoc, hwB_map] using this
          rw [Category.assoc, hw1, ← Functor.map_comp_assoc, pullback.condition,
            Functor.map_comp_assoc, ← Functor.map_comp, pullback.condition,
            Functor.map_comp, ← Functor.map_comp_assoc]))
      have hqZ : yoneda.map qZ = hpb_T.lift (yoneda.map (pullback.fst j sW) ≫ p₁)
          (yoneda.map (pullback.snd j sW ≫ πL)) _ := yoneda.map_preimage _
      have hw_sq : qZ ≫ pullback.diagonal f = pullback.snd j sW ≫ ψ := by
        apply pullback.hom_ext
        · apply yoneda.map_injective
          apply hpb_T.hom_ext
          · simp only [Functor.map_comp, Category.assoc, pullback.diagonal_fst, Category.comp_id,
              ψ, pullback.lift_fst, hψ₁, φ₁L, hqZ, hpb_T.lift_fst]
            have := congrArg (· ≫ pullback.fst R'.toBase R'.toBase) hpb.w
            simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id] at this
            rw [this, ← Functor.map_comp_assoc, pullback.condition, Functor.map_comp_assoc]
          · simp only [Functor.map_comp, Category.assoc, pullback.diagonal_fst, Category.comp_id,
              ψ, pullback.lift_fst, hψ₁, φ₁L, hqZ, hpb_T.lift_snd]
        · apply yoneda.map_injective
          apply hpb_T.hom_ext
          · simp only [Functor.map_comp, Category.assoc, pullback.diagonal_snd, Category.comp_id,
              ψ, pullback.lift_snd, hψ₂, φ₂L, hqZ, hpb_T.lift_fst]
            have := congrArg (· ≫ pullback.snd R'.toBase R'.toBase) hpb.w
            simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id] at this
            rw [this, ← Functor.map_comp_assoc, pullback.condition, Functor.map_comp_assoc]
          · simp only [Functor.map_comp, Category.assoc, pullback.diagonal_snd, Category.comp_id,
              ψ, pullback.lift_snd, hψ₂, φ₂L, hqZ, hpb_T.lift_snd]
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw_sq ?_ ?_ ?_ ?_)
      · intro c
        have hc1 : yoneda.map c.fst ≫ toR' =
            yoneda.map (c.snd ≫ sW) ≫ φ ≫ pullback.fst R'.toBase R'.toBase := by
          have := congrArg (fun k : c.pt ⟶ pullback f f => yoneda.map (k ≫ pullback.fst f f) ≫ toR')
            c.condition
          simpa [Functor.map_comp, Category.assoc, ψ, hψ₁, φ₁L, hpb_T.lift_fst] using this
        have hc2 : yoneda.map c.fst ≫ toR' =
            yoneda.map (c.snd ≫ sW) ≫ φ ≫ pullback.snd R'.toBase R'.toBase := by
          have := congrArg (fun k : c.pt ⟶ pullback f f => yoneda.map (k ≫ pullback.snd f f) ≫ toR')
            c.condition
          simpa [Functor.map_comp, Category.assoc, ψ, hψ₂, φ₂L, hpb_T.lift_fst] using this
        have hc_diag : (yoneda.map c.fst ≫ toR') ≫ pullback.diagonal R'.toBase =
            yoneda.map (c.snd ≫ sW) ≫ φ := by
          apply pullback.hom_ext <;> simpa [Category.assoc]
        let uZ : c.pt ⟶ Z := yoneda.preimage (hpb.lift (yoneda.map c.fst ≫ toR')
          (yoneda.map (c.snd ≫ sW)) hc_diag)
        have huZ : yoneda.map uZ = hpb.lift (yoneda.map c.fst ≫ toR')
            (yoneda.map (c.snd ≫ sW)) hc_diag := yoneda.map_preimage _
        have huZ_j : uZ ≫ j = c.snd ≫ sW := yoneda.map_injective (by
          rw [Functor.map_comp, huZ, hpb.lift_snd])
        exact pullback.lift uZ c.snd huZ_j
      · intro c
        apply yoneda.map_injective
        apply hpb_T.hom_ext
        · simp only [Functor.map_comp, Category.assoc, hqZ, hpb_T.lift_fst]
          rw [← Functor.map_comp_assoc, pullback.lift_fst, yoneda.map_preimage, hpb.lift_fst]
        · rw [Functor.map_comp, Category.assoc, hqZ, hpb_T.lift_snd, ← Functor.map_comp,
            pullback.lift_snd_assoc]
          have := congrArg (fun k : c.pt ⟶ pullback f f => yoneda.map (k ≫ pullback.fst f f ≫ f))
            c.condition
          simpa [Functor.map_comp, Category.assoc, ψ, hψ₁, φ₁L, hpb_T.lift_snd] using this.symm
      · intro c; exact pullback.lift_snd _ _ _
      · intro c m hm₁ hm₂
        apply pullback.hom_ext
        · apply yoneda.map_injective
          apply hpb.hom_ext
          · rw [pullback.lift_fst, yoneda.map_preimage, hpb.lift_fst,
              ← hm₁, Functor.map_comp, Functor.map_comp, Category.assoc, hqZ,
              Category.assoc, hpb_T.lift_fst]
          · rw [pullback.lift_fst, yoneda.map_preimage, hpb.lift_snd,
              ← hm₂, ← Functor.map_comp, Category.assoc, pullback.condition, Category.assoc]
        · rw [pullback.lift_snd]; exact hm₂
    have : IsClosedImmersion (pullback.diagonal f) := inferInstance
    have hCI_snd : IsClosedImmersion (pullback.snd j sW) :=
      MorphismProperty.of_isPullback hZL_pb (inferInstance : IsClosedImmersion (pullback.diagonal f))
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsClosedImmersion.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hsW_fpqc hCI_snd
  -- Step 3: `HoldsViaSome @IsFinite R'.toBase`.
  have hFin : HoldsViaSome @IsFinite R'.toBase := by
    obtain ⟨U, a, ha⟩ := R'.isAlgebraicSpace.exists_etaleAtlas
    -- Every affine open `V_i ⟶ U` in the affine cover of `U` is finite over `B`.
    let V (i : U.affineCover.I₀) : Scheme.{u} := U.affineCover.X i
    let ι (i : U.affineCover.I₀) : V i ⟶ U := U.affineCover.f i
    let aV (i : U.affineCover.I₀) : yoneda.obj (V i) ⟶ R'.space := yoneda.map (ι i) ≫ a
    have haV_et : ∀ i, MorphismProperty.presheaf @Etale (aV i) := fun i => by
      have : IsOpenImmersion (ι i) := inferInstance
      have : Etale (ι i) := inferInstance
      let P : MorphismProperty Scheme.{u} := @Etale.{u}
      have : P.IsStableUnderComposition :=
        ⟨fun f g hf hg => by have : Etale f := hf; have : Etale g := hg; exact inferInstanceAs (Etale (f ≫ g))⟩
      exact (MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := P)).comp_mem
        _ _ (MorphismProperty.relative_map (P := P) (F := yoneda) ‹Etale (ι i)›) ha.etale
    let gV (i : U.affineCover.I₀) : V i ⟶ B := yoneda.preimage (aV i ≫ R'.toBase)
    have hgV_map : ∀ i, yoneda.map (gV i) = aV i ≫ R'.toBase := fun i => yoneda.map_preimage _
    have hgV_fin : ∀ i, IsFinite (gV i) := fun i => by
      let VL : Scheme.{u} := pullback (gV i) s
      let πV : VL ⟶ V i := pullback.fst (gV i) s
      let πL : VL ⟶ L := pullback.snd (gV i) s
      -- Identify `VL` as the pullback of `aV i` along `toR' : h_T ⟶ R'.space`.
      let qT : VL ⟶ T := yoneda.preimage (hpb_T.lift (yoneda.map πV ≫ aV i) (yoneda.map πL) (by
        rw [Category.assoc, ← hgV_map i, ← Functor.map_comp, ← Functor.map_comp,
          pullback.condition]))
      have hqT : yoneda.map qT = hpb_T.lift (yoneda.map πV ≫ aV i) (yoneda.map πL) _ :=
        yoneda.map_preimage _
      have hqT_f : qT ≫ f = πL := yoneda.map_injective (by
        rw [Functor.map_comp, hqT, hpb_T.lift_snd])
      have hpb_VL : IsPullback (yoneda.map πV) (yoneda.map qT) (aV i) toR' := by
        have hw : yoneda.map πV ≫ aV i = yoneda.map qT ≫ toR' := by
          rw [hqT, hpb_T.lift_fst]
        refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
        · intro c
          have hcond : c.fst ≫ yoneda.map (gV i) = (c.snd ≫ yoneda.map f) ≫ yoneda.map s := by
            rw [hgV_map i, ← Category.assoc, c.condition, Category.assoc, hpb_T.w, Category.assoc]
          exact ((IsPullback.of_hasPullback (gV i) s).map yoneda).lift c.fst
            (c.snd ≫ yoneda.map f) hcond
        · intro c
          exact ((IsPullback.of_hasPullback (gV i) s).map yoneda).lift_fst _ _ _
        · intro c
          apply hpb_T.hom_ext
          · rw [Category.assoc, hqT, hpb_T.lift_fst, ← Category.assoc,
              ((IsPullback.of_hasPullback (gV i) s).map yoneda).lift_fst, c.condition]
          · rw [Category.assoc, hqT, hpb_T.lift_snd,
              ((IsPullback.of_hasPullback (gV i) s).map yoneda).lift_snd]
        · intro c m hm₁ hm₂
          apply ((IsPullback.of_hasPullback (gV i) s).map yoneda).hom_ext
          · rw [((IsPullback.of_hasPullback (gV i) s).map yoneda).lift_fst]; exact hm₁
          · rw [((IsPullback.of_hasPullback (gV i) s).map yoneda).lift_snd, ← hm₂, Category.assoc,
              ← Functor.map_comp, hqT_f]
      have : Etale qT := (haV_et i).property toR' (yoneda.map πV) qT hpb_VL
      have : IsAffine (V i) := inferInstance
      have : IsAffine VL := inferInstance
      -- `πL = qT ≫ f : VL ⟶ T ⟶ L ≅ Spec K` is finite by `module_finite_of_etale_of_finite_over_field`.
      have hπL_fin : IsFinite πL := by
        rw [← hqT_f]
        have hcomp_fin : IsFinite ((qT ≫ f) ≫ eL.hom) := by
          let _ : Algebra K Γ(T, ⊤) :=
            ((Scheme.ΓSpecIso K).inv ≫ (f ≫ eL.hom).appTop).hom.toAlgebra
          let _ : Algebra Γ(T, ⊤) Γ(VL, ⊤) := qT.appTop.hom.toAlgebra
          have hfin_T : Module.Finite K Γ(T, ⊤) := by
            have h1 : IsFinite (f ≫ eL.hom) := inferInstance
            have h2 : IsFinite (Spec.map (f ≫ eL.hom).appTop) := by
              have hnat : Spec.map (f ≫ eL.hom).appTop =
                  T.isoSpec.inv ≫ (f ≫ eL.hom) ≫ (Spec K).isoSpec.hom := by
                rw [← Scheme.isoSpec_hom_naturality (f ≫ eL.hom), Iso.inv_hom_id_assoc]
              rw [hnat]; infer_instance
            have h3 : ((Scheme.ΓSpecIso K).inv ≫ (f ≫ eL.hom).appTop).hom.Finite := by
              rw [← IsFinite.SpecMap_iff, Spec.map_comp]
              infer_instance
            exact h3
          have het_VL : Algebra.Etale Γ(T, ⊤) Γ(VL, ⊤) := by
            have h2 : Etale (Spec.map qT.appTop) := by
              have hnat : Spec.map qT.appTop = VL.isoSpec.inv ≫ qT ≫ T.isoSpec.hom := by
                rw [← Scheme.isoSpec_hom_naturality qT, Iso.inv_hom_id_assoc]
              rw [hnat]; infer_instance
            exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 h2
          have hfin_VL := module_finite_of_etale_of_finite_over_field (K := K) (A := Γ(T, ⊤))
            (B := Γ(VL, ⊤))
          have hspec_fin : IsFinite (Spec.map ((Scheme.ΓSpecIso K).inv ≫
              ((qT ≫ f) ≫ eL.hom).appTop)) := by
            rw [IsFinite.SpecMap_iff]
            have hring : ((Scheme.ΓSpecIso K).inv ≫ ((qT ≫ f) ≫ eL.hom).appTop).hom =
                qT.appTop.hom.comp ((Scheme.ΓSpecIso K).inv ≫ (f ≫ eL.hom).appTop).hom := by
              ext x; rfl
            rw [hring]
            exact hfin_VL
          have hfac : (qT ≫ f) ≫ eL.hom =
              VL.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso K).inv ≫
                ((qT ≫ f) ≫ eL.hom).appTop) ≫ Spec.map (Scheme.ΓSpecIso K).hom ≫
                (Spec K).isoSpec.inv := by
            rw [← Spec.map_comp_assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
              Scheme.isoSpec_hom_naturality]
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [hfac]; infer_instance
        have : qT ≫ f = ((qT ≫ f) ≫ eL.hom) ≫ eL.inv := by simp
        rw [this]; infer_instance
      exact MorphismProperty.of_pullback_snd_of_descendsAlong
        (P := @IsFinite.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        hs_fpqc hπL_fin
    -- `T` is finite (Artinian ring `Γ(T, ⊤)`).
    have hT_fin : Finite T := by
      let _ : Algebra K Γ(T, ⊤) :=
        ((Scheme.ΓSpecIso K).inv ≫ (f ≫ eL.hom).appTop).hom.toAlgebra
      have hfin_T : Module.Finite K Γ(T, ⊤) := by
        have h1 : IsFinite (f ≫ eL.hom) := inferInstance
        have h2 : IsFinite (Spec.map (f ≫ eL.hom).appTop) := by
          have hnat : Spec.map (f ≫ eL.hom).appTop =
              T.isoSpec.inv ≫ (f ≫ eL.hom) ≫ (Spec K).isoSpec.hom := by
            rw [← Scheme.isoSpec_hom_naturality (f ≫ eL.hom), Iso.inv_hom_id_assoc]
          rw [hnat]; infer_instance
        have h3 : ((Scheme.ΓSpecIso K).inv ≫ (f ≫ eL.hom).appTop).hom.Finite := by
          rw [← IsFinite.SpecMap_iff, Spec.map_comp]
          infer_instance
        exact h3
      have : IsArtinianRing Γ(T, ⊤) := isArtinian_of_tower K inferInstance
      exact Finite.of_equiv (PrimeSpectrum Γ(T, ⊤))
        (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso T.isoSpec)).symm.toEquiv
    -- For each `t : T`, pick an index `idx t : U.affineCover.I₀` covering `t`.
    have hcov_T : ∀ t : T, ∃ i : U.affineCover.I₀, t ∈ Set.range ((haV_et i).rep.snd toR') := by
      intro t
      obtain ⟨u, hu⟩ := (ha.surjective_snd toR').surj t
      let w : U := ha.relativelyRepresentable.fst' toR' u
      obtain ⟨i, v, hv⟩ := U.affineCover.exists_eq w
      let pbU := ha.relativelyRepresentable.isPullback' toR'
      obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback v u hv
      let φz : pullback (ι i) (ha.relativelyRepresentable.fst' toR') ⟶
          (haV_et i).rep.pullback toR' :=
        (haV_et i).rep.lift
          (yoneda.map (pullback.fst (ι i) (ha.relativelyRepresentable.fst' toR')))
          (pullback.snd (ι i) (ha.relativelyRepresentable.fst' toR') ≫
            ha.relativelyRepresentable.snd toR')
          (by
            rw [Functor.map_comp, Category.assoc, ← pbU.w, ← Category.assoc, ← Functor.map_comp,
              pullback.condition, Functor.map_comp, Category.assoc])
      refine ⟨i, φz z, ?_⟩
      rw [← Scheme.Hom.comp_apply, (haV_et i).rep.lift_snd, Scheme.Hom.comp_apply, hz2, hu]
    choose idx hidx using hcov_T
    let W : Scheme.{u} := ∐ fun t : T => V (idx t)
    have hZ : Presieve.IsSheaf Scheme.zariskiTopology R'.space :=
      Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
        Scheme.zariskiPrecoverage_le_fppfPrecoverage)
        ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 R'.isAlgebraicSpace.isSheaf)
    obtain ⟨aW, haW⟩ := exists_yoneda_sigma_desc hZ (fun t : T => aV (idx t))
    have haW_atlas : EtaleAtlas aW := by
      refine EtaleAtlas.of_sigma (R'.isAlgebraicSpace.representableDiagonal.relativelyRepresentable aW)
        haW (fun t => haV_et (idx t)) ?_
      intro Z g z
      let gB : Z ⟶ B := yoneda.preimage (g ≫ R'.toBase)
      have hgB : yoneda.map gB = g ≫ R'.toBase := yoneda.map_preimage _
      let ZL : Scheme.{u} := pullback gB s
      have : Surjective (pullback.fst gB s) := inferInstance
      obtain ⟨zL, hzL⟩ := (inferInstance : Surjective (pullback.fst gB s)).surj z
      let zT : ZL ⟶ T := yoneda.preimage (hpb_T.lift (yoneda.map (pullback.fst gB s) ≫ g)
        (yoneda.map (pullback.snd gB s)) (by
          rw [Category.assoc, ← hgB, ← Functor.map_comp, ← Functor.map_comp, pullback.condition]))
      have hzT : yoneda.map zT = hpb_T.lift (yoneda.map (pullback.fst gB s) ≫ g)
          (yoneda.map (pullback.snd gB s)) _ := yoneda.map_preimage _
      let t : T := zT zL
      obtain ⟨y, hy⟩ := hidx t
      obtain ⟨w, hw1, hw2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y zL hy
      let pRep := (haV_et (idx t)).rep
      let φw : pullback (pRep.snd toR') zT ⟶ pRep.pullback g :=
        pRep.lift
          (yoneda.map (pullback.fst _ zT ≫ pRep.fst' toR'))
          (pullback.snd _ zT ≫ pullback.fst gB s)
          (by
            have hw0 : yoneda.map (pRep.fst' toR') ≫ aV (idx t) =
                yoneda.map (pRep.snd toR') ≫ toR' := (pRep.isPullback' toR').w
            calc yoneda.map (pullback.fst (pRep.snd toR') zT ≫ pRep.fst' toR') ≫ aV (idx t)
                = yoneda.map (pullback.fst (pRep.snd toR') zT) ≫
                    (yoneda.map (pRep.fst' toR') ≫ aV (idx t)) := by
                  rw [Functor.map_comp, Category.assoc]
              _ = yoneda.map (pullback.fst (pRep.snd toR') zT ≫ pRep.snd toR') ≫ toR' := by
                  rw [hw0, Functor.map_comp, Category.assoc]
              _ = yoneda.map (pullback.snd (pRep.snd toR') zT) ≫ (yoneda.map zT ≫ toR') := by
                  rw [pullback.condition, Functor.map_comp, Category.assoc]
              _ = yoneda.map (pullback.snd (pRep.snd toR') zT ≫ pullback.fst gB s) ≫ g := by
                  rw [hzT, hpb_T.lift_fst, Functor.map_comp, Category.assoc])
      refine ⟨t, φw w, ?_⟩
      rw [← Scheme.Hom.comp_apply, pRep.lift_snd, Scheme.Hom.comp_apply, hw2, hzL]
    refine ⟨⟨W, aW, haW_atlas⟩, ?_⟩
    -- Prove `IsFinite (yoneda.preimage (aW ≫ R'.toBase))` from `Finite T` and `IsFinite (gV (idx t))`.
    let gW : W ⟶ B := yoneda.preimage (aW ≫ R'.toBase)
    have hgW_comp : ∀ t : T, Sigma.ι (fun t : T => V (idx t)) t ≫ gW = gV (idx t) := fun t =>
      yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, ← Category.assoc, haW, hgV_map])
    have : Finite T := hT_fin
    have : ∀ t : T, IsFinite (gV (idx t)) := fun t => hgV_fin (idx t)
    have hgW_eq : gW = Sigma.desc (fun t : T => gV (idx t)) := by
      ext t; rw [Sigma.ι_comp_desc, hgW_comp]
    rw [show yoneda.preimage (aW ≫ R'.toBase) = gW from rfl, hgW_eq]
    -- `∐ t, V (idx t) ≅ Spec (Π t, Γ(V (idx t), ⊤))` is finite over affine `B`.
    let R_fam : T → CommRingCat.{u} := fun t => Γ(V (idx t), ⊤)
    let eW1 : (∐ fun t : T => V (idx t)) ≅ ∐ fun t : T => Spec (R_fam t) :=
      Sigma.mapIso fun t => (V (idx t)).isoSpec
    let eW2 : (∐ fun t : T => Spec (R_fam t)) ≅ Spec (.of (∀ t : T, R_fam t)) :=
      asIso (sigmaSpec R_fam)
    let ψRing : Γ(B, ⊤) →+* (∀ t : T, R_fam t) :=
      RingHom.pi fun t => (gV (idx t)).appTop.hom
    have hψ_fin : ψRing.Finite := by
      let _ : Fintype T := Fintype.ofFinite T
      let _ : ∀ t : T, Algebra Γ(B, ⊤) (R_fam t) := fun t => (gV (idx t)).appTop.hom.toAlgebra
      have : ∀ t : T, Module.Finite Γ(B, ⊤) (R_fam t) := fun t => by
        have hspec : IsFinite (Spec.map (gV (idx t)).appTop) := by
          have hnat : Spec.map (gV (idx t)).appTop =
              (V (idx t)).isoSpec.inv ≫ gV (idx t) ≫ B.isoSpec.hom := by
            rw [← Scheme.isoSpec_hom_naturality (gV (idx t)), Iso.inv_hom_id_assoc]
          rw [hnat]; infer_instance
        exact (IsFinite.SpecMap_iff _).1 hspec
      have hfin_pi : Module.Finite Γ(B, ⊤) (∀ t : T, R_fam t) := inferInstance
      let _ : Algebra Γ(B, ⊤) (∀ t : T, R_fam t) := ψRing.toAlgebra
      exact hfin_pi
    have hspec_ψ : IsFinite (Spec.map (CommRingCat.ofHom ψRing)) :=
      (IsFinite.SpecMap_iff _).2 hψ_fin
    have hfac_desc : Sigma.desc (fun t : T => gV (idx t)) =
        eW1.hom ≫ eW2.hom ≫ Spec.map (CommRingCat.ofHom ψRing) ≫ B.isoSpec.inv := by
      ext t
      rw [Sigma.ι_comp_desc]
      symm
      have hstep1 : Sigma.ι (fun t : T => V (idx t)) t ≫ eW1.hom =
          (V (idx t)).isoSpec.hom ≫ Sigma.ι (fun t : T => Spec (R_fam t)) t := by
        simp [eW1]
      rw [← Category.assoc, hstep1, Category.assoc]
      dsimp only [eW2]
      rw [asIso_hom, ← Category.assoc (Sigma.ι (fun t : T => Spec (R_fam t)) t),
        ι_sigmaSpec R_fam t, ← Spec.map_comp_assoc]
      have hcomp : CommRingCat.ofHom ψRing ≫ CommRingCat.ofHom (Pi.evalRingHom _ t) =
          (gV (idx t)).appTop := by
        ext x; rfl
      rw [hcomp, ← Category.assoc, Scheme.isoSpec_hom_naturality (gV (idx t)),
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac_desc]; infer_instance
  -- Step 4: Apply `finite_scheme_of_separated_finite_presentation` over affine `B = Spec F`.
  obtain ⟨T', f', e', hf'_fin, he'⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
      R'.isAlgebraicSpace R'.toBase hSep hFin
  have hT'_ne : Nonempty T' := by
    let m : T ⟶ T' := yoneda.preimage (toR' ≫ e'.inv)
    exact hnonempty.elim fun t => ⟨m t⟩
  refine ⟨T', e', ?_, hT'_ne⟩
  rw [he', yoneda.preimage_map]
  exact hf'_fin

end HodgeAtoms.Stack
