module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_values
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- A derivation from a commutative ring `A` into a `B`-module extends along any formally smooth
ring homomorphism `f : A →+* B`. -/
theorem derivation_exists_extension_of_formallySmooth
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.FormallySmooth)
    {M : Type w} [AddCommGroup M] [Module B M]
    (δ : A →+ M) (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁) :
    ∃ D : Derivation ℤ B M, ∀ a : A, D (f a) = δ a := by
  let _ : Algebra A B := f.toAlgebra
  have _ : Algebra.FormallySmooth A B := hf
  let _ : Module Bᵐᵒᵖ M :=
    { smul := fun r m => r.unop • m
      one_smul := one_smul B
      mul_smul := fun x y m => by
        change (y.unop * x.unop) • m = x.unop • (y.unop • m)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r => smul_add r.unop
      add_smul := fun r s => add_smul r.unop s.unop
      zero_smul := zero_smul B }
  have _ : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  let φ : A →+* TrivSqZeroExt B M :=
    { toFun := fun a => TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (δ a)
      map_one' := by
        have h1 : δ 1 = 0 := by
          have h := hδ 1 1
          rw [mul_one, f.map_one, one_smul] at h
          exact left_eq_add.mp h
        apply TrivSqZeroExt.ext
        · simp [map_one]
        · simp [h1]
      map_mul' := fun a₁ a₂ => by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · rw [TrivSqZeroExt.snd_mul]
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_mul, hδ a₁ a₂]
          rfl
      map_zero' := by
        apply TrivSqZeroExt.ext <;> simp
      map_add' := fun a₁ a₂ => by
        apply TrivSqZeroExt.ext <;> simp [map_add] }
  let _ : Algebra A (TrivSqZeroExt B M) := φ.toAlgebra
  let π : TrivSqZeroExt B M →ₐ[A] B :=
    { toFun := TrivSqZeroExt.fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := TrivSqZeroExt.fst_mul
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := TrivSqZeroExt.fst_add
      commutes' := fun a => by
        change (TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (δ a)).fst = f a
        simp }
  let I : Ideal (TrivSqZeroExt B M) := RingHom.ker π.toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff]
    intro z hz
    refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun x y hx hy => Submodule.add_mem _ hx hy)
    have hxf : x.fst = 0 := hx
    have hyf : y.fst = 0 := hy
    show x * y ∈ (⊥ : Ideal (TrivSqZeroExt B M))
    rw [Submodule.mem_bot]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, hxf, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_mul, hxf, hyf, zero_smul]
      change 0 + (0 : B) • x.snd = 0
      rw [zero_smul, add_zero]
  have hπSurj : Function.Surjective π := fun b => ⟨TrivSqZeroExt.inl b, by simp [π]⟩
  let e : (TrivSqZeroExt B M ⧸ I) ≃ₐ[A] B :=
    Ideal.quotientKerAlgEquivOfSurjective hπSurj
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI2⟩ e.symm.toAlgHom
  have hπg : ∀ b : B, (g b).fst = b := by
    intro b
    have h1 := AlgHom.congr_fun hg b
    have h2 := congrArg e h1
    change π (g b) = e (e.symm b) at h2
    rw [e.apply_symm_apply] at h2
    exact h2
  let Dfun : B →+ M :=
    { toFun := fun b => (g b).snd
      map_zero' := by rw [map_zero, TrivSqZeroExt.snd_zero]
      map_add' := fun b₁ b₂ => by rw [map_add, TrivSqZeroExt.snd_add] }
  let D : Derivation ℤ B M :=
    Derivation.mk' Dfun.toIntLinearMap fun b₁ b₂ => by
      change (g (b₁ * b₂)).snd = b₁ • (g b₂).snd + b₂ • (g b₁).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hπg b₁, hπg b₂]
      rfl
  refine ⟨D, fun a => ?_⟩
  change (g (algebraMap A B a)).snd = δ a
  rw [g.commutes]
  change (TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (δ a)).snd = δ a
  simp

/-- The terminal object of the small étale site of an algebraic space `X`, given by `𝟙 X`. -/
def algSpaceEtaleTop (X : AlgSpace.{u}) :
    AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
  ⟨X, SpaceMap (𝟙 X), (isEtaleSpaceHom_iff (𝟙 X)).1 (iso_isEtaleSpaceHom (Iso.refl X))⟩

/-- Every object of the small étale site of an algebraic space `X` admits a morphism to
`algSpaceEtaleTop X`. -/
def algSpaceEtale_toTop (X : AlgSpace.{u})
    (T : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :
    T ⟶ algSpaceEtaleTop X :=
  let h := (algebraicSpace_etaleSite_comparison X).1 T
  let φ := h.choose
  let hφ := h.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose
  let h₂ := ((algebraicSpace_etaleSite_comparison X).2
    ⟨T.V, SpaceMap φ, (isEtaleSpaceHom_iff φ).1 hφ⟩ (algSpaceEtaleTop X)
    φ (𝟙 X) rfl rfl).2 φ (Category.comp_id φ)
  e.hom ≫ h₂.choose

/-- Morphisms into `algSpaceEtaleTop X` are unique. -/
theorem algSpaceEtale_toTop_unique (X : AlgSpace.{u})
    {T : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
    (f g : T ⟶ algSpaceEtaleTop X) : f = g := by
  obtain ⟨φ, hφ, e, _⟩ := (algebraicSpace_etaleSite_comparison X).1 T
  let A : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    ⟨T.V, SpaceMap φ, (isEtaleSpaceHom_iff φ).1 hφ⟩
  have hcomp := (algebraicSpace_etaleSite_comparison X).2 A (algSpaceEtaleTop X) φ (𝟙 X) rfl rfl
  have hf : (e.inv ≫ f).φ = φ := (Category.comp_id _).symm.trans (hcomp.1 (e.inv ≫ f))
  have hg : (e.inv ≫ g).φ = φ := (Category.comp_id _).symm.trans (hcomp.1 (e.inv ≫ g))
  have huniq := (hcomp.2 φ (Category.comp_id φ)).unique hf hg
  exact (Iso.cancel_iso_inv_left e f g).mp huniq

/-- For a morphism `g : X ⟶ Y` of algebraic spaces, the pullback of the terminal object of `Y_et`
has at most one section over any étale object `T` of `X_et`. -/
theorem algSpaceEtale_sectionPair_top_subsingleton {X Y : AlgSpace.{u}} (g : X ⟶ Y)
    (T : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :
    Subsingleton
      (((inducedEtaleRingedToposMorphism (SpaceMap g)
        (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)).geometric.L.obj
          ((presheafToSheaf (etaleTopology (ofAlgSpace Y).toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj (algSpaceEtaleTop Y)))).obj.obj (op T)) := by
  have hX := algebraicSpace_isDeligneMumford X
  have hY := algebraicSpace_isDeligneMumford Y
  obtain ⟨ι, _, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale (SpaceMap g) hY hX
  let e : ((inducedEtaleRingedToposMorphism (SpaceMap g) hY hX).geometric.L.obj
      ((presheafToSheaf (etaleTopology (ofAlgSpace Y).toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj (algSpaceEtaleTop Y)))).obj.obj (op T) ≃
      ((sectionPairFunctor (SpaceMap g) hY hX).obj (algSpaceEtaleTop Y)).obj.obj (op T) :=
    { toFun := (ι.hom.app (algSpaceEtaleTop Y)).hom.app (op T)
      invFun := (ι.inv.app (algSpaceEtaleTop Y)).hom.app (op T)
      left_inv := fun x =>
        congrArg (fun m => m.hom.app (op T) x) (ι.hom_inv_id_app (algSpaceEtaleTop Y))
      right_inv := fun x =>
        congrArg (fun m => m.hom.app (op T) x) (ι.inv_hom_id_app (algSpaceEtaleTop Y)) }
  refine ⟨fun a b => e.injective ?_⟩
  generalize e a = sp₁
  generalize e b = sp₂
  have hφ : sp₁.1 = sp₂.1 := by
    apply InducedCategory.hom_ext
    ext b x
    have h₁ := hom_eq Y.obj (T := b.unop)
      (((sp₁.2.hom ≫ sp₂.2.inv).as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
    exact h₁
  rcases sp₁ with ⟨φ₁, α₁⟩
  rcases sp₂ with ⟨φ₂, α₂⟩
  dsimp only at hφ
  subst hφ
  congr 1
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  ext x
  exact Discrete.hom_eq

/-- On the small étale site of an algebraic space whose terminal object `algSpaceEtaleTop U` is
affine, any `ℤ`-derivation on the global sections `O_U(U) → M(U)` extends uniquely to a compatible
family of derivations on all étale objects of `U_et`. -/
theorem algSpaceEtale_derivation_of_affine_top (U : AlgSpace.{u})
    (hUtop : IsAffineEtaleObject (algSpaceEtaleTop U))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor)))
    (D₀ : Derivation ℤ
      ((structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor).obj.obj (op (algSpaceEtaleTop U)))
      (M.val.obj (op (algSpaceEtaleTop U)))) :
    let O := structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor
    ∃ D : ∀ T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor,
        O.obj.obj (op T) →+ M.val.obj (op T),
      (∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
        (a b : O.obj.obj (op T)),
        D T (a * b) = a • D T b + b • D T a) ∧
      (∀ {T₁ T₂ : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
        (f : T₁ ⟶ T₂) (a : O.obj.obj (op T₂)),
        D T₁ (O.obj.map f.op a) = M.val.map f.op (D T₂ a)) ∧
      (∀ a : O.obj.obj (op (algSpaceEtaleTop U)), D (algSpaceEtaleTop U) a = D₀ a) := by
  intro O
  have hU := algebraicSpace_isDeligneMumford U
  let topU := algSpaceEtaleTop U
  let J := etaleTopology (ofAlgSpace U).toSchPseudofunctor
  -- Step 1: On every affine étale object `T`, extend `D₀` along the étale map `toTop T : T ⟶ topU`.
  have hAffEx : ∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor),
      IsAffineEtaleObject T →
      ∃ E : Derivation ℤ (O.obj.obj (op T)) (M.val.obj (op T)),
        ∀ a : O.obj.obj (op topU),
          E (O.obj.map (algSpaceEtale_toTop U T).op a) =
            M.val.map (algSpaceEtale_toTop U T).op (D₀ a) := fun T hT =>
    derivation_exists_extension_of_etale
      (O.obj.map (algSpaceEtale_toTop U T).op).hom
      (EtaleDiffLF.structureSheafCommRing_map_etale (ofAlgSpace U) hU hUtop hT
        (algSpaceEtale_toTop U T))
      (AddMonoidHom.mk' (fun m : M.val.obj (op topU) =>
        (M.val.map (algSpaceEtale_toTop U T).op m : M.val.obj (op T)))
        fun x y => map_add _ x y)
      (fun a m => M.val.map_smul (algSpaceEtale_toTop U T).op a m) D₀
  let affDer (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (hT : IsAffineEtaleObject T) :
      Derivation ℤ (O.obj.obj (op T)) (M.val.obj (op T)) :=
    (hAffEx T hT).choose
  have hAffBase (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (hT : IsAffineEtaleObject T) (a : O.obj.obj (op topU)) :
      affDer T hT (O.obj.map (algSpaceEtale_toTop U T).op a) =
        M.val.map (algSpaceEtale_toTop U T).op (D₀ a) :=
    (hAffEx T hT).choose_spec a
  -- Step 2: Naturality on affine étale objects.
  have hAffNat : ∀ {T₁ T₂ : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
      (h₁ : IsAffineEtaleObject T₁) (h₂ : IsAffineEtaleObject T₂)
      (f : T₁ ⟶ T₂) (x : O.obj.obj (op T₂)),
      affDer T₁ h₁ (O.obj.map f.op x) = M.val.map f.op (affDer T₂ h₂ x) := by
    intro T₁ T₂ h₁ h₂ f x
    let k₁ := algSpaceEtale_toTop U T₁
    let k₂ := algSpaceEtale_toTop U T₂
    have hfk : f ≫ k₂ = k₁ := algSpaceEtale_toTop_unique U (f ≫ k₂) k₁
    have hOcomp : O.obj.map k₁.op = O.obj.map k₂.op ≫ O.obj.map f.op := by
      rw [← O.obj.map_comp, ← op_comp, hfk]
    have hMcomp : ∀ m : M.val.obj (op topU),
        M.val.map f.op (M.val.map k₂.op m) = M.val.map k₁.op m := by
      intro m
      rw [← hfk, op_comp, M.val.map_comp]
      rfl
    let _ : Algebra (O.obj.obj (op topU)) (O.obj.obj (op T₂)) := (O.obj.map k₂.op).hom.toAlgebra
    have _ : Algebra.FormallyEtale (O.obj.obj (op topU)) (O.obj.obj (op T₂)) :=
      RingHom.formallyEtale_algebraMap.mp
        (EtaleDiffLF.structureSheafCommRing_map_etale (ofAlgSpace U) hU hUtop h₂ k₂).formallyEtale
    let _ : Module (O.obj.obj (op T₂)) (M.val.obj (op T₁)) :=
      Module.compHom (M.val.obj (op T₁)) (O.obj.map f.op).hom
    let _ : Module (O.obj.obj (op topU)) (M.val.obj (op T₁)) :=
      Module.compHom (M.val.obj (op T₁)) (O.obj.map k₁.op).hom
    have _ : IsScalarTower (O.obj.obj (op topU)) (O.obj.obj (op T₂)) (M.val.obj (op T₁)) :=
      IsScalarTower.of_algebraMap_smul fun a m => by
        change (O.obj.map f.op (O.obj.map k₂.op a)) • m = (O.obj.map k₁.op a) • m
        rw [hOcomp]
        rfl
    have _ : IsScalarTower ℤ (O.obj.obj (op topU)) (O.obj.obj (op T₂)) :=
      IsScalarTower.of_algebraMap_eq fun n => by
        change (n : O.obj.obj (op T₂)) = (O.obj.map k₂.op).hom (n : O.obj.obj (op topU))
        rw [map_intCast]
    have _ : IsScalarTower ℤ (O.obj.obj (op T₂)) (M.val.obj (op T₁)) :=
      IsScalarTower.of_algebraMap_smul fun n m => by
        change (O.obj.map f.op (n : O.obj.obj (op T₂))) • m = n • m
        rw [map_intCast, Int.cast_smul_eq_zsmul]
    let D₁ : Derivation ℤ (O.obj.obj (op T₂)) (M.val.obj (op T₁)) :=
      Derivation.mk'
        (AddMonoidHom.mk' (fun z => affDer T₁ h₁ (O.obj.map f.op z)) fun a b => by
          rw [map_add, map_add]).toIntLinearMap
        fun a b => by
          change affDer T₁ h₁ (O.obj.map f.op (a * b)) =
            (O.obj.map f.op a) • affDer T₁ h₁ (O.obj.map f.op b) +
            (O.obj.map f.op b) • affDer T₁ h₁ (O.obj.map f.op a)
          rw [map_mul, (affDer T₁ h₁).leibniz]
    let D₂ : Derivation ℤ (O.obj.obj (op T₂)) (M.val.obj (op T₁)) :=
      Derivation.mk'
        (AddMonoidHom.mk' (fun z => (M.val.map f.op (affDer T₂ h₂ z) : M.val.obj (op T₁)))
          fun a b => by rw [map_add, map_add]).toIntLinearMap
        fun a b => by
          change M.val.map f.op (affDer T₂ h₂ (a * b)) =
            (O.obj.map f.op a) • M.val.map f.op (affDer T₂ h₂ b) +
            (O.obj.map f.op b) • M.val.map f.op (affDer T₂ h₂ a)
          rw [(affDer T₂ h₂).leibniz, map_add, M.val.map_smul, M.val.map_smul]
          rfl
    have heq : D₁ = D₂ :=
      EtaleDiffLF.derivation_ext_of_formallyEtale
        (R := ℤ) (A := O.obj.obj (op topU)) (C := O.obj.obj (op T₂)) fun a => by
        change affDer T₁ h₁ (O.obj.map f.op (O.obj.map k₂.op a)) =
          M.val.map f.op (affDer T₂ h₂ (O.obj.map k₂.op a))
        have h1 : O.obj.map f.op (O.obj.map k₂.op a) = O.obj.map k₁.op a := by
          rw [hOcomp]; rfl
        rw [h1, hAffBase T₁ h₁ a, hAffBase T₂ h₂ a, hMcomp (D₀ a)]
    exact congrFun (congrArg DFunLike.coe heq) x
  -- Step 3: Glue from affine étale objects to all objects of `U_et`.
  let Ftype : (AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
    M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}
  have hFsheaf : Presieve.IsSheaf J Ftype :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J M.val.presheaf
        (forget AddCommGrpCat.{u + 1})).mp M.isSheaf)
  have hSep : ∀ {T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
      (x y : M.val.obj (op T)),
      (∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
        (_hW : IsAffineEtaleObject W) (g : W ⟶ T),
        M.val.map g.op x = M.val.map g.op y) → x = y := by
    intro T x y hxy
    have hcov := affineEtale_coversByProperty (ofAlgSpace U).toSchPseudofunctor T
    exact (hFsheaf.isSheafFor
      (fun W' (_ : W' ⟶ T) => IsAffineEtaleObject W') hcov).isSeparatedFor.ext
      fun W g hW => hxy W hW g
  have hGlue : ∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (a : O.obj.obj (op T)),
      ∃! d : M.val.obj (op T),
        ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
          (hW : IsAffineEtaleObject W) (g : W ⟶ T),
          M.val.map g.op d = affDer W hW (O.obj.map g.op a) := by
    intro T a
    let S := Sieve.generate (fun W' (_ : W' ⟶ T) => IsAffineEtaleObject W')
    have hS : S ∈ J T := affineEtale_coversByProperty (ofAlgSpace U).toSchPseudofunctor T
    let fam : Presieve.FamilyOfElements Ftype S.arrows := fun Z h hh =>
      let W' := hh.choose
      let u := hh.choose_spec.choose
      let k := hh.choose_spec.choose_spec.choose
      let hW' := hh.choose_spec.choose_spec.choose_spec.1
      M.val.map u.op (affDer W' hW' (O.obj.map k.op a))
    have hfam_eq : ∀ {Z : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
        (h : Z ⟶ T) (hh : S.arrows h)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
        (hW' : IsAffineEtaleObject W') (u : Z ⟶ W') (k : W' ⟶ T),
        u ≫ k = h → fam h hh = M.val.map u.op (affDer W' hW' (O.obj.map k.op a)) := by
      intro Z h hh W' hW' u k huk
      apply hSep
      intro Z₀ hZ₀ m
      let W₁ := hh.choose
      let u₁ := hh.choose_spec.choose
      let k₁ := hh.choose_spec.choose_spec.choose
      let hW₁ := hh.choose_spec.choose_spec.choose_spec.1
      have hu₁k₁ : u₁ ≫ k₁ = h := hh.choose_spec.choose_spec.choose_spec.2
      have hL : M.val.map m.op (fam h hh) = affDer Z₀ hZ₀ (O.obj.map (m ≫ h).op a) := by
        change M.val.map m.op (M.val.map u₁.op (affDer W₁ hW₁ (O.obj.map k₁.op a))) = _
        have hcomp1 : M.val.map m.op (M.val.map u₁.op (affDer W₁ hW₁ (O.obj.map k₁.op a))) =
            M.val.map (m ≫ u₁).op (affDer W₁ hW₁ (O.obj.map k₁.op a)) := by
          rw [op_comp, M.val.map_comp]; rfl
        rw [hcomp1, ← hAffNat hZ₀ hW₁ (m ≫ u₁)]
        congr 1
        change (O.obj.map k₁.op ≫ O.obj.map (m ≫ u₁).op) a = _
        rw [← O.obj.map_comp, ← op_comp, Category.assoc, hu₁k₁]
      have hR : M.val.map m.op (M.val.map u.op (affDer W' hW' (O.obj.map k.op a))) =
          affDer Z₀ hZ₀ (O.obj.map (m ≫ h).op a) := by
        have hcomp2 : M.val.map m.op (M.val.map u.op (affDer W' hW' (O.obj.map k.op a))) =
            M.val.map (m ≫ u).op (affDer W' hW' (O.obj.map k.op a)) := by
          rw [op_comp, M.val.map_comp]; rfl
        rw [hcomp2, ← hAffNat hZ₀ hW' (m ≫ u)]
        congr 1
        change (O.obj.map k.op ≫ O.obj.map (m ≫ u).op) a = _
        rw [← O.obj.map_comp, ← op_comp, Category.assoc, huk]
      exact hL.trans hR.symm
    have hcompat : fam.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Z₁ Z₂ h₁ g hh₁
      have hh₂ : S.arrows (g ≫ h₁) := S.downward_closed hh₁ g
      obtain ⟨W', u, k, hW', huk⟩ :=
        show ∃ (W' : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
          (u : Z₁ ⟶ W') (k : W' ⟶ T), IsAffineEtaleObject W' ∧ u ≫ k = h₁ from hh₁
      rw [hfam_eq h₁ hh₁ W' hW' u k huk,
        hfam_eq (g ≫ h₁) hh₂ W' hW' (g ≫ u) k (by rw [Category.assoc, huk])]
      symm
      change M.val.map g.op (M.val.map u.op (affDer W' hW' (O.obj.map k.op a))) = _
      rw [op_comp, M.val.map_comp]; rfl
    have hS' : Sieve.generate S.arrows ∈ J T := by
      simpa [Sieve.generate_sieve] using hS
    obtain ⟨d, hd, _⟩ := hFsheaf.isSheafFor S.arrows hS' fam hcompat
    refine ⟨d, fun W hW g => ?_, fun d' hd' => hSep d' d fun W hW g => ?_⟩
    · have hgS : S.arrows g := ⟨W, 𝟙 W, g, hW, Category.id_comp g⟩
      have h1 := hd g hgS
      rw [hfam_eq g hgS W hW (𝟙 W) g (Category.id_comp g)] at h1
      change M.val.map g.op d = _ at h1
      simpa using h1
    · rw [hd' W hW g]
      have hgS : S.arrows g := ⟨W, 𝟙 W, g, hW, Category.id_comp g⟩
      have h1 := hd g hgS
      rw [hfam_eq g hgS W hW (𝟙 W) g (Category.id_comp g)] at h1
      change M.val.map g.op d = _ at h1
      simpa using h1.symm
  let Dfun (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (a : O.obj.obj (op T)) : M.val.obj (op T) :=
    (hGlue T a).choose
  have hDspec (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (a : O.obj.obj (op T)) (W : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (hW : IsAffineEtaleObject W) (g : W ⟶ T) :
      M.val.map g.op (Dfun T a) = affDer W hW (O.obj.map g.op a) :=
    (hGlue T a).choose_spec.1 W hW g
  let D (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor) :
      O.obj.obj (op T) →+ M.val.obj (op T) :=
    { toFun := Dfun T
      map_zero' := hSep _ _ fun W hW g => by
        rw [hDspec T 0 W hW g, map_zero, map_zero, map_zero]
        rfl
      map_add' := fun a b => hSep _ _ fun W hW g => by
        rw [hDspec T (a + b) W hW g, map_add, map_add, map_add,
          hDspec T a W hW g, hDspec T b W hW g]
        rfl }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro T a b
    refine hSep _ _ fun W hW g => ?_
    change M.val.map g.op (Dfun T (a * b)) = M.val.map g.op (a • Dfun T b + b • Dfun T a)
    rw [hDspec T (a * b) W hW g, map_mul, (affDer W hW).leibniz,
      map_add, M.val.map_smul, M.val.map_smul, hDspec T b W hW g, hDspec T a W hW g]
    rfl
  · intro T₁ T₂ f a
    refine hSep _ _ fun W hW g => ?_
    change M.val.map g.op (Dfun T₁ (O.obj.map f.op a)) = M.val.map g.op (M.val.map f.op (Dfun T₂ a))
    rw [hDspec T₁ _ W hW g]
    have hM : M.val.map g.op (M.val.map f.op (Dfun T₂ a)) = M.val.map (g ≫ f).op (Dfun T₂ a) := by
      rw [op_comp, M.val.map_comp]; rfl
    have hO : O.obj.map g.op (O.obj.map f.op a) = O.obj.map (g ≫ f).op a := by
      rw [op_comp, O.obj.map_comp]; rfl
    rw [hM, hO, hDspec T₂ a W hW (g ≫ f)]
  · intro a
    have h1 := hDspec topU a topU hUtop (𝟙 topU)
    have hid : algSpaceEtale_toTop U topU = 𝟙 topU :=
      algSpaceEtale_toTop_unique U (algSpaceEtale_toTop U topU) (𝟙 topU)
    have h2 := hAffBase topU hUtop a
    rw [hid] at h2
    have hM1 : M.val.map (𝟙 topU).op (Dfun topU a) = Dfun topU a := by
      rw [op_id, M.val.map_id]; rfl
    have hM2 : M.val.map (𝟙 topU).op (D₀ a) = D₀ a := by
      rw [op_id, M.val.map_id]; rfl
    rw [hM1] at h1
    rw [hM2] at h2
    exact h1.trans h2

/-- For an affine scheme `S`, the terminal object `algSpaceEtaleTop (AlgSpace.ofScheme.obj S)` is
an affine étale object. -/
theorem algSpaceEtaleTop_isAffine (S : Scheme.{u}) [IsAffine S] :
    IsAffineEtaleObject (algSpaceEtaleTop (AlgSpace.ofScheme.obj S)) :=
  (isAffineEtaleObject_iff (algSpaceEtaleTop (AlgSpace.ofScheme.obj S))).2
    ⟨S, inferInstance, ⟨Iso.refl (AlgSpace.ofScheme.obj S)⟩⟩

/-- Global sections `Γ(S, ⊤)` of a scheme `S` are isomorphic to sections of the small-étale
structure sheaf of `AlgSpace.ofScheme.obj S` at its terminal object. -/
def schemeTopEtaleRingEquiv (S : Scheme.{u}) :
    Γ(S, ⊤) ≃+*
      (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor).obj.obj
        (op (algSpaceEtaleTop (AlgSpace.ofScheme.obj S))) :=
  let _ : IsIso (toSheafify (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)
    (structurePresheaf (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)) :=
    isIso_toSheafify_structurePresheaf (ofAlgSpace (AlgSpace.ofScheme.obj S))
  let f := (toSheafify (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)
    (structurePresheaf (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)).app
      (op (algSpaceEtaleTop (AlgSpace.ofScheme.obj S)))
  (representedGlobalSectionsEvaluation S).symm.trans
    { toFun := f.hom
      invFun := (inv f).hom
      left_inv := fun x => ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
      right_inv := fun x => ConcreteCategory.congr_hom (IsIso.inv_hom_id f) x
      map_mul' := f.hom.map_mul
      map_add' := f.hom.map_add }

private theorem schemeTopEtaleRingEquiv_apply (S : Scheme.{u}) (b : Γ(S, ⊤)) :
    schemeTopEtaleRingEquiv S b =
      ((toSheafify (etaleTopology (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor)).app
          (op (algSpaceEtaleTop (AlgSpace.ofScheme.obj S)))).hom
        ((representedGlobalSectionsEvaluation S).symm b) := by
  rfl

/-- Helper extracting the first component of a section pair over free stack variables without
unfolding `sectionPairFunctor` at concrete spaces. -/
private theorem sectionPair_fst_eq_of_eq {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (sp : ((sectionPairFunctor g hX hY).obj V).obj.obj (op U))
    (φ : U.V ⟶ V.V)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace U.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      ((ofPresheafHom φ.hom).vcomp V.v) (U.v.vcomp g))
    (h : sp = (⟨φ, α⟩ : ((sectionPairFunctor g hX hY).obj V).obj.obj (op U))) :
    sp.1 = φ := by
  subst h
  rfl

/-- Helper applying `dmPulledDifferential_vanish` to an explicit section pair over free stack
variables without unfolding `sectionPairFunctor` at concrete spaces. -/
private theorem dmPulledDifferential_vanish_of_pair {X Y Z : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (p : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom X Y)
    (R : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a)
    (φ : V.V ⟶ R.V)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace V.V).toSchPseudofunctor) (G := Z.toSchPseudofunctor))
      ((ofPresheafHom φ.hom).vcomp R.v) (V.v.vcomp p))
    (s : globalFunctions R.V.obj) :
    dmPulledDifferential hZ hY hX p g V U a
      (((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op V)).hom
          (globalFunctionsMap φ.hom s)) = 0 :=
  dmPulledDifferential_vanish hZ hY hX p g R V U a ⟨φ, α⟩ s

private theorem ofPresheafHom_comp_id_eq {X Y : AlgSpace.{u}} (f : X ⟶ Y) :
    (SpaceMap f).vcomp (SpaceMap (𝟙 Y)) = (SpaceMap (𝟙 X)).vcomp (SpaceMap f) := by
  have h1 := ofPresheafHom_comp_algSpace (A := X) (B := Y) (C := Y) f.hom (InducedCategory.Hom.hom (𝟙 Y))
  have h2 := ofPresheafHom_comp_algSpace (A := X) (B := X) (C := Y) (InducedCategory.Hom.hom (𝟙 X)) f.hom
  rw [← h1, ← h2]
  exact congrArg ofPresheafHom ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)

/-- The 2-cell witnessing that `f : X ⟶ Y` defines a section pair between `algSpaceEtaleTop X`
and `algSpaceEtaleTop Y`. -/
private def algSpaceTopSectionPairIso {X Y : AlgSpace.{u}} (f : X ⟶ Y) :
    @Iso ((ofAlgSpace X).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace X).toSchPseudofunctor) (G := (ofAlgSpace Y).toSchPseudofunctor))
      ((SpaceMap f).vcomp (SpaceMap (𝟙 Y)))
      ((SpaceMap (𝟙 X)).vcomp (SpaceMap f)) :=
  @eqToIso ((ofAlgSpace X).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor)
    (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace X).toSchPseudofunctor) (G := (ofAlgSpace Y).toSchPseudofunctor))
    _ _ (ofPresheafHom_comp_id_eq f)

/-- Given a section pair `sp` of `V` over `Z`, there is a point `pt` of the inverse image of
`V` over `Z` whose ring-section pullback is `globalFunctionsMap sp.1.hom`. -/
private theorem dmPulledRing_of_sectionPair {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (sp : ((sectionPairFunctor g hX hX').obj V).obj.obj (op Z)) :
    ∃ pt : ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z),
      ∀ s : globalFunctions V.V.obj,
        cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hX hX').geometric
            (inducedEtaleRingedToposMorphism g hX hX').structureMap pt
            (((toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app (op V)).hom s) =
          ((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor)).app (op Z)).hom
              (globalFunctionsMap sp.1.hom s) := by
  obtain ⟨ι, hι, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hX hX'
  refine ⟨(ι.inv.app V).hom.app (op Z) sp, fun s => ?_⟩
  refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
  have hu := HodgeAtoms.Stack.EtaleDiffLF.inducedEtale_unit_comp_structureMap_public g hX hX'
  rw [Adjunction.homEquiv_unit]
  erw [hu, structureSheafRingMap_toSheafify_app]
  exact (hι V (sectionwiseValue g hX hX' V s) Z sp).trans
    (sectionwiseValue_hom_app_apply g hX hX' V s (op Z) sp)

/-- For any morphism `f : X ⟶ Y` of algebraic spaces, there is a point of the inverse image of
`algSpaceEtaleTop Y` over `algSpaceEtaleTop X` whose ring-section pullback is `globalFunctionsMap f.hom`. -/
private theorem exists_algSpaceTopPoint {X Y : AlgSpace.{u}} (f : X ⟶ Y) :
    let hX := algebraicSpace_isDeligneMumford X
    let hY := algebraicSpace_isDeligneMumford Y
    let g : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y) := SpaceMap f
    let r := inducedEtaleRingedToposMorphism g hY hX
    ∃ pt : (r.geometric.L.obj ((presheafToSheaf (etaleTopology (ofAlgSpace Y).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj (algSpaceEtaleTop Y)))).obj.obj (op (algSpaceEtaleTop X)),
      ∀ s : globalFunctions Y.obj,
        cotangentPulledBackRingSections r.geometric r.structureMap pt
          (((toSheafify (etaleTopology (ofAlgSpace Y).toSchPseudofunctor)
            (structurePresheaf (ofAlgSpace Y).toSchPseudofunctor)).app
              (op (algSpaceEtaleTop Y))).hom s) =
        ((toSheafify (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace X).toSchPseudofunctor)).app
            (op (algSpaceEtaleTop X))).hom (globalFunctionsMap f.hom s) := by
  intro hX hY g _
  exact dmPulledRing_of_sectionPair g hY hX (algSpaceEtaleTop Y) (algSpaceEtaleTop X)
    ⟨f, algSpaceTopSectionPairIso f⟩

/-- For a morphism `f : U ⟶ V` of schemes, there is a point of the inverse image of the terminal
étale object of `V` over the terminal étale object of `U` whose ring-section pullback agrees with
`f.appTop`. -/
theorem exists_schemeTopPoint {U V : Scheme.{u}} (f : U ⟶ V) :
    let Usp := AlgSpace.ofScheme.obj U
    let Vsp := AlgSpace.ofScheme.obj V
    let g : StackInGroupoids.Hom (ofAlgSpace Usp) (ofAlgSpace Vsp) := SpaceMap (AlgSpace.ofScheme.map f)
    let r := inducedEtaleRingedToposMorphism g
      (algebraicSpace_isDeligneMumford Vsp) (algebraicSpace_isDeligneMumford Usp)
    ∃ pt : (r.geometric.L.obj ((presheafToSheaf (etaleTopology (ofAlgSpace Vsp).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj (algSpaceEtaleTop Vsp)))).obj.obj
          (op (algSpaceEtaleTop Usp)),
      ∀ b : Γ(V, ⊤),
        cotangentPulledBackRingSections r.geometric r.structureMap pt
          (schemeTopEtaleRingEquiv V b) =
        schemeTopEtaleRingEquiv U (f.appTop.hom b) := by
  intro Usp Vsp g r
  obtain ⟨pt, hpt⟩ := exists_algSpaceTopPoint (AlgSpace.ofScheme.map f)
  refine ⟨pt, fun b => ?_⟩
  rw [schemeTopEtaleRingEquiv_apply V b, hpt ((representedGlobalSectionsEvaluation V).symm b),
    schemeTopEtaleRingEquiv_apply U]
  exact congrArg (((toSheafify (etaleTopology (ofAlgSpace Usp).toSchPseudofunctor)
    (structurePresheaf (ofAlgSpace Usp).toSchPseudofunctor)).app (op (algSpaceEtaleTop Usp))).hom)
    (representedGlobalSectionsEvaluation_transport V U f b)

/-- For a composite of scheme morphisms `ψ : U ⟶ V` and `χ : V ⟶ W`, the pullback along
`AlgSpace.ofScheme.map ψ ≫ AlgSpace.ofScheme.map χ` has a top point agreeing with
`(ψ ≫ χ).appTop`. -/
theorem exists_schemeTopPoint_comp {U V W : Scheme.{u}} (ψ : U ⟶ V) (χ : V ⟶ W) :
    let Usp := AlgSpace.ofScheme.obj U
    let Wsp := AlgSpace.ofScheme.obj W
    let m := AlgSpace.ofScheme.map ψ ≫ AlgSpace.ofScheme.map χ
    let g : StackInGroupoids.Hom (ofAlgSpace Usp) (ofAlgSpace Wsp) := SpaceMap m
    let r := inducedEtaleRingedToposMorphism g
      (algebraicSpace_isDeligneMumford Wsp) (algebraicSpace_isDeligneMumford Usp)
    ∃ pt : (r.geometric.L.obj ((presheafToSheaf (etaleTopology (ofAlgSpace Wsp).toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj (algSpaceEtaleTop Wsp)))).obj.obj
          (op (algSpaceEtaleTop Usp)),
      ∀ x : Γ(W, ⊤),
        cotangentPulledBackRingSections r.geometric r.structureMap pt
          (schemeTopEtaleRingEquiv W x) =
        schemeTopEtaleRingEquiv U (ψ.appTop.hom (χ.appTop.hom x)) := by
  intro Usp Wsp m g r
  obtain ⟨pt, hpt⟩ := exists_algSpaceTopPoint m
  refine ⟨pt, fun x => ?_⟩
  rw [schemeTopEtaleRingEquiv_apply W x, hpt ((representedGlobalSectionsEvaluation W).symm x),
    schemeTopEtaleRingEquiv_apply U]
  have hmh : m.hom = yoneda.map (ψ ≫ χ) := by
    change (AlgSpace.ofScheme.map ψ).hom ≫ (AlgSpace.ofScheme.map χ).hom = yoneda.map (ψ ≫ χ)
    rw [AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom, yoneda.map_comp]
    rfl
  have htr : globalFunctionsMap m.hom ((representedGlobalSectionsEvaluation W).symm x) =
      (representedGlobalSectionsEvaluation U).symm (ψ.appTop.hom (χ.appTop.hom x)) := by
    rw [hmh]
    have h1 := representedGlobalSectionsEvaluation_transport W U (ψ ≫ χ) x
    refine h1.trans ?_
    rw [Scheme.Hom.comp_appTop]
    rfl
  exact congrArg (((toSheafify (etaleTopology (ofAlgSpace Usp).toSchPseudofunctor)
    (structurePresheaf (ofAlgSpace Usp).toSchPseudofunctor)).app (op (algSpaceEtaleTop Usp))).hom)
    htr

/-- Pulled-back differentials at the terminal étale objects vanish on global functions pulled back
from the base scheme `W`. -/
theorem dmPulledDifferential_vanish_schemeTop {U V W : Scheme.{u}} (ψ : U ⟶ V) (χ : V ⟶ W) :
    let Usp := AlgSpace.ofScheme.obj U
    let Vsp := AlgSpace.ofScheme.obj V
    let Wsp := AlgSpace.ofScheme.obj W
    let ψm : StackInGroupoids.Hom (ofAlgSpace Usp) (ofAlgSpace Vsp) := SpaceMap (AlgSpace.ofScheme.map ψ)
    let χm : StackInGroupoids.Hom (ofAlgSpace Vsp) (ofAlgSpace Wsp) := SpaceMap (AlgSpace.ofScheme.map χ)
    let hU := algebraicSpace_isDeligneMumford Usp
    let hV := algebraicSpace_isDeligneMumford Vsp
    let hW := algebraicSpace_isDeligneMumford Wsp
    ∀ (pt : ((inducedEtaleRingedToposMorphism ψm hV hU).geometric.L.obj
        ((presheafToSheaf (etaleTopology (ofAlgSpace Vsp).toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj (algSpaceEtaleTop Vsp)))).obj.obj (op (algSpaceEtaleTop Usp)))
      (x : Γ(W, ⊤)),
      dmPulledDifferential hW hV hU χm ψm
        (algSpaceEtaleTop Vsp) (algSpaceEtaleTop Usp) pt
        (schemeTopEtaleRingEquiv V (χ.appTop.hom x)) = 0 := by
  intro Usp Vsp Wsp ψm χm hU hV hW pt x
  let χsp := AlgSpace.ofScheme.map χ
  have htr : (representedGlobalSectionsEvaluation V).symm (χ.appTop.hom x) =
      globalFunctionsMap χsp.hom ((representedGlobalSectionsEvaluation W).symm x) :=
    (representedGlobalSectionsEvaluation_transport W V χ x).symm.trans
      (congrArg (fun m : yoneda.obj V ⟶ yoneda.obj W =>
        globalFunctionsMap m ((representedGlobalSectionsEvaluation W).symm x))
        (AlgSpace.ofScheme_map_hom χ).symm)
  have hvan : schemeTopEtaleRingEquiv V (χ.appTop.hom x) =
      ((toSheafify (etaleTopology (ofAlgSpace Vsp).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace Vsp).toSchPseudofunctor)).app (op (algSpaceEtaleTop Vsp))).hom
        (globalFunctionsMap χsp.hom ((representedGlobalSectionsEvaluation W).symm x)) :=
    (schemeTopEtaleRingEquiv_apply V (χ.appTop.hom x)).trans
      (congrArg (((toSheafify (etaleTopology (ofAlgSpace Vsp).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace Vsp).toSchPseudofunctor)).app (op (algSpaceEtaleTop Vsp))).hom) htr)
  rw [hvan]
  exact dmPulledDifferential_vanish_of_pair hW hV hU χm ψm
    (algSpaceEtaleTop Wsp) (algSpaceEtaleTop Vsp) (algSpaceEtaleTop Usp) pt
    χsp (algSpaceTopSectionPairIso χsp) ((representedGlobalSectionsEvaluation W).symm x)

end HodgeAtoms.Stack
