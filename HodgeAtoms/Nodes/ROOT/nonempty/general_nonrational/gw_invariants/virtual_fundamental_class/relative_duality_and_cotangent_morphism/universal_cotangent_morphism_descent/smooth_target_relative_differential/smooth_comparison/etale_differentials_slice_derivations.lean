module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.RingTheory.Etale.Kaehler
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public import Mathlib.RingTheory.RingHom.Etale

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.EtaleDiffLF

universe u

section AlgebraicDerivations

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
  [Algebra R A] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
  {M : Type*} [AddCommGroup M] [Module C M] [Module A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower A C M] [IsScalarTower R C M]

/-- An `R`-derivation `D : A → M` extends along a formally étale map `A → C`. -/
private def derivationExtendOfFormallyEtale [Algebra.FormallyEtale A C]
    (D : Derivation R A M) : Derivation R C M :=
  ((D.liftKaehlerDifferential.liftBaseChange C).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C).symm.toLinearMap).compDer
    (KaehlerDifferential.D R C)

private lemma derivationExtendOfFormallyEtale_algebraMap [Algebra.FormallyEtale A C]
    (D : Derivation R A M) (a : A) :
    derivationExtendOfFormallyEtale (C := C) D (algebraMap A C a) = D a := by
  change (D.liftKaehlerDifferential.liftBaseChange C)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C).symm
      (KaehlerDifferential.D R C (algebraMap A C a))) = D a
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [LinearMap.liftBaseChange_tmul]

omit [IsScalarTower R A M] in
/-- Two `R`-derivations `C → M` that agree on `A` are equal when `A → C` is formally étale. -/
lemma derivation_ext_of_formallyEtale [Algebra.FormallyEtale A C]
    {D₁ D₂ : Derivation R C M}
    (h : ∀ a : A, D₁ (algebraMap A C a) = D₂ (algebraMap A C a)) : D₁ = D₂ := by
  have hlin : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    apply (LinearMap.cancel_right
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C).surjective).mp
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro c ω
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction (p := fun ω _ =>
      ((D₁.liftKaehlerDifferential ∘ₗ ↑(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C)).restrictScalars A) (c ⊗ₜ[A] ω) =
      ((D₂.liftKaehlerDifferential ∘ₗ ↑(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C)).restrictScalars A) (c ⊗ₜ[A] ω))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, map_smul,
        KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
      exact congrArg (c • ·) (h a)
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    · intro a x _ hx
      rw [TensorProduct.tmul_smul, map_smul, map_smul, hx]
  ext c
  have := congrArg (fun f : Ω[C⁄R] →ₗ[C] M => f (KaehlerDifferential.D R C c)) hlin
  simpa using this

/-- Every `R`-derivation out of `C` vanishes on the image of any formally unramified `R`-algebra. -/
lemma derivation_comp_eq_zero_of_formallyUnramified
    {A' : Type*} [CommRing A'] [Algebra R A'] [Algebra.FormallyUnramified R A']
    (f : A' →ₐ[R] C) (D : Derivation R C M) (a' : A') :
    D (f a') = 0 := by
  let _ : Module A' M := Module.compHom M f.toRingHom
  have _ : IsScalarTower R A' M :=
    IsScalarTower.of_algebraMap_smul fun r m => by
      change (f (algebraMap R A' r)) • m = r • m
      rw [f.commutes, algebraMap_smul]
  let D' : Derivation R A' M :=
    { toFun := fun x => D (f x)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by simp [map_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show D (f (a * b)) = f a • D (f b) + f b • D (f a)
        rw [map_mul, D.leibniz] }
  have hsub : Subsingleton Ω[A'⁄R] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hz : KaehlerDifferential.D R A' a' = 0 := Subsingleton.elim _ _
  have h1 : D'.liftKaehlerDifferential (KaehlerDifferential.D R A' a') = D' a' :=
    Derivation.liftKaehlerDifferential_comp_D D' a'
  rw [hz, map_zero] at h1
  exact h1.symm

end AlgebraicDerivations

section ZariskiExtraction

/-- Given `hZar : isFiniteLocallyFree Y (schemeDifferentialPair p).1`, every point `y : Y`
has affine open neighborhoods `V ⊆ Y` and `U ⊆ B` with `V ≤ p ⁻¹ᵁ U` such that
`Ω[Γ(Y, V) ⁄ Γ(B, U)]` is free of finite rank over `Γ(Y, V)`. -/
theorem exists_affine_free_kaehler_of_zariski {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hZar : Scheme.Modules.isFiniteLocallyFree Y (schemeDifferentialPair p).1) (y : Y) :
    ∃ (U : B.Opens) (_ : IsAffineOpen U) (V : Y.Opens) (_ : IsAffineOpen V)
      (_ : y ∈ V) (eVU : V ≤ p ⁻¹ᵁ U) (n : ℕ),
      letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
      Nonempty (Ω[Γ(Y, V) ⁄ Γ(B, U)] ≃ₗ[Γ(Y, V)] (Fin n → Γ(Y, V))) := by
  obtain ⟨_, ⟨U, hUaff, rfl⟩, hyU, -⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open
    (Opens.mem_top (p y)) isOpen_univ
  have _ : ((schemeDifferentialPair p).1).IsLocallyFree := hZar.1
  have _ : ((schemeDifferentialPair p).1).IsFinitePresentation := hZar.2
  have _ : ((schemeDifferentialPair p).1).IsFiniteType := inferInstance
  obtain ⟨q, hqFree, hqFin⟩ :=
    SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType
      (R := Y.sheaf) (schemeDifferentialPair p).1
  have hqcov := q.coversTop (⊤ : Y.Opens)
  have hyCov : ∃ i : q.I, y ∈ q.X i := by
    rw [Opens.mem_grothendieckTopology] at hqcov
    obtain ⟨W, f, hf, hyW⟩ := hqcov y trivial
    obtain ⟨i, ⟨g⟩⟩ := hf
    exact ⟨i, g.le hyW⟩
  obtain ⟨i, hyq⟩ := hyCov
  have hyInter : y ∈ (q.X i ⊓ p ⁻¹ᵁ U : Y.Opens) := ⟨hyq, hyU⟩
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hyV, hVle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hyInter
    (q.X i ⊓ p ⁻¹ᵁ U).isOpen
  have hVq : V ≤ q.X i := le_trans hVle inf_le_left
  have eVU : V ≤ p ⁻¹ᵁ U := le_trans hVle inf_le_right
  have _ : Finite (q.generators i).I := (hqFin.isFiniteType i).finite
  let _ := Fintype.ofFinite (q.generators i).I
  let n := Fintype.card (q.generators i).I
  let eI : (q.generators i).I ≃ Fin n := Fintype.equivFin (q.generators i).I
  -- Step 1: sections of (schemeDifferentialPair p).1 over V are free of rank n over Γ(Y, V)
  have _ : IsIso (q.generators i).π := hqFree.isIso i
  let Vover : Over (q.X i) := Over.mk (homOfLE hVq)
  let eSec1 : ((schemeDifferentialPair p).1).val.obj (op V) ≅
      ModuleCat.of Γ(Y, V) (Fin n → Γ(Y, V)) :=
    ((SheafOfModules.evaluation (Y.ringCatSheaf.over (q.X i)) (op Vover)).mapIso
        (asIso (q.generators i).π).symm) ≪≫
      (TauCeti.SheafOfModules.evaluationFreeIso (R := Y.sheaf.over (q.X i))
        (q.generators i).I (op Vover)) ≪≫
      (LinearEquiv.funCongrLeft Γ(Y, V) Γ(Y, V) eI.symm).toModuleIso
  -- Step 2: sections of (schemeDifferentialPair p).1 over V are isomorphic to Ω[Γ(Y, V) / Γ(B, U)]
  let _ : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  have _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion hUaff.fromSpec := hUaff.isOpenImmersion_fromSpec
  have hcomm : hVaff.fromSpec ≫ p = Spec.map (p.appLE U V eVU) ≫ hUaff.fromSpec :=
    (hUaff.SpecMap_appLE_fromSpec p hVaff eVU).symm
  obtain ⟨ePull, -⟩ := schemeDifferentialPair_etaleComparison p (Spec.map (p.appLE U V eVU))
    hVaff.fromSpec hUaff.fromSpec hcomm
  let _ : (Spec Γ(Y, V)).Over (Spec Γ(B, U)) := ⟨Spec.map (p.appLE U V eVU)⟩
  obtain ⟨eSpec⟩ := schemeDifferentialPair_relativeDifferentials_specIso
    (R := Γ(B, U)) (Y := Spec Γ(Y, V))
  let eTilde : (Spec Γ(Y, V)).relativeDifferentials Γ(B, U) ≅
      AlgebraicGeometry.tilde (ModuleCat.of Γ(Y, V) Ω[Γ(Y, V) ⁄ Γ(B, U)]) :=
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso Γ(B, U) Γ(Y, V)
  let eRes : ((Scheme.Modules.pullback hVaff.fromSpec).obj (schemeDifferentialPair p).1) ≅
      (Scheme.Modules.restrictFunctor hVaff.fromSpec).obj (schemeDifferentialPair p).1 :=
    ((Scheme.Modules.restrictFunctorIsoPullback hVaff.fromSpec).app
      (schemeDifferentialPair p).1).symm
  let eAll : (Scheme.Modules.restrictFunctor hVaff.fromSpec).obj (schemeDifferentialPair p).1 ≅
      AlgebraicGeometry.tilde (ModuleCat.of Γ(Y, V) Ω[Γ(Y, V) ⁄ Γ(B, U)]) :=
    eRes.symm ≪≫ ePull ≪≫ eSpec ≪≫ eTilde
  let eAllΓ : moduleSpecΓFunctor.obj
        ((Scheme.Modules.restrictFunctor hVaff.fromSpec).obj (schemeDifferentialPair p).1) ≅
      ModuleCat.of Γ(Y, V) Ω[Γ(Y, V) ⁄ Γ(B, U)] :=
    moduleSpecΓFunctor.mapIso eAll ≪≫
      (tilde.isoTop (ModuleCat.of Γ(Y, V) Ω[Γ(Y, V) ⁄ Γ(B, U)])).symm
  let eTop1 : moduleSpecΓFunctor.obj
        ((Scheme.Modules.restrictFunctor hVaff.fromSpec).obj (schemeDifferentialPair p).1) ≅
      ((schemeDifferentialPair p).1).val.obj (op V) :=
    hVaff.restrictFromSpecCompModuleSpecΓFunctorIso.app (schemeDifferentialPair p).1
  exact ⟨U, hUaff, V, hVaff, hyV, eVU, n, ⟨(eAllΓ.symm ≪≫ eTop1 ≪≫ eSec1).toLinearEquiv⟩⟩

end ZariskiExtraction

section SliceDerivations

attribute [local instance] CategoryTheory.uliftCategory

/-- The structure presheaf of commutative rings on the small étale site `X_et` (the category
of algebraic-space étale objects, with the étale Grothendieck topology) satisfies the sheaf
condition. -/
lemma structurePresheaf_isSheaf_commRing (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    Presheaf.IsSheaf (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor) := by
  have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
    (forget RingCat)).1 (structurePresheaf_isSheaf X)
  exact (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor) (forget CommRingCat)).2 h1

/-- The canonical isomorphism between `structurePresheaf X` and `(structureSheafCommRing X).obj`. -/
private def structurePresheafIsoSheaf (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
  @asIso _ _ _ _
    (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor))
    (isIso_toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf_isSheaf_commRing X hX))

/-- For a morphism `f : W ⟶ V` in the small étale site `X_et` between affine objects of
`X_et`, the induced restriction ring homomorphism on the structure sheaf of commutative
rings is an étale ring homomorphism. -/
lemma structureSheafCommRing_map_etale (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hV : IsAffineEtaleObject V) (hW : IsAffineEtaleObject W) (f : W ⟶ V) :
    RingHom.Etale ((structureSheafCommRing X.toSchPseudofunctor).obj.map f.op).hom := by
  obtain ⟨A, hA, ⟨eV⟩⟩ := hV
  obtain ⟨A', hA', ⟨eW⟩⟩ := hW
  obtain ⟨σV, σW, g, hg, -, hnat⟩ := affineEtaleObject_structurePresheaf_sections X hX eW eV f
  have _ : IsAffine A := hA
  have _ : IsAffine A' := hA'
  have _ : Etale g := hg
  have hpre : ((structurePresheaf X.toSchPseudofunctor).map f.op).hom.Etale := by
    have heq : ((structurePresheaf X.toSchPseudofunctor).map f.op).hom =
        σW.symm.toRingHom.comp (g.appTop.hom.comp σV.toRingHom) := by
      ext s
      apply σW.injective
      simp [hnat s]
    rw [heq]
    have h1 : RingHom.Etale σV.toRingHom := RingHom.Etale.of_bijective σV.bijective
    have h2 : RingHom.Etale g.appTop.hom := HasRingHomProperty.appTop (P := @Etale) g hg
    have h3 : RingHom.Etale σW.symm.toRingHom := RingHom.Etale.of_bijective σW.symm.bijective
    let _ := σV.toRingHom.toAlgebra
    let _ := g.appTop.hom.toAlgebra
    let _ := (g.appTop.hom.comp σV.toRingHom).toAlgebra
    have _ : IsScalarTower ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A, ⊤) Γ(A', ⊤) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.Etale ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A, ⊤) := h1
    have _ : Algebra.Etale Γ(A, ⊤) Γ(A', ⊤) := h2
    have h12 : (g.appTop.hom.comp σV.toRingHom).Etale :=
      Algebra.Etale.comp ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A, ⊤) Γ(A', ⊤)
    let _ := σW.symm.toRingHom.toAlgebra
    let _ := (σW.symm.toRingHom.comp (g.appTop.hom.comp σV.toRingHom)).toAlgebra
    have _ : IsScalarTower ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A', ⊤)
        ((structurePresheaf X.toSchPseudofunctor).obj (op W)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.Etale ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A', ⊤) := h12
    have _ : Algebra.Etale Γ(A', ⊤) ((structurePresheaf X.toSchPseudofunctor).obj (op W)) := h3
    exact Algebra.Etale.comp ((structurePresheaf X.toSchPseudofunctor).obj (op V)) Γ(A', ⊤)
      ((structurePresheaf X.toSchPseudofunctor).obj (op W))
  let η := structurePresheafIsoSheaf X hX
  have hηnat : (structureSheafCommRing X.toSchPseudofunctor).obj.map f.op =
      (η.inv.app (op V)) ≫ (structurePresheaf X.toSchPseudofunctor).map f.op ≫
        (η.hom.app (op W)) := by
    rw [← Category.assoc]
    have := η.inv.naturality f.op
    rw [← this, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [hηnat]
  have hL : RingHom.Etale (η.inv.app (op V)).hom :=
    RingHom.Etale.of_bijective ((ConcreteCategory.isIso_iff_bijective (η.inv.app (op V))).1 inferInstance)
  have hR : RingHom.Etale (η.hom.app (op W)).hom :=
    RingHom.Etale.of_bijective ((ConcreteCategory.isIso_iff_bijective (η.hom.app (op W))).1 inferInstance)
  exact RingHom.Etale.stableUnderComposition (η.inv.app (op V)).hom
    ((structurePresheaf X.toSchPseudofunctor).map f.op ≫ η.hom.app (op W)).hom
    hL (RingHom.Etale.stableUnderComposition
      ((structurePresheaf X.toSchPseudofunctor).map f.op).hom (η.hom.app (op W)).hom hpre hR)

/-- In `X_et / U`, every object `Z` is covered by the sieve generated by arrows from affine
objects. -/
lemma affineOver_generate_mem (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (Z : Over U) :
    Sieve.generate (fun W' (_ : W' ⟶ Z) => IsAffineEtaleObject W'.left) ∈
      ((etaleTopology X).over U) Z := by
  rw [GrothendieckTopology.mem_over_iff]
  obtain ⟨S, a, ha⟩ := Z.left.V.property.exists_etaleAtlas
  have hpre : ∀ i : S.affineCover.I₀,
      MorphismProperty.presheaf @Etale (yoneda.map (S.affineCover.f i) ≫ a) := fun i => by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by have := hf; have := hg; infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  let φ : ∀ i : S.affineCover.I₀, AlgSpace.ofScheme.obj (S.affineCover.X i) ⟶ Z.left.V := fun i =>
    ObjectProperty.homMk (yoneda.map (S.affineCover.f i) ≫ a)
  have hφ : ∀ i, IsEtaleSpaceHom (φ i) := fun i =>
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ (hpre i))
  let Y₀ : S.affineCover.I₀ → AlgebraicSpaceEtaleObject X := fun i =>
    ⟨AlgSpace.ofScheme.obj (S.affineCover.X i),
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ i).hom ≫
        (Z.left.v : (ofAlgSpace Z.left.V).toSchPseudofunctor ⟶ X) :
          (ofAlgSpace (AlgSpace.ofScheme.obj (S.affineCover.X i))).toSchPseudofunctor ⟶ X),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ i)) Z.left.isEtale⟩
  let g : ∀ i, Y₀ i ⟶ Z.left := fun i => (⟨φ i, Iso.refl _⟩ : EtaleSiteHom (Y₀ i) Z.left)
  have hR : Presieve.ofArrows Y₀ g ∈ (etalePrecoverage X) Z.left := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩
      exact hφ i
    · obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
      exact ⟨Y₀ i, g i, ⟨i⟩, y, hy⟩
  refine (etaleTopology X).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rintro W' f ⟨Y', h, k, hk, rfl⟩
  cases hk with
  | mk i =>
    rw [Sieve.overEquiv_iff]
    refine ⟨Over.mk (g i ≫ Z.hom), Over.homMk h (by simp [Category.assoc]),
      Over.homMk (g i) rfl, ⟨S.affineCover.X i, inferInstance, ⟨Iso.refl _⟩⟩,
      Over.OverMorphism.ext rfl⟩

/-- For an affine object `V` of `X_et` whose ring of sections carries a base-ring algebra
structure and an `R₀`-derivation `d0 : R_et(V) → R_et(V)`, `d0` extends uniquely to a sheaf
derivation on `Over V` agreeing with the formally-étale extension on every affine object over `V`. -/
theorem exists_unique_slice_derivation
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    {R₀ : Type u} [CommRing R₀]
    [Algebra R₀ ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))]
    (d0 : Derivation R₀ ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))) :
    let R_et := structureSheafCommRing X.toSchPseudofunctor
    ∃ D : ∀ T : Over V, R_et.obj.obj (op T.left) →+ R_et.obj.obj (op T.left),
      (∀ (T : Over V) (a b : R_et.obj.obj (op T.left)),
        D T (a * b) = a * D T b + b * D T a) ∧
      (∀ {T₁ T₂ : Over V} (f : T₁ ⟶ T₂) (a : R_et.obj.obj (op T₂.left)),
        D T₁ (R_et.obj.map f.left.op a) = R_et.obj.map f.left.op (D T₂ a)) ∧
      (∀ (a : R_et.obj.obj (op V)), D (Over.mk (𝟙 V)) a = d0 a) ∧
      (∀ (T : Over V) (_hT : IsAffineEtaleObject T.left),
        letI : Algebra (R_et.obj.obj (op V)) (R_et.obj.obj (op T.left)) :=
          (R_et.obj.map T.hom.op).hom.toAlgebra
        letI : Algebra R₀ (R_et.obj.obj (op T.left)) :=
          ((R_et.obj.map T.hom.op).hom.comp (algebraMap R₀ _)).toAlgebra
        letI : IsScalarTower R₀ (R_et.obj.obj (op V)) (R_et.obj.obj (op T.left)) :=
          IsScalarTower.of_algebraMap_eq' rfl
        ∀ (r : R₀), D T (algebraMap R₀ (R_et.obj.obj (op T.left)) r) = 0) := by
  intro R_et
  let A := R_et.obj.obj (op V)
  -- Step 1: On every affine object T : Over V, build the unique R₀-derivation extending d0
  let affDer : ∀ (T : Over V), IsAffineEtaleObject T.left →
      letI : Algebra R₀ (R_et.obj.obj (op T.left)) :=
        ((R_et.obj.map T.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
      Derivation R₀ (R_et.obj.obj (op T.left)) (R_et.obj.obj (op T.left)) := fun T hT =>
    letI : Algebra A (R_et.obj.obj (op T.left)) := (R_et.obj.map T.hom.op).hom.toAlgebra
    letI : Algebra R₀ (R_et.obj.obj (op T.left)) :=
      ((R_et.obj.map T.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
    letI : IsScalarTower R₀ A (R_et.obj.obj (op T.left)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.FormallyEtale A (R_et.obj.obj (op T.left)) :=
      RingHom.formallyEtale_algebraMap.mp
        (structureSheafCommRing_map_etale X hX hV hT T.hom).formallyEtale
    let d0T : Derivation R₀ A (R_et.obj.obj (op T.left)) :=
      { toFun := fun a => R_et.obj.map T.hom.op (d0 a)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun r a => by
          change R_et.obj.map T.hom.op (d0 (r • a)) =
            (R_et.obj.map T.hom.op (algebraMap R₀ A r)) * R_et.obj.map T.hom.op (d0 a)
          have hsm : d0 (r • a) = r • d0 a := d0.map_smul' r a
          rw [hsm, Algebra.smul_def, map_mul]
        map_one_eq_zero' := by simp
        leibniz' := fun a b => by
          change R_et.obj.map T.hom.op (d0 (a * b)) =
            (R_et.obj.map T.hom.op a) * (R_et.obj.map T.hom.op (d0 b)) +
            (R_et.obj.map T.hom.op b) * (R_et.obj.map T.hom.op (d0 a))
          rw [d0.leibniz, map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
          rfl }
    derivationExtendOfFormallyEtale (R := R₀) (A := A) (C := R_et.obj.obj (op T.left)) d0T
  have hAff_base : ∀ (T : Over V) (hT : IsAffineEtaleObject T.left) (a : A),
      affDer T hT (R_et.obj.map T.hom.op a) = R_et.obj.map T.hom.op (d0 a) := by
    intro T hT a
    let _ : Algebra A (R_et.obj.obj (op T.left)) := (R_et.obj.map T.hom.op).hom.toAlgebra
    let _ : Algebra R₀ (R_et.obj.obj (op T.left)) :=
      ((R_et.obj.map T.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
    let _ : IsScalarTower R₀ A (R_et.obj.obj (op T.left)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.FormallyEtale A (R_et.obj.obj (op T.left)) :=
      RingHom.formallyEtale_algebraMap.mp
        (structureSheafCommRing_map_etale X hX hV hT T.hom).formallyEtale
    exact derivationExtendOfFormallyEtale_algebraMap (R := R₀) (A := A)
      (C := R_et.obj.obj (op T.left)) _ a
  -- Step 2: Naturality of affDer between affine objects over V
  have hAffNat : ∀ {T₁ T₂ : Over V} (h₁ : IsAffineEtaleObject T₁.left)
      (h₂ : IsAffineEtaleObject T₂.left) (f : T₁ ⟶ T₂) (x : R_et.obj.obj (op T₂.left)),
      affDer T₁ h₁ (R_et.obj.map f.left.op x) = R_et.obj.map f.left.op (affDer T₂ h₂ x) := by
    intro T₁ T₂ h₁ h₂ f x
    let _ : Algebra A (R_et.obj.obj (op T₂.left)) := (R_et.obj.map T₂.hom.op).hom.toAlgebra
    let _ : Algebra R₀ (R_et.obj.obj (op T₂.left)) :=
      ((R_et.obj.map T₂.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
    let _ : IsScalarTower R₀ A (R_et.obj.obj (op T₂.left)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.FormallyEtale A (R_et.obj.obj (op T₂.left)) :=
      RingHom.formallyEtale_algebraMap.mp
        (structureSheafCommRing_map_etale X hX hV h₂ T₂.hom).formallyEtale
    let _ : Algebra (R_et.obj.obj (op T₂.left)) (R_et.obj.obj (op T₁.left)) :=
      (R_et.obj.map f.left.op).hom.toAlgebra
    let _ : Algebra A (R_et.obj.obj (op T₁.left)) := (R_et.obj.map T₁.hom.op).hom.toAlgebra
    let _ : Algebra R₀ (R_et.obj.obj (op T₁.left)) :=
      ((R_et.obj.map T₁.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
    have hw : R_et.obj.map T₁.hom.op = R_et.obj.map T₂.hom.op ≫ R_et.obj.map f.left.op := by
      rw [← R_et.obj.map_comp, ← op_comp, Over.w f]
    have _ : IsScalarTower A (R_et.obj.obj (op T₂.left)) (R_et.obj.obj (op T₁.left)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change R_et.obj.map T₁.hom.op a = R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op a)
        rw [hw]; rfl
    have _ : IsScalarTower R₀ A (R_et.obj.obj (op T₁.left)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsScalarTower R₀ (R_et.obj.obj (op T₂.left)) (R_et.obj.obj (op T₁.left)) :=
      IsScalarTower.of_algebraMap_eq fun r => by
        change R_et.obj.map T₁.hom.op (algebraMap R₀ A r) =
          R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op (algebraMap R₀ A r))
        rw [hw]; rfl
    let D₁ : Derivation R₀ (R_et.obj.obj (op T₂.left)) (R_et.obj.obj (op T₁.left)) :=
      { toFun := fun z => affDer T₁ h₁ (R_et.obj.map f.left.op z)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun r a => by
          change affDer T₁ h₁ (R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op (algebraMap R₀ A r) * a)) =
            R_et.obj.map T₁.hom.op (algebraMap R₀ A r) * affDer T₁ h₁ (R_et.obj.map f.left.op a)
          rw [map_mul]
          have h1 : R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op (algebraMap R₀ A r)) =
              R_et.obj.map T₁.hom.op (algebraMap R₀ A r) := by rw [hw]; rfl
          rw [h1]
          exact (affDer T₁ h₁).map_smul' r (R_et.obj.map f.left.op a)
        map_one_eq_zero' := by simp
        leibniz' := fun a b => by
          change affDer T₁ h₁ (R_et.obj.map f.left.op (a * b)) =
            R_et.obj.map f.left.op a * affDer T₁ h₁ (R_et.obj.map f.left.op b) +
            R_et.obj.map f.left.op b * affDer T₁ h₁ (R_et.obj.map f.left.op a)
          rw [map_mul]
          exact (affDer T₁ h₁).leibniz' _ _ }
    let D₂ : Derivation R₀ (R_et.obj.obj (op T₂.left)) (R_et.obj.obj (op T₁.left)) :=
      { toFun := fun z => R_et.obj.map f.left.op (affDer T₂ h₂ z)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun r a => by
          change R_et.obj.map f.left.op (affDer T₂ h₂ (R_et.obj.map T₂.hom.op (algebraMap R₀ A r) * a)) =
            R_et.obj.map T₁.hom.op (algebraMap R₀ A r) * R_et.obj.map f.left.op (affDer T₂ h₂ a)
          have hsm : affDer T₂ h₂ (R_et.obj.map T₂.hom.op (algebraMap R₀ A r) * a) =
              R_et.obj.map T₂.hom.op (algebraMap R₀ A r) * affDer T₂ h₂ a :=
            (affDer T₂ h₂).map_smul' r a
          rw [hsm, map_mul, hw]; rfl
        map_one_eq_zero' := by simp
        leibniz' := fun a b => by
          change R_et.obj.map f.left.op (affDer T₂ h₂ (a * b)) =
            R_et.obj.map f.left.op a * R_et.obj.map f.left.op (affDer T₂ h₂ b) +
            R_et.obj.map f.left.op b * R_et.obj.map f.left.op (affDer T₂ h₂ a)
          have hleib : affDer T₂ h₂ (a * b) =
              a * affDer T₂ h₂ b + b * affDer T₂ h₂ a := (affDer T₂ h₂).leibniz' a b
          rw [hleib, map_add, map_mul, map_mul] }
    have heq : D₁ = D₂ := derivation_ext_of_formallyEtale (R := R₀) (A := A)
      (C := R_et.obj.obj (op T₂.left)) fun a => by
        change affDer T₁ h₁ (R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op a)) =
          R_et.obj.map f.left.op (affDer T₂ h₂ (R_et.obj.map T₂.hom.op a))
        have h1 : R_et.obj.map f.left.op (R_et.obj.map T₂.hom.op a) = R_et.obj.map T₁.hom.op a := by
          rw [hw]; rfl
        rw [h1, hAff_base T₁ h₁ a, hAff_base T₂ h₂ a, hw]; rfl
    exact congrFun (congrArg DFunLike.coe heq) x
  -- Step 3: Glue affDer from affine objects to every T : Over V using sheafiness of R_et
  let Ftype : (Over V)ᵒᵖ ⥤ Type (u + 1) :=
    (Over.forget V).op ⋙ R_et.obj ⋙ forget CommRingCat.{u + 1}
  have hFsheaf : Presieve.IsSheaf ((etaleTopology X.toSchPseudofunctor).over V) Ftype := by
    have hRtype : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (R_et.obj ⋙ forget CommRingCat.{u + 1}) :=
      ((sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj R_et).property
    have hO : Presheaf.IsSheaf ((etaleTopology X.toSchPseudofunctor).over V) Ftype :=
      ((etaleTopology X.toSchPseudofunctor).overPullback (Type (u + 1)) V |>.obj
        ⟨R_et.obj ⋙ forget CommRingCat.{u + 1}, hRtype⟩).property
    exact (isSheaf_iff_isSheaf_of_type _ _).mp hO
  -- Separatedness on affine covers in Over V
  have hSep : ∀ {T : Over V} (x y : R_et.obj.obj (op T.left)),
      (∀ (W : Over V) (_hW : IsAffineEtaleObject W.left) (g : W ⟶ T),
        R_et.obj.map g.left.op x = R_et.obj.map g.left.op y) → x = y := by
    intro T x y hxy
    have hcov := affineOver_generate_mem X.toSchPseudofunctor V T
    exact (hFsheaf.isSheafFor (fun W' (_ : W' ⟶ T) => IsAffineEtaleObject W'.left)
      hcov).isSeparatedFor.ext fun W g hW => hxy W hW g
  -- Existence and uniqueness of glued section for every T : Over V and a : R_et(T.left)
  have hGlue : ∀ (T : Over V) (a : R_et.obj.obj (op T.left)),
      ∃! d : R_et.obj.obj (op T.left),
        ∀ (W : Over V) (hW : IsAffineEtaleObject W.left) (g : W ⟶ T),
          R_et.obj.map g.left.op d = affDer W hW (R_et.obj.map g.left.op a) := by
    intro T a
    let S := Sieve.generate (fun W' (_ : W' ⟶ T) => IsAffineEtaleObject W'.left)
    have hS : S ∈ ((etaleTopology X.toSchPseudofunctor).over V) T :=
      affineOver_generate_mem X.toSchPseudofunctor V T
    let fam : Presieve.FamilyOfElements Ftype S.arrows := fun Z h hh =>
      let W' := hh.choose
      let u := hh.choose_spec.choose
      let k := hh.choose_spec.choose_spec.choose
      let hW' := hh.choose_spec.choose_spec.choose_spec.1
      R_et.obj.map u.left.op (affDer W' hW' (R_et.obj.map k.left.op a))
    have hfam_eq : ∀ {Z : Over V} (h : Z ⟶ T) (hh : S.arrows h)
        (W' : Over V) (hW' : IsAffineEtaleObject W'.left) (u : Z ⟶ W') (k : W' ⟶ T),
        u ≫ k = h → fam h hh = R_et.obj.map u.left.op (affDer W' hW' (R_et.obj.map k.left.op a)) := by
      intro Z h hh W' hW' u k huk
      apply hSep
      intro Z₀ hZ₀ m
      let W₁ := hh.choose
      let u₁ := hh.choose_spec.choose
      let k₁ := hh.choose_spec.choose_spec.choose
      let hW₁ := hh.choose_spec.choose_spec.choose_spec.1
      have hu₁k₁ : u₁ ≫ k₁ = h := hh.choose_spec.choose_spec.choose_spec.2
      have hL : R_et.obj.map m.left.op (fam h hh) = affDer Z₀ hZ₀ (R_et.obj.map (m ≫ h).left.op a) := by
        change R_et.obj.map m.left.op (R_et.obj.map u₁.left.op (affDer W₁ hW₁ (R_et.obj.map k₁.left.op a))) = _
        have hcomp1 : R_et.obj.map m.left.op (R_et.obj.map u₁.left.op (affDer W₁ hW₁ (R_et.obj.map k₁.left.op a))) =
            R_et.obj.map (m ≫ u₁).left.op (affDer W₁ hW₁ (R_et.obj.map k₁.left.op a)) := by
          change (R_et.obj.map u₁.left.op ≫ R_et.obj.map m.left.op) _ = _
          rw [← R_et.obj.map_comp, ← op_comp]; rfl
        rw [hcomp1, ← hAffNat hZ₀ hW₁ (m ≫ u₁)]
        congr 1
        change (R_et.obj.map k₁.left.op ≫ R_et.obj.map (m ≫ u₁).left.op) a = _
        rw [← R_et.obj.map_comp, ← op_comp]
        have hmk : (m ≫ u₁).left ≫ k₁.left = (m ≫ h).left := by
          have : m ≫ (u₁ ≫ k₁) = m ≫ h := congrArg (m ≫ ·) hu₁k₁
          simpa [Category.assoc] using congrArg Over.Hom.left this
        rw [hmk]
      have hR : R_et.obj.map m.left.op (R_et.obj.map u.left.op (affDer W' hW' (R_et.obj.map k.left.op a))) =
          affDer Z₀ hZ₀ (R_et.obj.map (m ≫ h).left.op a) := by
        have hcomp2 : R_et.obj.map m.left.op (R_et.obj.map u.left.op (affDer W' hW' (R_et.obj.map k.left.op a))) =
            R_et.obj.map (m ≫ u).left.op (affDer W' hW' (R_et.obj.map k.left.op a)) := by
          change (R_et.obj.map u.left.op ≫ R_et.obj.map m.left.op) _ = _
          rw [← R_et.obj.map_comp, ← op_comp]; rfl
        rw [hcomp2, ← hAffNat hZ₀ hW' (m ≫ u)]
        congr 1
        change (R_et.obj.map k.left.op ≫ R_et.obj.map (m ≫ u).left.op) a = _
        rw [← R_et.obj.map_comp, ← op_comp]
        have hmk : (m ≫ u).left ≫ k.left = (m ≫ h).left := by
          have : m ≫ (u ≫ k) = m ≫ h := congrArg (m ≫ ·) huk
          simpa [Category.assoc] using congrArg Over.Hom.left this
        rw [hmk]
      exact hL.trans hR.symm
    have hcompat : fam.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Z₁ Z₂ h₁ g hh₁
      have hh₂ : S.arrows (g ≫ h₁) := S.downward_closed hh₁ g
      obtain ⟨W', u, k, hW', huk⟩ :=
        show ∃ (W' : Over V) (u : Z₁ ⟶ W') (k : W' ⟶ T), IsAffineEtaleObject W'.left ∧ u ≫ k = h₁ from hh₁
      rw [hfam_eq h₁ hh₁ W' hW' u k huk,
        hfam_eq (g ≫ h₁) hh₂ W' hW' (g ≫ u) k (by rw [Category.assoc, huk])]
      symm
      change (R_et.obj.map u.left.op ≫ R_et.obj.map g.left.op) _ = _
      rw [← R_et.obj.map_comp, ← op_comp]; rfl
    have hS' : Sieve.generate S.arrows ∈ ((etaleTopology X.toSchPseudofunctor).over V) T := by
      simpa [Sieve.generate_sieve] using hS
    obtain ⟨d, hd, _⟩ := hFsheaf.isSheafFor S.arrows hS' fam hcompat
    refine ⟨d, fun W hW g => ?_, fun d' hd' => hSep d' d fun W hW g => ?_⟩
    · have hgS : S.arrows g := ⟨W, 𝟙 W, g, hW, Category.id_comp g⟩
      have h1 := hd g hgS
      rw [hfam_eq g hgS W hW (𝟙 W) g (Category.id_comp g)] at h1
      change R_et.obj.map g.left.op d = _ at h1
      simpa using h1
    · rw [hd' W hW g]
      have hgS : S.arrows g := ⟨W, 𝟙 W, g, hW, Category.id_comp g⟩
      have h1 := hd g hgS
      rw [hfam_eq g hgS W hW (𝟙 W) g (Category.id_comp g)] at h1
      change R_et.obj.map g.left.op d = _ at h1
      simpa using h1.symm
  -- Assemble D : ∀ T, R_et(T) →+ R_et(T)
  let Dfun (T : Over V) (a : R_et.obj.obj (op T.left)) : R_et.obj.obj (op T.left) :=
    (hGlue T a).choose
  have hDspec (T : Over V) (a : R_et.obj.obj (op T.left)) (W : Over V)
      (hW : IsAffineEtaleObject W.left) (g : W ⟶ T) :
      R_et.obj.map g.left.op (Dfun T a) = affDer W hW (R_et.obj.map g.left.op a) :=
    (hGlue T a).choose_spec.1 W hW g
  have hDaff (T : Over V) (hT : IsAffineEtaleObject T.left) (a : R_et.obj.obj (op T.left)) :
      Dfun T a = affDer T hT a := by
    have h1 := hDspec T a T hT (𝟙 T)
    simpa using h1
  let D (T : Over V) : R_et.obj.obj (op T.left) →+ R_et.obj.obj (op T.left) :=
    { toFun := Dfun T
      map_zero' := hSep _ _ fun W hW g => by
        rw [hDspec T 0 W hW g, map_zero, map_zero]
      map_add' := fun a b => hSep _ _ fun W hW g => by
        rw [hDspec T (a + b) W hW g, map_add, map_add, map_add,
          hDspec T a W hW g, hDspec T b W hW g] }
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro T a b
    refine hSep _ _ fun W hW g => ?_
    change R_et.obj.map g.left.op (Dfun T (a * b)) =
      R_et.obj.map g.left.op (a * Dfun T b + b * Dfun T a)
    have hL : R_et.obj.map g.left.op (Dfun T (a * b)) =
        affDer W hW (R_et.obj.map g.left.op a * R_et.obj.map g.left.op b) := by
      rw [hDspec T (a * b) W hW g, map_mul]
    have hR : R_et.obj.map g.left.op (a * Dfun T b + b * Dfun T a) =
        R_et.obj.map g.left.op a * affDer W hW (R_et.obj.map g.left.op b) +
        R_et.obj.map g.left.op b * affDer W hW (R_et.obj.map g.left.op a) := by
      rw [map_add, map_mul, map_mul, hDspec T b W hW g, hDspec T a W hW g]
    rw [hL, hR]
    let _ : Algebra R₀ (R_et.obj.obj (op W.left)) :=
      ((R_et.obj.map W.hom.op).hom.comp (algebraMap R₀ A)).toAlgebra
    exact (affDer W hW).leibniz' _ _
  · intro T₁ T₂ f a
    refine hSep _ _ fun W hW g => ?_
    change R_et.obj.map g.left.op (Dfun T₁ (R_et.obj.map f.left.op a)) =
      R_et.obj.map g.left.op (R_et.obj.map f.left.op (Dfun T₂ a))
    rw [hDspec T₁ _ W hW g]
    have hcomp : ∀ z, R_et.obj.map g.left.op (R_et.obj.map f.left.op z) =
        R_et.obj.map (g ≫ f).left.op z := fun z => by
      change (R_et.obj.map f.left.op ≫ R_et.obj.map g.left.op) z = _
      rw [← R_et.obj.map_comp, ← op_comp]; rfl
    rw [hcomp, hcomp, hDspec T₂ a W hW (g ≫ f)]
  · intro a
    change Dfun (Over.mk (𝟙 V)) a = d0 a
    rw [hDaff (Over.mk (𝟙 V)) hV a]
    have h1 := hAff_base (Over.mk (𝟙 V)) hV a
    have hid : ∀ z : A, R_et.obj.map (Over.mk (𝟙 V)).hom.op z = z := fun z => by
      change R_et.obj.map (𝟙 V).op z = z
      simp
    simpa [hid] using h1
  · intro T hT
    let _ : Algebra (R_et.obj.obj (op V)) (R_et.obj.obj (op T.left)) :=
      (R_et.obj.map T.hom.op).hom.toAlgebra
    let _ : Algebra R₀ (R_et.obj.obj (op T.left)) :=
      ((R_et.obj.map T.hom.op).hom.comp (algebraMap R₀ _)).toAlgebra
    let _ : IsScalarTower R₀ (R_et.obj.obj (op V)) (R_et.obj.obj (op T.left)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    intro r
    change Dfun T _ = 0
    rw [hDaff T hT]
    exact (affDer T hT).map_algebraMap r

end SliceDerivations

section VanishingAndLocalFree

attribute [local instance] CategoryTheory.uliftCategory

/-- Generalization of `exists_affineCover_point_lift` to any jointly surjective family of open
immersions covering the source scheme of an étale atlas. -/
lemma exists_openFamily_point_lift {F : SchemePresheaf.{u}} {S : Scheme.{u}}
    {a : yoneda.obj S ⟶ F} (ha : EtaleAtlas a)
    {J : Type*} (T : J → Scheme.{u}) (f : ∀ j : J, T j ⟶ S)
    (hf : ∀ j : J, IsOpenImmersion (f j)) (hcov : ∀ s : S, ∃ (j : J) (t : T j), f j t = s)
    (x : Points F) :
    ∃ (j : J) (y : Points (yoneda.obj (T j))),
      Points.map (yoneda.map (f j) ≫ a) y = x := by
  induction x using Points.ind with
  | _ p =>
  obtain ⟨Sx, hSx, xv⟩ := p
  let g : yoneda.obj Sx ⟶ F := yonedaEquiv.symm xv
  have hr := ha.relativelyRepresentable
  have hs : Surjective (hr.snd g) := ha.surjective_snd g
  obtain ⟨K, hK, ⟨e⟩⟩ := id hSx
  let _ : Field K := hK.toField
  obtain ⟨s₀⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨y₀, -⟩ := hs.surj (e.inv s₀)
  let ι := (hr.pullback g).fromSpecResidueField y₀
  obtain ⟨j, q, hq⟩ := hcov (hr.fst' g y₀)
  have _ : IsOpenImmersion (f j) := hf j
  have hrange : Set.range (ι ≫ hr.fst' g) ⊆ Set.range (f j) := by
    rintro _ ⟨l, rfl⟩
    have hl : ι l = y₀ := by
      have : ι l ∈ Set.range ι := ⟨l, rfl⟩
      rwa [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at this
    exact ⟨q, by simpa [hl] using hq⟩
  let ℓ := IsOpenImmersion.lift (f j) (ι ≫ hr.fst' g) hrange
  have hℓ : ℓ ≫ f j = ι ≫ hr.fst' g := IsOpenImmersion.lift_fac _ _ _
  have hL : IsSpecOfField (Spec ((hr.pullback g).residueField y₀)) :=
    ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine ⟨j, Points.mk ⟨_, hL, ℓ⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨_, hL, 𝟙 _, ι ≫ hr.snd g, ?_⟩
  have hw := congrArg (fun m => m.app (op (Spec ((hr.pullback g).residueField y₀))) ι)
    (hr.isPullback' g).w
  have h0 : ∀ z : F.obj (op (Spec ((hr.pullback g).residueField y₀))),
      F.map (𝟙 (Spec ((hr.pullback g).residueField y₀))).op z = z := fun z => by simp
  have h1 : (yoneda.map (f j) ≫ a).app _ ℓ = a.app _ (ι ≫ hr.fst' g) := by
    exact congrArg (fun m => a.app (op (Spec ((hr.pullback g).residueField y₀))) m) hℓ
  have h3 : (yoneda.map (hr.snd g) ≫ g).app (op (Spec ((hr.pullback g).residueField y₀))) ι =
      F.map (ι ≫ hr.snd g).op xv := by
    exact yonedaEquiv_symm_app_apply xv (op (Spec ((hr.pullback g).residueField y₀)))
      (ι ≫ hr.snd g)
  exact (h0 _).trans (h1.trans (Eq.trans hw h3))

/-- Direct construction of an object of `(schemeStack Y)_et` from an étale morphism of schemes
`f : S ⟶ Y`, without unfolding `schemeEtaleComparisonFunctor`. -/
private def schemeEtaleObj {S Y : Scheme.{u}} (f : S ⟶ Y) [Etale f] :
    AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor where
  V := AlgSpace.ofScheme.obj S
  v := HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)
  isEtale := isRepresentableEtale_of_presheaf (W := AlgSpace.ofScheme.obj Y) (yoneda.map f)
    (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance)

/-- Helper: given an object `W` of `(schemeStack B)_et` whose underlying algebraic space is
`AlgSpace.ofScheme.obj S`, extract the corresponding étale morphism `w : S ⟶ B` of schemes. -/
lemma scheme_from_stack_object_etale {B S : Scheme.{u}}
    (hB : IsDeligneMumford (schemeStack B))
    (v : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v) :
    ∃ w : S ⟶ B, Etale w ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ S),
        pt (yoneda.obj B) (T := T) ((v.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ S)) from ⟨⟨x⟩⟩)) = x ≫ w := by
  let W : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj S, v, hv⟩
  let w : S ⟶ B := pt (yoneda.obj B) (T := S)
    ((v.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))
  have hw : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      pt (yoneda.obj B) (T := T) ((v.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ S)) from ⟨⟨x⟩⟩)) = x ≫ w := by
    intro T x
    have h := hom_eq (yoneda.obj B) (T := T)
      ((v.naturality x.op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))
    change pt (yoneda.obj B) (T := T) ((v.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ S)) from ⟨⟨x ≫ 𝟙 S⟩⟩)) = x ≫ w at h
    simpa only [Category.comp_id] using h
  let B_et : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
    schemeEtaleObj (𝟙 B)
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack B).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun _ M N =>
    inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  let isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack B).toSchPseudofunctor.obj ⟨C⟩},
      pt (yoneda.obj B) (T := C.unop) M = pt (yoneda.obj B) (T := C.unop) N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  let fB : W ⟶ B_et :=
    { φ := ObjectProperty.homMk (yoneda.map w)
      iso := Pseudofunctor.StrongTrans.isoMk
        (fun T => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x : ULift.{u + 1} (Discrete (T.as.unop ⟶ S)) =>
            isoOf (by
              rw [hw T.as.unop x.down.as]
              change x.down.as ≫ w = (x.down.as ≫ w) ≫ 𝟙 B
              rw [Category.comp_id]))
          (fun _ => (hsub _ _ _).elim _ _)))
        (fun _ => by
          apply Cat.Hom₂.ext; ext _; exact (hsub _ _ _).elim _ _) }
  obtain ⟨_, _, g, hg, hgyon, _⟩ :=
    affineEtaleObject_structurePresheaf_sections (schemeStack B) hB (Iso.refl _) (Iso.refl _) fB
  have hgw : g = w := by
    apply yoneda.map_injective
    have h1 : (Iso.refl W.V).inv.hom ≫ fB.φ.hom ≫ (Iso.refl B_et.V).hom.hom = yoneda.map w := by
      change 𝟙 (yoneda.obj S) ≫ yoneda.map w ≫ 𝟙 (yoneda.obj B) = yoneda.map w
      simp
    exact hgyon.trans h1
  exact ⟨w, hgw ▸ hg, hw⟩


end VanishingAndLocalFree

end HodgeAtoms.Stack.EtaleDiffLF
