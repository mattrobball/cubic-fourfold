module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_cartesian_chart_points
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A derivation-like map vanishes on a subring whose points are determined on square-zero
thickenings by their values on a set of elements it kills. -/
private theorem apply_eq_zero_of_unique_lifts {C : Type u} [CommRing C] {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (τ : C →+* R) (δ : R →+ M)
    (hmul : ∀ a b, δ (a * b) = a • δ b + b • δ a) (S : Set C) (hS : ∀ s ∈ S, δ (τ s) = 0)
    (h : ∀ (T : Type u) [CommRing T] (π : T →+* C), (∀ x y, π x = 0 → π y = 0 → x * y = 0) →
      ∀ f₁ f₂ : C →+* T, π.comp f₁ = RingHom.id C → π.comp f₂ = RingHom.id C →
        (∀ s ∈ S, f₁ s = f₂ s) → f₁ = f₂) (c : C) : δ (τ c) = 0 := by
  let A := Algebra.adjoin ℤ S
  let Ω := Ω[C⁄A]
  letI : Module Cᵐᵒᵖ Ω := Module.compHom _ ((RingHom.id C).fromOpposite fun _ _ => mul_comm _ _)
  have : IsCentralScalar C Ω := ⟨fun _ _ => rfl⟩
  let d : Derivation A C Ω := KaehlerDifferential.D A C
  let f₁ : C →+* TrivSqZeroExt C Ω := TrivSqZeroExt.inlHom C Ω
  let f₂ : C →+* TrivSqZeroExt C Ω :=
    { toFun := fun a => TrivSqZeroExt.inl a + TrivSqZeroExt.inr (d a)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp [d.leibniz]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  have heq : f₁ = f₂ := by
    refine h (TrivSqZeroExt C Ω) (TrivSqZeroExt.fstHom ℤ C Ω).toRingHom ?_ f₁ f₂ ?_ ?_ ?_
    · intro x y hx hy
      change x.fst = 0 at hx
      change y.fst = 0 at hy
      ext <;> simp [hx, hy]
    · ext a
      rfl
    · ext a
      change a + 0 = a
      exact add_zero a
    · intro s hs
      have hds : d s = 0 := d.map_algebraMap ⟨s, Algebra.subset_adjoin hs⟩
      ext <;> simp [f₁, f₂, hds]
  have hd : ∀ a, d a = 0 := fun a => by
    have h₁ := congrArg (fun f : C →+* TrivSqZeroExt C Ω => (f a).snd) heq
    simpa [f₁, f₂] using h₁.symm
  have h1 : δ 1 = 0 := by
    have h₁ := hmul 1 1
    rw [mul_one, one_smul] at h₁
    exact left_eq_add.1 h₁
  have hA : ∀ a ∈ A, δ (τ a) = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap r =>
        rw [eq_intCast (algebraMap ℤ C), map_intCast, ← zsmul_one, map_zsmul, h1, smul_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [map_mul, hmul, hx, hy, smul_zero, smul_zero, add_zero]
  letI : Module C M := Module.compHom M τ
  let δ' : Derivation A C M :=
    { toFun := fun a => δ (τ a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r a => by
        change δ (τ (r.1 * a)) = τ r.1 • δ (τ a)
        rw [map_mul, hmul, hA r.1 r.2, smul_zero, add_zero]
      map_one_eq_zero' := by
        change δ (τ 1) = 0
        rw [map_one, h1]
      leibniz' := fun a b => by
        change δ (τ (a * b)) = τ a • δ (τ b) + τ b • δ (τ a)
        rw [map_mul, hmul] }
  have h₂ := δ'.liftKaehlerDifferential_comp_D c
  rw [show KaehlerDifferential.D A C c = 0 from hd c, map_zero] at h₂
  exact h₂.symm

/-- A surjection of rings whose kernel has square zero, split by a ring map, induces a
surjective morphism of affine schemes. -/
private theorem surjective_specMap_of_split {T C : Type u} [CommRing T] [CommRing C]
    (π : T →+* C) (hπ : ∀ x y, π x = 0 → π y = 0 → x * y = 0) (f : C →+* T)
    (hf : π.comp f = RingHom.id C) :
    Surjective (Spec.map (CommRingCat.ofHom π)) := by
  refine ⟨fun x => ⟨PrimeSpectrum.comap f x, ?_⟩⟩
  change PrimeSpectrum.comap π (PrimeSpectrum.comap f x) = x
  apply PrimeSpectrum.ext
  ext t
  change f (π t) ∈ x.asIdeal ↔ t ∈ x.asIdeal
  have h₀ : π (t - f (π t)) = 0 := by
    have h₁ : π (f (π t)) = π t := RingHom.congr_fun hf (π t)
    rw [map_sub, h₁, sub_self]
  have h₂ : t - f (π t) ∈ x.asIdeal :=
    x.isPrime.mem_of_pow_mem 2 (by rw [sq, hπ _ _ h₀ h₀]; exact x.asIdeal.zero_mem)
  constructor
  · intro h
    simpa using x.asIdeal.add_mem h₂ h
  · intro h
    simpa using x.asIdeal.sub_mem h h₂

/-- A scheme chart of a morphism of presheaves turns an identification over the presheaf into
one between maps of scheme stacks. -/
private theorem nonempty_schemeStackMap_iso {A B : Scheme.{u}} {Q : Scheme.{u}ᵒᵖ ⥤ Type u}
    {Y Y' : StackInGroupoids.{u}} (a : yoneda.obj A ⟶ Q) (ρ : Q ⟶ yoneda.obj B) (χ : A ⟶ B)
    (hχ : yoneda.map χ = a ≫ ρ)
    (v : StackInGroupoids.Hom (schemeStack B) Y)
    (z : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q) ⟶ Y'.toSchPseudofunctor)
    (g : StackInGroupoids.Hom Y' Y)
    (α : @Iso ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q) ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ofPresheafHom ρ ≫ v) (z ≫ g)) :
    Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((HodgeAtoms.schemeStackMap χ).vcomp v)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom a ≫ z) g)) := by
  have h : HodgeAtoms.schemeStackMap χ = ofPresheafHom (a ≫ ρ) := by
    rw [HodgeAtoms.schemeStackMap_def, hχ]
  have i : ofPresheafHom (a ≫ ρ) ≅ ofPresheafHom a ≫ ofPresheafHom ρ :=
    Pseudofunctor.ofPresheafMapComp.{u + 1} a ρ
  refine ⟨?_⟩
  change HodgeAtoms.schemeStackMap χ ≫ v ≅ (ofPresheafHom a ≫ z) ≫ g
  exact Bicategory.whiskerRightIso (eqToIso h ≪≫ i) v ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso (ofPresheafHom a) α ≪≫ (Bicategory.associator _ _ _).symm

/-- In a 2-cartesian square, two lifts over a square-zero extension of an affine chart of the
fibre product which agree on the functions of the two factors are equal. -/
private theorem lifts_eq_of_agree {X Y X' Y' : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f) {A B E : Scheme.{u}} [IsAffine A] [IsAffine B] [IsAffine E]
    (w : StackInGroupoids.Hom (schemeStack A) Y')
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (v : StackInGroupoids.Hom (schemeStack B) Y) (c : StackInGroupoids.Hom (schemeStack E) X')
    (φ : A ⟶ B)
    (α : Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v) (w.vcomp g)))
    (ψ : A ⟶ E)
    (β : Nonempty (@Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap ψ).vcomp c) (w.vcomp p')))
    {T : Type u} [CommRing T] (π : T →+* Γ(A, ⊤))
    (hπ : ∀ x y, π x = 0 → π y = 0 → x * y = 0) (f₁ f₂ : Γ(A, ⊤) →+* T)
    (hf₁ : π.comp f₁ = RingHom.id _) (hf₂ : π.comp f₂ = RingHom.id _)
    (hφ : ∀ b : Γ(B, ⊤), f₁ (φ.appTop.hom b) = f₂ (φ.appTop.hom b))
    (hψ : ∀ b : Γ(E, ⊤), f₁ (ψ.appTop.hom b) = f₂ (ψ.appTop.hom b)) : f₁ = f₂ := by
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  let u₁ : Spec (CommRingCat.of T) ⟶ A := Spec.map (CommRingCat.ofHom f₁) ≫ A.isoSpec.inv
  let u₂ : Spec (CommRingCat.of T) ⟶ A := Spec.map (CommRingCat.ofHom f₂) ≫ A.isoSpec.inv
  let j : Spec Γ(A, ⊤) ⟶ Spec (CommRingCat.of T) := Spec.map (CommRingCat.ofHom π)
  have : Surjective j := surjective_specMap_of_split π hπ f₁ hf₁
  have hsplit : ∀ f : Γ(A, ⊤) →+* T, π.comp f = RingHom.id _ →
      j ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ := by
    intro f hf
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]
    exact Spec.map_id _
  have hu : j ≫ u₁ = j ≫ u₂ := by
    change j ≫ Spec.map _ ≫ _ = j ≫ Spec.map _ ≫ _
    rw [reassoc_of% (hsplit f₁ hf₁), reassoc_of% (hsplit f₂ hf₂)]
  have hfac : ∀ {F : Scheme.{u}} [IsAffine F] (χ : A ⟶ F),
      (∀ b : Γ(F, ⊤), f₁ (χ.appTop.hom b) = f₂ (χ.appTop.hom b)) → u₁ ≫ χ = u₂ ≫ χ := by
    intro F _ χ hχ
    have h₁ : ∀ f : Γ(A, ⊤) →+* T,
        (Spec.map (CommRingCat.ofHom f) ≫ A.isoSpec.inv) ≫ χ =
          Spec.map (χ.appTop ≫ CommRingCat.ofHom f) ≫ F.isoSpec.inv := by
      intro f
      rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Spec.map_comp, Category.assoc]
    have h₂ : χ.appTop ≫ CommRingCat.ofHom f₁ = χ.appTop ≫ CommRingCat.ofHom f₂ :=
      CommRingCat.hom_ext (RingHom.ext hχ)
    exact (h₁ f₁).trans (h₂ ▸ (h₁ f₂).symm)
  have huu : u₁ = u₂ :=
    dmCartesianChartPoints_eq_of_surjective hX cart w hw v c φ α ψ β j u₁ u₂ hu
      (hfac φ hφ) (hfac ψ hψ)
  have h₃ : Spec.map (CommRingCat.ofHom f₁) = Spec.map (CommRingCat.ofHom f₂) :=
    (cancel_mono A.isoSpec.inv).1 huu
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₃)

/-- Evaluating global functions of a representable presheaf pulled back along a morphism. -/
private theorem globalFunctionsEquivOfIso_symm_appTop {A F : Scheme.{u}}
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (e : yoneda.obj A ≅ W) (χ : A ⟶ F) (ρ : W ⟶ yoneda.obj F)
    (hρ : yoneda.map χ = e.hom ≫ ρ) (b : Γ(F, ⊤)) :
    (globalFunctionsEquivOfIso e.symm).symm (χ.appTop.hom b) =
      globalFunctionsMap ρ ((representedGlobalSectionsEvaluation F).symm b) := by
  have h₁ := representedGlobalSectionsEvaluation_transport F A χ b
  rw [hρ] at h₁
  apply (globalFunctionsEquivOfIso e.symm).injective
  rw [RingEquiv.apply_symm_apply]
  refine Eq.trans ?_ (globalFunctionsEquivOfIso_apply _ _).symm
  have h₂ : globalFunctionsMap e.symm.inv
        (globalFunctionsMap ρ ((representedGlobalSectionsEvaluation F).symm b)) =
      (representedGlobalSectionsEvaluation A).symm (χ.appTop b) :=
    (globalFunctionsMap_comp_apply _ _ _).trans h₁
  rw [h₂, RingEquiv.apply_symm_apply]

/-- A relative derivation agreeing with the universal one on pulled-back functions agrees with
it on the global functions of an affine chart with affine charts in the two factors. -/
private theorem derivation_eq_on_affine_chart {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (_cart : IsTwoCartesian g p' p f)
    (D : PresheafOfModulesOfCommRing.Derivation'
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1.val
      (inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom)
    (h : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
      D.d (cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b))
    (Z : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
    (A : Scheme.{u}) [IsAffine A] (i : Z.V ≅ AlgSpace.ofScheme.obj A)
    (B : Scheme.{u}) [IsAffine B]
    (v : (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor.StrongTrans
      Y.toSchPseudofunctor) (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (sp : ((sectionPairFunctor g hY hY').obj ⟨AlgSpace.ofScheme.obj B, v, hv⟩).obj.obj (op Z))
    (E : Scheme.{u}) [IsAffine E]
    (c : (ofAlgSpace (AlgSpace.ofScheme.obj E)).toSchPseudofunctor.StrongTrans
      X'.toSchPseudofunctor) (hc : IsRepresentableWith (HoldsViaSome @Etale) c)
    (sq : ((sectionPairFunctor p' hX' hY').obj
      ⟨AlgSpace.ofScheme.obj E, c, hc⟩).obj.obj (op Z))
    (t : globalFunctions Z.V.obj) :
    D.d (((toSheafify (etaleTopology Y'.toSchPseudofunctor)
        (structurePresheaf Y'.toSchPseudofunctor)).app (op Z)).hom t) = (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
        (((toSheafify (etaleTopology Y'.toSchPseudofunctor)
        (structurePresheaf Y'.toSchPseudofunctor)).app (op Z)).hom t) := by
  let α' := (inducedEtaleRingedToposMorphism p' hX' hY').structureMap
  let Ω' := (sheafDifferentialPair α').1
  let d' := (sheafDifferentialPair α').2
  let J := etaleTopology Y'.toSchPseudofunctor
  let η := toSheafify J (structurePresheaf Y'.toSchPseudofunctor)
  change D.d ((η.app (op Z)).hom t) = d'.d ((η.app (op Z)).hom t)
  let eZ : yoneda.obj A ≅ Z.V.obj := (ObjectProperty.ι _).mapIso i.symm
  let κ := globalFunctionsEquivOfIso eZ.symm
  let τ : Γ(A, ⊤) →+* (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) :=
    (η.app (op Z)).hom.comp κ.symm.toRingHom
  let φ₀ : A ⟶ B := yoneda.preimage (eZ.hom ≫ sp.1.hom)
  let ψ₀ : A ⟶ E := yoneda.preimage (eZ.hom ≫ sq.1.hom)
  have hφ₀ : yoneda.map φ₀ = eZ.hom ≫ sp.1.hom := yoneda.map_preimage _
  have hψ₀ : yoneda.map ψ₀ = eZ.hom ≫ sq.1.hom := yoneda.map_preimage _
  let δ := D.d (X := op Z) - d'.d (X := op Z)
  have hδ : ∀ x, D.d (X := op Z) x = d'.d x → δ x = 0 := fun x hx => sub_eq_zero.2 hx
  have key : ∀ x : Γ(A, ⊤), δ (τ x) = 0 := by
    refine apply_eq_zero_of_unique_lifts τ δ ?_
      (Set.range φ₀.appTop.hom ∪ Set.range ψ₀.appTop.hom) ?_ ?_
    · intro a b
      change D.d (a * b) - d'.d (a * b) =
        a • (D.d b - d'.d b) + b • (D.d a - d'.d a)
      rw [D.d_mul, d'.d_mul, smul_sub, smul_sub]
      abel
    · rintro s (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · apply hδ
        change D.d ((η.app (op Z)).hom (κ.symm (φ₀.appTop.hom b))) =
          d'.d ((η.app (op Z)).hom (κ.symm (φ₀.appTop.hom b)))
        rw [globalFunctionsEquivOfIso_symm_appTop eZ φ₀ sp.1.hom hφ₀ b]
        obtain ⟨a, ha⟩ := dmCotangentPulledBack_of_sectionPair g hY hY'
          ⟨AlgSpace.ofScheme.obj B, v, hv⟩ Z sp
          ((representedGlobalSectionsEvaluation B).symm b)
        exact (congrArg D.d ha).symm.trans ((h _ Z a _).trans (congrArg d'.d ha))
      · apply hδ
        change D.d ((η.app (op Z)).hom (κ.symm (ψ₀.appTop.hom b))) =
          d'.d ((η.app (op Z)).hom (κ.symm (ψ₀.appTop.hom b)))
        rw [globalFunctionsEquivOfIso_symm_appTop eZ ψ₀ sq.1.hom hψ₀ b]
        let V₀ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj E, c, hc⟩
        let s₀ : (structurePresheaf X'.toSchPseudofunctor).obj (op V₀) :=
          (representedGlobalSectionsEvaluation E).symm b
        obtain ⟨r, hr⟩ := structureSheafRingMap_mem_range_structureMap p' hX' hY' V₀ Z
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor)).app (op V₀)).hom s₀) sq
        have h₁ := congrArg (fun m => m.hom.app (op Z) sq)
          (structureSheafRingMap_toSheafify_app p' hX' hY' V₀ s₀)
        have h₂ := sectionwiseValue_hom_app_apply p' hX' hY' V₀ s₀ (op Z) sq
        have h₃ : α'.hom.app (op Z) r = (η.app (op Z)).hom
            (globalFunctionsMap sq.1.hom s₀) := hr.trans (h₁.trans h₂)
        exact (congrArg D.d h₃).symm.trans ((D.d_app r).trans
          ((d'.d_app r).symm.trans (congrArg d'.d h₃)))
    · intro T _ π hπ f₁ f₂ hf₁ hf₂ hS
      let V₁ := etaleRestrict Z i.inv (iso_isEtaleSpaceHom i.symm)
      exact lifts_eq_of_agree hX _cart V₁.v V₁.isEtale v c φ₀
        (nonempty_schemeStackMap_iso eZ.hom sp.1.hom φ₀ hφ₀ v Z.v g sp.2) ψ₀
        (nonempty_schemeStackMap_iso eZ.hom sq.1.hom ψ₀ hψ₀ c Z.v p' sq.2)
        π hπ f₁ f₂ hf₁ hf₂ (fun b => hS _ (Or.inl ⟨b, rfl⟩))
        (fun b => hS _ (Or.inr ⟨b, rfl⟩))
  have h₄ := key (κ t)
  change δ ((η.app (op Z)).hom (κ.symm (κ t))) = 0 at h₄
  rw [κ.symm_apply_apply] at h₄
  exact sub_eq_zero.1 h₄

/-- In a 2-cartesian square, a `p'`-relative derivation into `Ω_{Y'/X'}` which agrees
with the universal one on functions pulled back from `Y` is the universal one. -/
@[blueprint "dm_relative_derivation_detection"]
theorem dmRelativeDerivationDetection {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (f : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom Y' Y)
    (_cart : IsTwoCartesian g p' p f)
    (D : PresheafOfModulesOfCommRing.Derivation'
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1.val
      (inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom)
    (h : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U))
      (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
      D.d (cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
          (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b)) :
    D = (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2 := by
  let α' := (inducedEtaleRingedToposMorphism p' hX' hY').structureMap
  let Ω' := (sheafDifferentialPair α').1
  let d' := (sheafDifferentialPair α').2
  let J := etaleTopology Y'.toSchPseudofunctor
  let η := toSheafify J (structurePresheaf Y'.toSchPseudofunctor)
  have hchart := derivation_eq_on_affine_chart hX hY hX' hY' _cart D h
  -- the sheaf condition
  have hall : ∀ (W : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
      (s : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op W)),
      D.d (X := op W) s = d'.d s := by
    intro W s
    obtain ⟨S₁, hS₁, h₁⟩ := dmEtale_affineTargetChart_sieve g hY hY' W
    obtain ⟨S₂, hS₂, h₂⟩ := dmEtale_affineTargetChart_sieve p' hX' hY' W
    let R : Sieve W := Sieve.generate fun Z f =>
      S₁ f ∧ S₂ f ∧ Presheaf.imageSieve η s f ∧ IsAffineEtaleObject Z
    have hR : R ∈ J W := by
      have hS := J.intersection_covering (J.intersection_covering hS₁ hS₂)
        (Presheaf.imageSieve_mem J η s)
      refine J.transitive hS R fun Z f hf => ?_
      refine J.superset_covering ?_ (affineEtale_coversByProperty Y'.toSchPseudofunctor Z)
      rintro Z' k ⟨Z₀, m, k₀, hZ₀, rfl⟩
      refine ⟨Z₀, m, k₀ ≫ f, ⟨S₁.downward_closed hf.1.1 k₀, S₂.downward_closed hf.1.2 k₀,
        (Presheaf.imageSieve η s).downward_closed hf.2 k₀, hZ₀⟩, (Category.assoc _ _ _).symm⟩
    have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u + 1})).1 Ω'.isSheaf)
        R hR).isSeparatedFor
    refine hsep.ext fun Z' f hf => ?_
    obtain ⟨Z, m, k, ⟨hk₁, hk₂, ⟨t, ht⟩, A, _, ⟨i⟩⟩, rfl⟩ := hf
    obtain ⟨B, _, v, hv, ⟨sp⟩⟩ := h₁ k hk₁
    obtain ⟨E, _, c, hc, ⟨sq⟩⟩ := h₂ k hk₂
    have hZ : Ω'.val.presheaf.map k.op (D.d s) = Ω'.val.presheaf.map k.op (d'.d s) := by
      change Ω'.val.map k.op (D.d s) = Ω'.val.map k.op (d'.d s)
      rw [← D.d_map, ← d'.d_map]
      have ht' : (η.app (op Z)).hom t =
          (structureSheafCommRing Y'.toSchPseudofunctor).obj.map k.op s := ht
      erw [← ht']
      exact hchart Z A i B v hv sp E c hc sq t
    change Ω'.val.presheaf.map (m ≫ k).op (D.d s) = Ω'.val.presheaf.map (m ≫ k).op (d'.d s)
    rw [op_comp, Functor.map_comp]
    exact congrArg (Ω'.val.presheaf.map m.op) hZ
  change D = d'
  clear_value d'
  obtain ⟨dD, _, _, _⟩ := D
  obtain ⟨dd, _, _, _⟩ := d'
  congr 1
  funext W
  exact AddMonoidHom.ext fun s => hall W.unop s

end HodgeAtoms
