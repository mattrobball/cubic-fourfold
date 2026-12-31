module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity.braided_unique
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity.sum_unique
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity_sum_contracted
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity_braided_contracted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_carrier_map.api

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- Multiplication by a section commutes with the restriction of a module map to a slice. -/
theorem sliceSMul_comm (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) ≫
        _root_.SheafOfModules.sliceSMul N U s =
      _root_.SheafOfModules.sliceSMul M U s ≫
        (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) := by
  ext W (m : M.val.obj (op W.unop.left))
  change (O.obj.map W.unop.hom.op s) • ((δ.val.app (op W.unop.left)).hom m) =
    (δ.val.app (op W.unop.left)).hom ((O.obj.map W.unop.hom.op s) • m)
  exact ((δ.val.app (op W.unop.left)).hom.map_smul _ m).symm

/-- On the underlying sheaf of abelian groups over the slice at `U`,
multiplication by `s * t` is multiplication by `t` followed by multiplication by `s`. -/
theorem sliceSMul_mul (M : SheafOfModules.{w} O) (U : C) (s t : O.obj.obj (op U)) :
    _root_.SheafOfModules.sliceSMul M U (s * t) =
      _root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s := by
  ext W (m : M.val.obj (op W.unop.left))
  change (O.obj.map W.unop.hom.op (s * t)) • m =
    (O.obj.map W.unop.hom.op s) • ((O.obj.map W.unop.hom.op t) • m)
  rw [map_mul, mul_smul]

/-- Multiplication by one is the identity. -/
theorem sliceSMul_one (M : SheafOfModules.{w} O) (U : C) :
    _root_.SheafOfModules.sliceSMul M U (1 : O.obj.obj (op U)) = 𝟙 _ := by
  ext W (m : M.val.obj (op W.unop.left))
  change (O.obj.map W.unop.hom.op (1 : O.obj.obj (op U))) • m = m
  rw [map_one, one_smul]

/-- On the underlying abelian sheaf restricted to the slice at `U`, multiplication by a sum of
sections is the sum of the corresponding endomorphisms. -/
theorem sliceSMul_add (M : SheafOfModules.{w} O) (U : C) (s t : O.obj.obj (op U)) :
    _root_.SheafOfModules.sliceSMul M U (s + t) =
      _root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t := by
  ext W (m : M.val.obj (op W.unop.left))
  change (O.obj.map W.unop.hom.op (s + t)) • m =
    (O.obj.map W.unop.hom.op s) • m + (O.obj.map W.unop.hom.op t) • m
  rw [map_add, add_smul]

/-- Multiplication by zero is the zero map. -/
theorem sliceSMul_zero (M : SheafOfModules.{w} O) (U : C) :
    _root_.SheafOfModules.sliceSMul M U (0 : O.obj.obj (op U)) = 0 := by
  ext W (m : M.val.obj (op W.unop.left))
  change (O.obj.map W.unop.hom.op (0 : O.obj.obj (op U))) • m = 0
  rw [map_zero, zero_smul]

/-- Pushforwards along equal chain maps are equal. -/
theorem QuotientObject.pushforward_congr {K : GrothendieckTopology C}
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (h₀ : φ₀ = ψ₀) (h₁ : φ₁ = ψ₁)
    (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ ψ₁ = ψ₀ ≫ d') :
    QuotientObject.pushforward φ₀ φ₁ c = QuotientObject.pushforward ψ₀ ψ₁ c' := by
  subst h₀ h₁
  rfl

variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The scalar endofunctor of `s ∈ O(U)` on the fibre at `U`: pushforward along multiplication
by `s`. -/
@[blueprint "module_scalar_data"]
def moduleScalar (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
      sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U :=
  QuotientObject.pushforward (J := J.over U) (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)

/-- The class `[p, 0]` in the scalar pushforward of `x` of a section `p` of `x`. -/
def moduleScalarGen (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((moduleScalar δ U s).obj x).torsor.sheaf.obj.obj (op W) :=
  (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
    (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p

/-- The characterizing property of the braided structure of a scalar endofunctor: its tensor
comparison sends the contracted section of generator images to the image of the contracted
section, with additive scalar shifts. -/
theorem moduleScalarBraided_exists (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
    ∃! F : (moduleScalar δ U s).Braided,
      ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W)
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q) := by
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
  have h := QuotientObject.pushforward_local_additive_braided_contracted
    (d := (SheafOfModules.toSheaf O).map δ) (d' := (SheafOfModules.toSheaf O).map δ) U
    (_root_.SheafOfModules.sliceSMul M U s) 0
    (_root_.SheafOfModules.sliceSMul N U s) 0 (sliceSMul_comm δ U s) (by simp)
  refine ⟨Classical.choose h, Classical.choose_spec h, fun F hF => ?_⟩
  refine QuotientObject.pushforward_local_additive_braided_unique U
    (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U)
    _ _ _ F (Classical.choose h) ?_
  intro x y W p q
  have h1 := hF x y W p q 0 0
  have h2 := Classical.choose_spec h x y W p q 0 0
  simp only [ofAdd_zero, map_one, one_smul] at h1 h2
  exact h1.trans h2.symm

/-- The braided structure of the scalar endofunctor, uniquely determined by local additivity
(`QuotientObject.pushforward_local_additive_braided_unique`). -/
abbrev moduleScalarBraided (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
    (moduleScalar δ U s).Braided :=
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
  (moduleScalarBraided_exists δ U s).choose

/-- The product comparison `h(st) ≅ h(t) ⋙ h(s)`. -/
@[no_expose] def moduleScalarMul (δ : M ⟶ N) (U : C) (s t : O.obj.obj (op U)) :
    moduleScalar δ U (s * t) ≅ moduleScalar δ U t ⋙ moduleScalar δ U s :=
  eqToIso (QuotientObject.pushforward_congr (sliceSMul_mul M U s t) (sliceSMul_mul N U s t) _
      (by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc, sliceSMul_comm δ U s,
        Category.assoc])) ≪≫
    (@Classical.choose _ _ (Classical.choose_spec
      (QuotientObject.pushforward_coherence (J := J.over U))))
      (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U t)
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
      (sliceSMul_comm δ U s)

/-- The unit comparison `h(1) ≅ 𝟭`. -/
@[no_expose] def moduleScalarOne (δ : M ⟶ N) (U : C) :
    moduleScalar δ U (1 : O.obj.obj (op U)) ≅ 𝟭 _ :=
  eqToIso (QuotientObject.pushforward_congr (sliceSMul_one M U) (sliceSMul_one N U) _
      (by simp)) ≪≫
    (@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U)))
      ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ))

/-- Associativity of the product comparison `h(st) ≅ h(t) ⋙ h(s)`: conjunct 1 of
`module_scalar_ring_laws`. -/
theorem moduleScalar_mul_assoc_conjunct (δ : M ⟶ N) (U : C) :
    ∀ (s t r : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U (s * t) r).hom.app x ≫
        (moduleScalarMul δ U s t).hom.app ((moduleScalar δ U r).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.mul_assoc s t r)) ≫
        (moduleScalarMul δ U s (t * r)).hom.app x ≫
        (moduleScalar δ U s).map ((moduleScalarMul δ U t r).hom.app x) := by
  have key := Classical.choose_spec (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
  have transport_c : ∀ {A B A' B' A'' B'' : Sheaf (J.over U) AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
      {φ₀ φ₀' : A ⟶ A'} {φ₁ φ₁' : B ⟶ B'} {ψ₀ ψ₀' : A' ⟶ A''} {ψ₁ ψ₁' : B' ⟶ B''}
      (hφ₀ : φ₀ = φ₀') (hφ₁ : φ₁ = φ₁') (hψ₀ : ψ₀ = ψ₀') (hψ₁ : ψ₁ = ψ₁')
      (comm : d ≫ φ₁ = φ₀ ≫ d') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
      (comm₂ : d ≫ φ₁' = φ₀' ≫ d') (comm₂' : d' ≫ ψ₁' = ψ₀' ≫ d''),
      eqToIso (QuotientObject.pushforward_congr (congrArg₂ (· ≫ ·) hφ₀ hψ₀)
          (congrArg₂ (· ≫ ·) hφ₁ hψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])
          (by rw [← Category.assoc, comm₂, Category.assoc, comm₂', Category.assoc])) ≪≫
          Classical.choose (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over U)))
            φ₀' φ₁' comm₂ ψ₀' ψ₁' comm₂' =
        Classical.choose (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over U)))
            φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
          Functor.isoWhiskerRight
            (eqToIso (QuotientObject.pushforward_congr hφ₀ hφ₁ comm comm₂)) _ ≪≫
          Functor.isoWhiskerLeft _
            (eqToIso (QuotientObject.pushforward_congr hψ₀ hψ₁ comm' comm₂')) := by
    intro A B A' B' A'' B'' d d' d'' φ₀ φ₀' φ₁ φ₁' ψ₀ ψ₀' ψ₁ ψ₁' hφ₀ hφ₁ hψ₀ hψ₁
      comm comm' comm₂ comm₂'
    subst hφ₀
    subst hφ₁
    subst hψ₀
    subst hψ₁
    simp
  intro s t r x
  have hassoc := key.1 (_root_.SheafOfModules.sliceSMul M U r)
    (_root_.SheafOfModules.sliceSMul N U r) (sliceSMul_comm δ U r)
    (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
    (sliceSMul_comm δ U t)
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
    (sliceSMul_comm δ U s)
  have ta := transport_c (hφ₀ := (sliceSMul_mul M U t r).symm)
    (hφ₁ := (sliceSMul_mul N U t r).symm) (hψ₀ := rfl) (hψ₁ := rfl)
    (comm := by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U t, Category.assoc])
    (comm' := sliceSMul_comm δ U s) (comm₂ := sliceSMul_comm δ U (t * r))
    (comm₂' := sliceSMul_comm δ U s)
  have tb := transport_c (hφ₀ := rfl) (hφ₁ := rfl)
    (hψ₀ := (sliceSMul_mul M U s t).symm) (hψ₁ := (sliceSMul_mul N U s t).symm)
    (comm := sliceSMul_comm δ U r)
    (comm' := by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
    (comm₂ := sliceSMul_comm δ U r) (comm₂' := sliceSMul_comm δ U (s * t))
  have eqPre : ∀ {F G H I : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (h : F = G) (h₂ : G = H) (h' : F = H) {α : H ≅ I},
      eqToIso h' ≪≫ α = eqToIso h ≪≫ eqToIso h₂ ≪≫ α := by
    intro F G H I h h₂ h' α
    cases h
    cases h₂
    cases h'
    rfl
  have eqToIso_self : ∀ {F : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U ⥤
        sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U} (h : F = F),
      eqToIso h = Iso.refl F := by
    intro F h
    cases h
    rfl
  have comm_triple_r : (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) ≫
        (_root_.SheafOfModules.sliceSMul N U r ≫
          (_root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s)) =
      (_root_.SheafOfModules.sliceSMul M U r ≫
          (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s)) ≫
        (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) := by
    ext W (m : M.val.obj (op W.unop.left))
    change (O.obj.map W.unop.hom.op s) • ((O.obj.map W.unop.hom.op t) •
        ((O.obj.map W.unop.hom.op r) • ((δ.val.app (op W.unop.left)).hom m))) =
      (δ.val.app (op W.unop.left)).hom ((O.obj.map W.unop.hom.op s) •
        ((O.obj.map W.unop.hom.op t) • ((O.obj.map W.unop.hom.op r) • m)))
    simp only [map_smul]
  have comm_triple_l : (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) ≫
        ((_root_.SheafOfModules.sliceSMul N U r ≫ _root_.SheafOfModules.sliceSMul N U t) ≫
          _root_.SheafOfModules.sliceSMul N U s) =
      ((_root_.SheafOfModules.sliceSMul M U r ≫ _root_.SheafOfModules.sliceSMul M U t) ≫
          _root_.SheafOfModules.sliceSMul M U s) ≫
        (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ) := by
    ext W (m : M.val.obj (op W.unop.left))
    change (O.obj.map W.unop.hom.op s) • ((O.obj.map W.unop.hom.op t) •
        ((O.obj.map W.unop.hom.op r) • ((δ.val.app (op W.unop.left)).hom m))) =
      (δ.val.app (op W.unop.left)).hom ((O.obj.map W.unop.hom.op s) •
        ((O.obj.map W.unop.hom.op t) • ((O.obj.map W.unop.hom.op r) • m)))
    simp only [map_smul]
  let PR := QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U r)
    (_root_.SheafOfModules.sliceSMul N U r) (sliceSMul_comm δ U r)
  let PT := QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U t)
    (_root_.SheafOfModules.sliceSMul N U t) (sliceSMul_comm δ U t)
  let PS := QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)
  let PUSHTS := QuotientObject.pushforward
    (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s)
    (by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
  let PTR := QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U (t * r))
    (_root_.SheafOfModules.sliceSMul N U (t * r)) (sliceSMul_comm δ U (t * r))
  let PTSL := QuotientObject.pushforward
    (_root_.SheafOfModules.sliceSMul M U r ≫ _root_.SheafOfModules.sliceSMul M U t ≫
      _root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U r ≫ _root_.SheafOfModules.sliceSMul N U t ≫
      _root_.SheafOfModules.sliceSMul N U s) comm_triple_l
  let PTSR := QuotientObject.pushforward
    (_root_.SheafOfModules.sliceSMul M U r ≫
      (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s))
    (_root_.SheafOfModules.sliceSMul N U r ≫
      (_root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s))
    comm_triple_r
  let C5 := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U r) (_root_.SheafOfModules.sliceSMul N U r)
    (sliceSMul_comm δ U r) (_root_.SheafOfModules.sliceSMul M U (s * t))
    (_root_.SheafOfModules.sliceSMul N U (s * t)) (sliceSMul_comm δ U (s * t))
  let C4 := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
    (sliceSMul_comm δ U t) (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)
  let C2 := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U r) (_root_.SheafOfModules.sliceSMul N U r)
    (sliceSMul_comm δ U r) (_root_.SheafOfModules.sliceSMul M U t)
    (_root_.SheafOfModules.sliceSMul N U t) (sliceSMul_comm δ U t)
  let C3 := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U r) (_root_.SheafOfModules.sliceSMul N U r)
    (sliceSMul_comm δ U r)
    (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s)
    (by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
  let C1 := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U r ≫ _root_.SheafOfModules.sliceSMul M U t)
    (_root_.SheafOfModules.sliceSMul N U r ≫ _root_.SheafOfModules.sliceSMul N U t)
    (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U t, Category.assoc])
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
    (sliceSMul_comm δ U s)
  let C1' := Classical.choose (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
    (_root_.SheafOfModules.sliceSMul M U (t * r)) (_root_.SheafOfModules.sliceSMul N U (t * r))
    (sliceSMul_comm δ U (t * r)) (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)
  let hE1 := QuotientObject.pushforward_congr (sliceSMul_mul M U (s * t) r)
    (sliceSMul_mul N U (s * t) r) (sliceSMul_comm δ U ((s * t) * r))
    (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U (s * t), Category.assoc])
  let hAC := QuotientObject.pushforward_congr
    ((sliceSMul_mul M U (s * t) r).trans
      (congrArg₂ (· ≫ ·) rfl (sliceSMul_mul M U s t)))
    ((sliceSMul_mul N U (s * t) r).trans
      (congrArg₂ (· ≫ ·) rfl (sliceSMul_mul N U s t)))
    (sliceSMul_comm δ U ((s * t) * r)) comm_triple_r
  let hC := QuotientObject.pushforward_congr
    (congrArg₂ (· ≫ ·) rfl (sliceSMul_mul M U s t).symm)
    (congrArg₂ (· ≫ ·) rfl (sliceSMul_mul N U s t).symm)
    comm_triple_r
    (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U (s * t), Category.assoc])
  let hD := QuotientObject.pushforward_congr (sliceSMul_mul M U s t).symm
    (sliceSMul_mul N U s t).symm
    (by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc,
      sliceSMul_comm δ U s, Category.assoc]) (sliceSMul_comm δ U (s * t))
  let hE2 := QuotientObject.pushforward_congr (sliceSMul_mul M U s t)
    (sliceSMul_mul N U s t) (sliceSMul_comm δ U (s * t))
    (by rw [← Category.assoc, sliceSMul_comm δ U t, Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
  let hE4 := QuotientObject.pushforward_congr (sliceSMul_mul M U t r)
    (sliceSMul_mul N U t r) (sliceSMul_comm δ U (t * r))
    (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U t, Category.assoc])
  let hE3 := QuotientObject.pushforward_congr (sliceSMul_mul M U s (t * r))
    (sliceSMul_mul N U s (t * r)) (sliceSMul_comm δ U (s * (t * r)))
    (by rw [← Category.assoc, sliceSMul_comm δ U (t * r), Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
  let hB := QuotientObject.pushforward_congr (sliceSMul_mul M U t r).symm
    (sliceSMul_mul N U t r).symm
    (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc,
      sliceSMul_comm δ U t, Category.assoc]) (sliceSMul_comm δ U (t * r))
  let hAD := QuotientObject.pushforward_congr
    ((sliceSMul_mul M U (s * t) r).trans
      ((congrArg₂ (· ≫ ·) rfl (sliceSMul_mul M U s t)).trans
        (Category.assoc _ _ _).symm))
    ((sliceSMul_mul N U (s * t) r).trans
      ((congrArg₂ (· ≫ ·) rfl (sliceSMul_mul N U s t)).trans
        (Category.assoc _ _ _).symm))
    (sliceSMul_comm δ U ((s * t) * r)) comm_triple_l
  let hAssocP : PTSL = PTSR := by
    show QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U r ≫ _root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U r ≫ _root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s) comm_triple_l = QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U r ≫ (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s)) (_root_.SheafOfModules.sliceSMul N U r ≫ (_root_.SheafOfModules.sliceSMul N U t ≫ _root_.SheafOfModules.sliceSMul N U s)) comm_triple_r
    rfl
  let h2B := QuotientObject.pushforward_congr
    (congrArg₂ (· ≫ ·) (sliceSMul_mul M U t r).symm rfl)
    (congrArg₂ (· ≫ ·) (sliceSMul_mul N U t r).symm rfl)
    comm_triple_l
    (by rw [← Category.assoc, sliceSMul_comm δ U (t * r), Category.assoc,
      sliceSMul_comm δ U s, Category.assoc])
  let EQE1 : moduleScalar δ U ((s * t) * r) ≅ QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U r ≫ _root_.SheafOfModules.sliceSMul M U (s * t)) (_root_.SheafOfModules.sliceSMul N U r ≫ _root_.SheafOfModules.sliceSMul N U (s * t)) (by rw [← Category.assoc, sliceSMul_comm δ U r, Category.assoc, sliceSMul_comm δ U (s * t), Category.assoc]) := eqToIso hE1
  let EQAC : moduleScalar δ U ((s * t) * r) ≅ PTSR := eqToIso hAC
  let EQC := eqToIso hC
  let EQD := eqToIso hD
  let EQE2 := eqToIso hE2
  let EQE3 : moduleScalar δ U (s * (t * r)) ≅ QuotientObject.pushforward (_root_.SheafOfModules.sliceSMul M U (t * r) ≫ _root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U (t * r) ≫ _root_.SheafOfModules.sliceSMul N U s) (by rw [← Category.assoc, sliceSMul_comm δ U (t * r), Category.assoc, sliceSMul_comm δ U s, Category.assoc]) := eqToIso hE3
  let EQE4 := eqToIso hE4
  let EQB := eqToIso hB
  let EQREFLR := eqToIso (QuotientObject.pushforward_congr rfl rfl
    (sliceSMul_comm δ U r) (sliceSMul_comm δ U r))
  let EQREFLS := eqToIso (QuotientObject.pushforward_congr rfl rfl
    (sliceSMul_comm δ U s) (sliceSMul_comm δ U s))
  let EQAD : moduleScalar δ U ((s * t) * r) ≅ PTSL := eqToIso hAD
  let EQASSOC := eqToIso hAssocP
  let EQA := eqToIso h2B
  let EQM := eqToIso (congrArg (moduleScalar δ U) (_root_.mul_assoc s t r))
  let ASSOCISO := Functor.associator PR PT PS
  have s5small : Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
      Functor.isoWhiskerLeft PR EQD ≪≫ Functor.isoWhiskerLeft PR EQE2 ≪≫
      Functor.isoWhiskerLeft PR C4 =
    Functor.isoWhiskerLeft PR (EQD ≪≫ EQE2) ≪≫ Functor.isoWhiskerLeft PR C4 := by
    rw [show EQREFLR = Iso.refl _ from eqToIso_self _,
      Functor.isoWhiskerRight_refl, Iso.refl_trans]
    exact (Iso.trans_assoc _ _ _).symm.trans
      (congrArg (· ≪≫ Functor.isoWhiskerLeft PR C4)
        (Functor.isoWhiskerLeft_trans PR EQD EQE2).symm)
  have s6small : Functor.isoWhiskerLeft PR (EQD ≪≫ EQE2) ≪≫
      Functor.isoWhiskerLeft PR C4 = Functor.isoWhiskerLeft PR C4 := by
    rw [show EQD ≪≫ EQE2 = Iso.refl _ from
      (eqToIso_trans _ _).trans (eqToIso_self _),
      Functor.isoWhiskerLeft_refl, Iso.refl_trans]
  have s10small : Functor.isoWhiskerRight C2 PS =
      Functor.isoWhiskerRight EQB PS ≪≫ Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS := by
    rw [← Functor.isoWhiskerRight_trans,
      ← Iso.trans_assoc,
      show EQB ≪≫ EQE4 = Iso.refl _ from
        (eqToIso_trans _ _).trans (eqToIso_self _), Iso.refl_trans]
  have s13small : Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
      Functor.isoWhiskerLeft PTR EQREFLS ≪≫
      Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS := by
    rw [show EQREFLS = Iso.refl _ from eqToIso_self _,
      Functor.isoWhiskerLeft_refl, Iso.refl_trans]
  have s15core : EQAD ≪≫ EQA = EQM ≪≫ EQE3 :=
    (eqToIso_trans _ _).trans (eqToIso_trans _ _).symm
  have s2core : EQAC ≪≫ EQC ≪≫ C5 = EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
      Functor.isoWhiskerLeft PR EQD := congrArg (EQAC ≪≫ ·) tb
  have s1core : EQE1 ≪≫ C5 = EQAC ≪≫ EQC ≪≫ C5 := eqPre hAC hC hE1
  have s12core : EQE1 ≪≫ C5 = EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
      Functor.isoWhiskerLeft PR EQD := s1core.trans s2core
  have hiso : (moduleScalarMul δ U (s * t) r) ≪≫
      Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) =
    eqToIso (congrArg (moduleScalar δ U) (_root_.mul_assoc s t r)) ≪≫
      (moduleScalarMul δ U s (t * r)) ≪≫
      Functor.isoWhiskerRight (moduleScalarMul δ U t r) (moduleScalar δ U s) := by
    as_aux_lemma =>
      have st1 : (EQE1 ≪≫ C5) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) =
        (EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) :=
        congrArg (· ≪≫ _) s12core
      have st2a : (EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) =
        EQAC ≪≫ ((C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t)) :=
        Iso.trans_assoc _ _ _
      have st2b : EQAC ≪≫ ((C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t)) =
        EQAC ≪≫ (C3 ≪≫ ((Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t))) :=
        congrArg (EQAC ≪≫ ·) (Iso.trans_assoc _ _ _)
      have st2c : EQAC ≪≫ (C3 ≪≫ ((Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t))) =
        EQAC ≪≫ C3 ≪≫ (Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          ((Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t))) :=
        congrArg (fun η => EQAC ≪≫ C3 ≪≫ η) (Iso.trans_assoc _ _ _)
      have st2d : EQAC ≪≫ C3 ≪≫ (Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          ((Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t))) =
        EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) EQE2 ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        congrArg (fun η => EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD ≪≫ η)
          (Functor.isoWhiskerLeft_trans (moduleScalar δ U r) EQE2 C4)
      have st2 : (EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) =
        EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) EQE2 ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        st2a.trans (st2b.trans (st2c.trans st2d))
      have st3 : EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerRight EQREFLR PUSHTS ≪≫
          Functor.isoWhiskerLeft PR EQD ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) EQE2 ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
        EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerLeft PR (EQD ≪≫ EQE2) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        congrArg (fun η => EQAC ≪≫ C3 ≪≫ η) s5small
      have st4 : EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerLeft PR (EQD ≪≫ EQE2) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
        EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        congrArg (fun η => EQAC ≪≫ C3 ≪≫ η) s6small
      have st5 : EQAC ≪≫ C3 ≪≫ Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
          (EQAC ≪≫ C3) ≪≫ Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        (Iso.trans_assoc _ _ _).symm
      have st6 : (EQAC ≪≫ C3) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
        (EQAD ≪≫ EQASSOC ≪≫ C3) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        congrArg (· ≪≫ Functor.isoWhiskerLeft (moduleScalar δ U r) C4)
          (eqPre hAD hAssocP hAC)
      have st7 : (EQAD ≪≫ EQASSOC ≪≫ C3) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
        EQAD ≪≫ EQASSOC ≪≫ C3 ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 :=
        Iso.trans_assoc _ _ _
      have st8 : EQAD ≪≫ EQASSOC ≪≫ C3 ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) C4 =
        EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight C2 PS ≪≫ ASSOCISO :=
        congrArg (EQAD ≪≫ ·) hassoc.symm
      have st9 : EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight C2 PS ≪≫ ASSOCISO =
          EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight C2 PS :=
        congrArg (fun η => EQAD ≪≫ C1 ≪≫ η)
          (by rw [show ASSOCISO = Iso.refl _ from rfl, Iso.trans_refl])
      have st10 : EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight C2 PS =
          EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS :=
        congrArg (fun η => EQAD ≪≫ C1 ≪≫ η) s10small
      have st11 : EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
        EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerLeft PTR EQREFLS ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS :=
        congrArg (fun η => EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫ η)
          s13small
      have st12 : EQAD ≪≫ C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerLeft PTR EQREFLS ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
        EQAD ≪≫ (C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerLeft PTR EQREFLS) ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS := by
        simp only [Iso.trans_assoc]
      have st13 : EQAD ≪≫ (C1 ≪≫ Functor.isoWhiskerRight EQB PS ≪≫
          Functor.isoWhiskerLeft PTR EQREFLS) ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
        EQAD ≪≫ ((EQA ≪≫ C1') ≪≫ Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS) :=
        congrArg (fun η => EQAD ≪≫ η ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS) ta.symm
      have st14 : EQAD ≪≫ ((EQA ≪≫ C1') ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS) =
        ((EQAD ≪≫ EQA) ≪≫ C1') ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS := by
        simp only [Iso.trans_assoc]
      have st15 : ((EQAD ≪≫ EQA) ≪≫ C1') ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
        ((EQM ≪≫ EQE3) ≪≫ C1') ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS :=
        congrArg (· ≪≫ Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS)
          (congrArg (· ≪≫ C1') s15core)
      have st16 : ((EQM ≪≫ EQE3) ≪≫ C1') ≪≫
          Functor.isoWhiskerRight (EQE4 ≪≫ C2) PS =
        eqToIso (congrArg (moduleScalar δ U) (_root_.mul_assoc s t r)) ≪≫
          (moduleScalarMul δ U s (t * r)) ≪≫
          Functor.isoWhiskerRight (moduleScalarMul δ U t r) (moduleScalar δ U s) := by
        rw [Iso.trans_assoc, Iso.trans_assoc]
        simp only [moduleScalarMul, moduleScalar, Iso.trans_assoc]
        rfl
      exact (rfl : (moduleScalarMul δ U (s * t) r) ≪≫
        Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t) =
          (EQE1 ≪≫ C5) ≪≫
          Functor.isoWhiskerLeft (moduleScalar δ U r) (moduleScalarMul δ U s t)).trans
        (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans
          (st7.trans (st8.trans (st9.trans (st10.trans (st11.trans (st12.trans
          (st13.trans (st14.trans (st15.trans st16)))))))))))))))
  have happ := congrArg (fun η => η.hom.app x) hiso
  simp at happ
  exact happ

/-- The unit laws of the product comparison: conjuncts 2 and 3 of
`module_scalar_ring_laws`. -/
theorem moduleScalar_unit_conjuncts (δ : M ⟶ N) (U : C) :
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U 1 s).hom.app x ≫ (moduleScalarOne δ U).hom.app ((moduleScalar δ U s).obj x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.one_mul s))) ∧
    (∀ (s : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarMul δ U s 1).hom.app x ≫ (moduleScalar δ U s).map ((moduleScalarOne δ U).hom.app x) =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.mul_one s))) := by
  have key := Classical.choose_spec (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))
  have transport_c : ∀ {A B A' B' A'' B'' : Sheaf (J.over U) AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
      {φ₀ φ₀' : A ⟶ A'} {φ₁ φ₁' : B ⟶ B'} {ψ₀ ψ₀' : A' ⟶ A''} {ψ₁ ψ₁' : B' ⟶ B''}
      (hφ₀ : φ₀ = φ₀') (hφ₁ : φ₁ = φ₁') (hψ₀ : ψ₀ = ψ₀') (hψ₁ : ψ₁ = ψ₁')
      (comm : d ≫ φ₁ = φ₀ ≫ d') (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
      (comm₂ : d ≫ φ₁' = φ₀' ≫ d') (comm₂' : d' ≫ ψ₁' = ψ₀' ≫ d''),
      eqToIso (QuotientObject.pushforward_congr (congrArg₂ (· ≫ ·) hφ₀ hψ₀)
          (congrArg₂ (· ≫ ·) hφ₁ hψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])
          (by rw [← Category.assoc, comm₂, Category.assoc, comm₂', Category.assoc])) ≪≫
          Classical.choose (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over U)))
            φ₀' φ₁' comm₂ ψ₀' ψ₁' comm₂' =
        Classical.choose (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over U)))
            φ₀ φ₁ comm ψ₀ ψ₁ comm' ≪≫
          Functor.isoWhiskerRight
            (eqToIso (QuotientObject.pushforward_congr hφ₀ hφ₁ comm comm₂)) _ ≪≫
          Functor.isoWhiskerLeft _
            (eqToIso (QuotientObject.pushforward_congr hψ₀ hψ₁ comm' comm₂')) := by
    intro A B A' B' A'' B'' d d' d'' φ₀ φ₀' φ₁ φ₁' ψ₀ ψ₀' ψ₁ ψ₁' hφ₀ hφ₁ hψ₀ hψ₁
      comm comm' comm₂ comm₂'
    subst hφ₀
    subst hφ₁
    subst hψ₀
    subst hψ₁
    simp only [eqToIso_refl, Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl,
      Iso.refl_trans, Iso.trans_refl]
  refine ⟨fun s x => ?_, fun s x => ?_⟩
  · have t := transport_c (hφ₀ := rfl) (hφ₁ := rfl) (hψ₀ := sliceSMul_one M U)
      (hψ₁ := sliceSMul_one N U) (comm := sliceSMul_comm δ U s)
      (comm' := sliceSMul_comm δ U 1) (comm₂ := sliceSMul_comm δ U s) (comm₂' := by simp)
    have u := (key.2.1 (_root_.SheafOfModules.sliceSMul M U s)
      (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)).2
    have happT := congrArg (fun η => η.hom.app x) t
    have happU := congrArg (fun η => η.hom.app x) u
    simp only [moduleScalarMul, moduleScalarOne, moduleScalar, Iso.trans_hom, eqToIso.hom,
      eqToHom_app, eqToHom_refl, NatTrans.comp_app, NatTrans.id_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_hom_app, Functor.map_id, Functor.map_comp, Category.assoc,
      Category.comp_id, Category.id_comp] at happT happU ⊢
    simp at happT happU ⊢
    nth_rewrite 2 [← Category.assoc]
    rw [← happT]
    nth_rewrite 1 [Category.assoc]
    rw [happU]
    simp only [eqToHom_trans, Category.comp_id]
  · have t := transport_c (hφ₀ := sliceSMul_one M U) (hφ₁ := sliceSMul_one N U)
      (hψ₀ := rfl) (hψ₁ := rfl) (comm := sliceSMul_comm δ U 1)
      (comm' := sliceSMul_comm δ U s) (comm₂ := by simp) (comm₂' := sliceSMul_comm δ U s)
    have u := (key.2.1 (_root_.SheafOfModules.sliceSMul M U s)
      (_root_.SheafOfModules.sliceSMul N U s) (sliceSMul_comm δ U s)).1
    have happT := congrArg (fun η => η.hom.app x) t
    have happU := congrArg (fun η => η.hom.app x) u
    simp only [moduleScalarMul, moduleScalarOne, moduleScalar, Iso.trans_hom, eqToIso.hom,
      eqToHom_app, eqToHom_refl, NatTrans.comp_app, NatTrans.id_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_hom_app, Functor.map_id, Functor.map_comp, Category.assoc,
      Category.comp_id, Category.id_comp] at happT happU ⊢
    simp at happT happU ⊢
    nth_rewrite 2 [← Category.assoc]
    rw [← happT]
    nth_rewrite 1 [Category.assoc]
    rw [happU]
    simp only [eqToHom_trans, Category.comp_id]

/-- The sum comparison `h(s + t) ≅ h(s) ⊗ h(t)` for the concrete contracted-product
monoidal structure `sliceContractedMonoidal` (from `contractedProductMonoidal`), uniquely
determined by local additivity (`QuotientObject.pushforward_local_additive_sum_unique`). -/
@[no_expose] def moduleScalarAdd (δ : M ⟶ N) (U : C) (s t : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    moduleScalar δ U (s + t) ≅
      (moduleScalar δ U s).prod' (moduleScalar δ U t) ⋙ tensor _ :=
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  have huniq : ∃! e : QuotientObject.pushforward
        (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
        (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
          sliceSMul_comm δ U t]) ≅
        (moduleScalar δ U s).prod' (moduleScalar δ U t) ⋙ tensor _,
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
        (e.inv.app x).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
          abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s +
                _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p := by
    have h := QuotientObject.pushforward_local_additive_sum_contracted
      (d := (SheafOfModules.toSheaf O).map δ) (d' := (SheafOfModules.toSheaf O).map δ) U
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U t)
      (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U s) (sliceSMul_comm δ U t)
    refine ⟨Classical.choose h, Classical.choose_spec h, fun e he => ?_⟩
    refine QuotientObject.pushforward_local_additive_sum_unique U
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      _ _ _ _ _ _ e (Classical.choose h) ?_
    intro x W p
    have h1 := he x W p 0 0
    have h2 := Classical.choose_spec h x W p 0 0
    simp only [ofAdd_zero, map_one, one_smul] at h1 h2
    exact h1.trans h2.symm
  eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t) _
      (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
        sliceSMul_comm δ U t])) ≪≫
    huniq.choose

/-- Commutativity of the sum comparison: conjunct 7 of `module_scalar_ring_laws`. -/
theorem moduleScalar_add_comm_conjunct (δ : M ⟶ N) (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
    ∀ (s t : O.obj.obj (op U)) (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U),
    (moduleScalarAdd δ U s t).hom.app x ≫
        (β_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)).hom =
      eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) (_root_.add_comm s t)) ≫
        (moduleScalarAdd δ U t s).hom.app x := by
  intro s t x
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
  have hEqPush : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (h₀ : φ₀ = ψ₀) (h₁ : φ₁ = ψ₁)
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ ψ₁ = ψ₀ ≫ d')
      (x : QuotientObject (J.over U) A B d) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app x).toIso.hom.hom.hom.app
          (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p := by
    intro A B A' B' d d' φ₀ ψ₀ φ₁ ψ₁ h₀ h₁ c c' x W p
    subst h₀
    subst h₁
    rfl
  have hEqAddComm : ∀ {a b : O.obj.obj (op U)} (h : a = b)
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x) h)).toIso.hom.hom.hom.app
          (op W) (moduleScalarGen δ U a x W p) =
        moduleScalarGen δ U b x W p := by
    intro a b h x W p
    cases h
    rfl
  have hAddInv : ∀ (s t : O.obj.obj (op U))
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W))
      (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
      ((moduleScalarAdd δ U s t).inv.app x).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
            (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
        abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M U (s + t)))).hom.app (op W) p := by
    intro s t x W p ν ν'
    have huniq : ∃! e : QuotientObject.pushforward
          (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
          (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t]) ≅
          (moduleScalar δ U s).prod' (moduleScalar δ U t) ⋙ tensor _,
        ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W))
          (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
          (e.inv.app x).toIso.hom.hom.hom.app (op W)
              (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
                (abelianSheafToGrpSheafObjEquiv
                    (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
                  (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                    (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
                (abelianSheafToGrpSheafObjEquiv
                    (((SheafOfModules.toSheaf O).obj M).over U) (op W)
                    (Multiplicative.ofAdd ν') •
                  (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                    (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
            abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over U) (op W)
                (Multiplicative.ofAdd (ν + ν')) •
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M U s +
                  _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p := by
      have h := QuotientObject.pushforward_local_additive_sum_contracted
        (d := (SheafOfModules.toSheaf O).map δ) (d' := (SheafOfModules.toSheaf O).map δ) U
        (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U t)
        (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U t)
        (sliceSMul_comm δ U s) (sliceSMul_comm δ U t)
      refine ⟨Classical.choose h, Classical.choose_spec h, fun e he => ?_⟩
      refine QuotientObject.pushforward_local_additive_sum_unique U
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        _ _ _ _ _ _ e (Classical.choose h) ?_
      intro x W p
      have h1 := he x W p 0 0
      have h2 := Classical.choose_spec h x W p 0 0
      simp only [ofAdd_zero, map_one, one_smul] at h1 h2
      exact h1.trans h2.symm
    have hspec := (Classical.choose_spec huniq).1 x W p ν ν'
    have hAddEq : moduleScalarAdd δ U s t =
        eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t)
            (sliceSMul_add N U s t) _
            (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
              sliceSMul_comm δ U t])) ≪≫
          Classical.choose huniq := rfl
    rw [hAddEq]
    show ((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
            (sliceSMul_comm δ U (s + t))
            (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
              sliceSMul_comm δ U t]))).inv.app x).toIso.hom.hom.hom.app (op W)
        (((Classical.choose huniq).inv.app x).toIso.hom.hom.hom.app (op W) (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
            (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p))) = (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M U (s + t)))).hom.app (op W) p)
    rw [hspec]
    trans (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
      (((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
            (sliceSMul_comm δ U (s + t))
            (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
              sliceSMul_comm δ U t]))).inv.app x).toIso.hom.hom.hom.app (op W) ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s +
                _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)))
    · exact ((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
            (sliceSMul_comm δ U (s + t))
            (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
              sliceSMul_comm δ U t]))).inv.app x).toIso.hom.map_smul _ _ _
    · exact congrArg (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf O).obj M).over U) (op W)
        (Multiplicative.ofAdd (ν + ν')) • ·)
        (hEqPush (sliceSMul_add M U s t).symm (sliceSMul_add N U s t).symm
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t]) (sliceSMul_comm δ U (s + t)) x W p)
  have hAddHom : ∀ (s t : O.obj.obj (op U))
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((moduleScalarAdd δ U s t).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U (s + t) x W p) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
          (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p) := by
    intro s t x W p
    have key := hAddInv s t x W p 0 0
    simp only [ofAdd_zero, map_one, one_smul, add_zero] at key
    have key' : ((moduleScalarAdd δ U s t).inv.app x).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
          (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p)) =
      moduleScalarGen δ U (s + t) x W p := key
    rw [← key']
    have hcomp0 := congrArg (fun η => η.app x) ((moduleScalarAdd δ U s t).inv_hom_id)
    have hcomp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
          (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p))) hcomp0
    simp only [NatTrans.comp_app, NatTrans.id_app] at hcomp
    exact hcomp
  apply QuotientIso.ext
  apply Iso.ext
  refine CategoryTheory.Sheaf.Torsor.hom_ext_of_coversTop
    (I := {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))})
    (Y := fun i => i.val)
    (x.torsor.coversTop)
    (fun i => moduleScalarGen δ U (s + t) x i.val (Classical.choice i.property))
    ?_
  intro i
  have hlaws := contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj M)
    ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
  obtain ⟨⟨-, -, -, -, -, hbraidL⟩, -, -⟩ := hlaws
  have hbraid := hbraidL ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x) i.val
    (moduleScalarGen δ U s x i.val (Classical.choice i.property))
    (moduleScalarGen δ U t x i.val (Classical.choice i.property))
  show ((β_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)).hom.toIso.hom.hom.hom.app
        (op i.val)
        (((moduleScalarAdd δ U s t).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ U (s + t) x i.val (Classical.choice i.property)))) =
      (((moduleScalarAdd δ U t s).hom.app x).toIso.hom.hom.hom.app (op i.val)
        ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
            (_root_.add_comm s t))).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ U (s + t) x i.val (Classical.choice i.property))))
  calc ((β_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)).hom.toIso.hom.hom.hom.app
        (op i.val)
        (((moduleScalarAdd δ U s t).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ U (s + t) x i.val (Classical.choice i.property)))) =
      (β_ ((moduleScalar δ U s).obj x) ((moduleScalar δ U t).obj x)).hom.toIso.hom.hom.hom.app
        (op i.val)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ i.val
          (moduleScalarGen δ U s x i.val (Classical.choice i.property))
          (moduleScalarGen δ U t x i.val (Classical.choice i.property))) :=
      congrArg (fun u => (β_ ((moduleScalar δ U s).obj x)
          ((moduleScalar δ U t).obj x)).hom.toIso.hom.hom.hom.app (op i.val) u)
        (hAddHom s t x i.val (Classical.choice i.property))
    _ = sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ i.val
          (moduleScalarGen δ U t x i.val (Classical.choice i.property))
          (moduleScalarGen δ U s x i.val (Classical.choice i.property)) := hbraid
    _ = ((moduleScalarAdd δ U t s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          (moduleScalarGen δ U (t + s) x i.val (Classical.choice i.property)) :=
      (hAddHom t s x i.val (Classical.choice i.property)).symm
    _ = ((moduleScalarAdd δ U t s).hom.app x).toIso.hom.hom.hom.app (op i.val)
          ((eqToHom (congrArg (fun a => (moduleScalar δ U a).obj x)
              (_root_.add_comm s t))).toIso.hom.hom.hom.app (op i.val)
            (moduleScalarGen δ U (s + t) x i.val (Classical.choice i.property))) :=
      congrArg (fun u => ((moduleScalarAdd δ U t s).hom.app x).toIso.hom.hom.hom.app
          (op i.val) u)
        (hEqAddComm (_root_.add_comm s t) x i.val (Classical.choice i.property)).symm

/-- The scalar functor sends the generator class of a section to the generator class of its
image under the morphism. -/
theorem moduleScalar_map_gen (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U))
    {x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
    (f : x ⟶ y) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((moduleScalar δ U s).map f).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U s x W p) =
      moduleScalarGen δ U s y W (f.toIso.hom.hom.hom.app (op W) p) := by
  have hmap : ((moduleScalar δ U s).map f).toIso.hom =
      f.pushforwardCarrierMap (_root_.SheafOfModules.sliceSMul M U s) := by
    exact QuotientObject.pushforward_map_hom (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
      (sliceSMul_comm δ U s) f
  have hkey := QuotientIso.pushforwardCarrierMap_toMap (J := J.over U)
    (_root_.SheafOfModules.sliceSMul M U s) f
  rw [hmap]
  change (f.pushforwardCarrierMap (_root_.SheafOfModules.sliceSMul M U s)).hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p) =
    (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W)
      (f.toIso.hom.hom.hom.app (op W) p)
  exact congrArg (fun k => k.hom.app (op W) p) hkey

/-- The identification of scalar functors at two equal sections sends generator classes to
generator classes. -/
theorem moduleScalar_eqToHom_gen (δ : M ⟶ N) (U : C)
    {a b : O.obj.obj (op U)} (h : a = b)
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToHom (congrArg (fun c => (moduleScalar δ U c).obj x) h)).toIso.hom.hom.hom.app
        (op W)) (moduleScalarGen δ U a x W p) =
      moduleScalarGen δ U b x W p := by
  subst h
  rfl

/-- The inverse of the sum comparison evaluated on a contracted section of generator classes. -/
theorem moduleScalarAdd_inv_gen (δ : M ⟶ N) (U : C)
    (s t : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W))
    (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)) :
    ((moduleScalarAdd δ U s t).inv.app x).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
          (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
      abelianSheafToGrpSheafObjEquiv
          (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M U (s + t)))).hom.app (op W) p := by
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  have hEqPush : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (h₀ : φ₀ = ψ₀) (h₁ : φ₁ = ψ₁)
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ ψ₁ = ψ₀ ≫ d')
      (x : QuotientObject (J.over U) A B d) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app x).toIso.hom.hom.hom.app
          (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p := by
    intro A B A' B' d d' φ₀ ψ₀ φ₁ ψ₁ h₀ h₁ c c' x W p
    subst h₀
    subst h₁
    rfl
  have huniq : ∃! e : QuotientObject.pushforward
        (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
        (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
          sliceSMul_comm δ U t]) ≅
        (moduleScalar δ U s).prod' (moduleScalar δ U t) ⋙ tensor _,
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
        (e.inv.app x).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W)
                  (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
          abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W)
              (Multiplicative.ofAdd (ν + ν')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s +
                _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p := by
    have h := QuotientObject.pushforward_local_additive_sum_contracted
      (d := (SheafOfModules.toSheaf O).map δ) (d' := (SheafOfModules.toSheaf O).map δ) U
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U t)
      (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U s) (sliceSMul_comm δ U t)
    refine ⟨Classical.choose h, Classical.choose_spec h, fun e he => ?_⟩
    refine QuotientObject.pushforward_local_additive_sum_unique U
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      _ _ _ _ _ _ e (Classical.choose h) ?_
    intro x W p
    have h1 := he x W p 0 0
    have h2 := Classical.choose_spec h x W p 0 0
    simp only [ofAdd_zero, map_one, one_smul] at h1 h2
    exact h1.trans h2.symm
  have hspec := (Classical.choose_spec huniq).1 x W p ν ν'
  have hAddEq : moduleScalarAdd δ U s t =
      eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t)
          (sliceSMul_add N U s t) _
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t])) ≪≫
        Classical.choose huniq := rfl
  rw [hAddEq]
  show ((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
          (sliceSMul_comm δ U (s + t))
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t]))).inv.app x).toIso.hom.hom.hom.app (op W)
      (((Classical.choose huniq).inv.app x).toIso.hom.hom.hom.app (op W)
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
          (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
          (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p))) =
    (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U (s + t)))).hom.app (op W) p)
  rw [hspec]
  trans (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
    (((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
          (sliceSMul_comm δ U (s + t))
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t]))).inv.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U s +
          _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)))
  · exact ((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t) (sliceSMul_add N U s t)
          (sliceSMul_comm δ U (s + t))
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t]))).inv.app x).toIso.hom.map_smul _ _ _
  · exact congrArg (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj M).over U) (op W)
      (Multiplicative.ofAdd (ν + ν')) • ·)
      (hEqPush (sliceSMul_add M U s t).symm (sliceSMul_add N U s t).symm
        (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
          sliceSMul_comm δ U t]) (sliceSMul_comm δ U (s + t)) x W p)

/-- The inverse tensor comparison of a scalar functor on contracted sections of generator
classes. -/
theorem moduleScalarBraided_δ_gen (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
    letI : ∀ s : O.obj.obj (op U), (moduleScalar δ U s).Braided := moduleScalarBraided δ U
    ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (Functor.OplaxMonoidal.δ (moduleScalar δ U s) x y).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U s (x ⊗ y) W
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) =
        sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
          ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y) W
          (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q) := by
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map δ) U
  letI : ∀ s : O.obj.obj (op U), (moduleScalar δ U s).Braided := moduleScalarBraided δ U
  intro x y W p q
  let F := moduleScalarBraided δ U s
  have hspec := (moduleScalarBraided_exists δ U s).choose_spec.1 x y W p q 0 0
  simp only [ofAdd_zero, map_one, one_smul, map_zero, zero_add, add_zero] at hspec
  change (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (moduleScalar δ U s) F.toOplaxMonoidal x y).toIso.hom.hom.hom.app
      (op W) (moduleScalarGen δ U s (x ⊗ y) W
        (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U x y W p q)) =
    sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
      ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y) W
      (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q)
  simp only [moduleScalarGen]
  rw [← hspec]
  have hμδ := F.μ_δ x y
  have hcomp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U
        ((moduleScalar δ U s).obj x) ((moduleScalar δ U s).obj y) W
        (moduleScalarGen δ U s x W p) (moduleScalarGen δ U s y W q))) hμδ
  exact hcomp

end HodgeAtoms.Stack
