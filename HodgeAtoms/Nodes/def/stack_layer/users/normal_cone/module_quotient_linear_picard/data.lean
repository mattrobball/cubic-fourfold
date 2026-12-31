module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.pullback_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_monoidal_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_ring_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_restriction_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_identity_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_restriction_strong_monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_picard_inverses_strict_commutativity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_restriction_coherence_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack

/-!
# The linear structure of a module quotient stack for the contracted product

The quotient stack of a morphism of modules, with the contracted product of torsors as tensor
product and pushforward along scalar multiplication as scalar functors, is a linear Picard stack.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

section Restriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (A B : Sheaf J AddCommGrpCat.{w}) (δ : A ⟶ B)

private theorem exists_sliceContractedRestriction {U V : C} (g : V ⟶ U) :
    ∃ F : @Functor.Monoidal _ _ (sliceContractedMonoidal J A B δ U) _ _
        (sliceContractedMonoidal J A B δ V) (QuotientObject.pullbackFunctor J A B δ g),
      ∀ (x y : sliceQuotientObjects J A B δ U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (@Functor.LaxMonoidal.μ _ _ (sliceContractedMonoidal J A B δ U) _ _
            (sliceContractedMonoidal J A B δ V) (QuotientObject.pullbackFunctor J A B δ g)
            F.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x)
            ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q) =
        sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q :=
  sliceRestrictionStrongMonoidal_of_laws J A B δ g
    (sliceContractedMonoidal J A B δ U) (sliceContractedSymmetric J A B δ U)
    (sliceContractedSection J A B δ U) (contractedProductSliceLaws J A B δ U)
    (sliceContractedMonoidal J A B δ V) (sliceContractedSymmetric J A B δ V)
    (sliceContractedSection J A B δ V) (contractedProductSliceLaws J A B δ V)

/-- The monoidal structure of the restriction of quotient objects to a smaller slice, for the
contracted products. -/
def sliceContractedRestriction {U V : C} (g : V ⟶ U) :
    @Functor.Monoidal _ _ (sliceContractedMonoidal J A B δ U) _ _
      (sliceContractedMonoidal J A B δ V) (QuotientObject.pullbackFunctor J A B δ g) :=
  Classical.choose (exists_sliceContractedRestriction J A B δ g)

/-- The tensor comparison of a restriction functor sends contracted sections to contracted
sections. -/
theorem sliceContractedRestriction_section {U V : C} (g : V ⟶ U)
    (x y : sliceQuotientObjects J A B δ U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
    (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    (@Functor.LaxMonoidal.μ _ _ (sliceContractedMonoidal J A B δ U) _ _
        (sliceContractedMonoidal J A B δ V) (QuotientObject.pullbackFunctor J A B δ g)
        (sliceContractedRestriction J A B δ g).toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
      (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x)
        ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q) =
    sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q :=
  Classical.choose_spec (exists_sliceContractedRestriction J A B δ g) x y W p q

/-- Any monoidal structure on the restriction functor of quotient objects along `g`, for the
contracted products over `U` and `V`, whose tensor comparison sends contracted sections to
contracted sections equals `sliceContractedRestriction`; in particular it is unique. -/
theorem sliceContractedRestriction_unique {U V : C} (g : V ⟶ U) :
    letI := sliceContractedMonoidal J A B δ U
    letI := sliceContractedMonoidal J A B δ V
    ∀ (hF : (QuotientObject.pullbackFunctor J A B δ g).Monoidal),
      (∀ (x y : sliceQuotientObjects J A B δ U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hF;
          (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x) ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q)) =
          sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q) →
      hF = sliceContractedRestriction J A B δ g := by
  letI := sliceContractedMonoidal J A B δ U
  letI := sliceContractedMonoidal J A B δ V
  intro hF hsec
  let eV := Classical.choose (contractedProductSliceLaws J A B δ V).1.2.2.2.1
  let eU := Classical.choose (contractedProductSliceLaws J A B δ U).1.2.2.2.1
  have ev_comp {S : C} {x y z : sliceQuotientObjects J A B δ S}
      (f : x ⟶ y) (h : y ⟶ z) (W : Over S) (p : x.torsor.sheaf.obj.obj (op W)) :
      (f ≫ h).toIso.hom.hom.hom.app (op W) p =
        h.toIso.hom.hom.hom.app (op W) (f.toIso.hom.hom.hom.app (op W) p) := rfl
  have ev_map {x y : sliceQuotientObjects J A B δ U} (f : x ⟶ y) (W : Over V)
      (p : ((QuotientObject.pullbackFunctor J A B δ g).obj x).torsor.sheaf.obj.obj (op W)) :
      ((QuotientObject.pullbackFunctor J A B δ g).map f).toIso.hom.hom.hom.app (op W) p =
        f.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) p := rfl
  have local_hom_ext {x y : sliceQuotientObjects J A B δ V}
      {f h : x ⟶ y}
      (S : ∀ W : Over V, Sieve W) (hS : ∀ W, S W ∈ (J.over V) W)
      (test : ∀ {W Z : Over V} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z),
          f.toIso.hom.hom.hom.app (op Z) p = h.toIso.hom.hom.hom.app (op Z) p) : f = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (f.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← f.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    rw [← ha, f.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  let locallyNonempty (x : sliceQuotientObjects J A B δ V)
      (W : Over V) : Sieve W :=
    Sieve.ofObjects (fun Z : {Z : Over V // Nonempty (x.torsor.sheaf.obj.obj (op Z))} => Z.val) W
  have tensor_hom_ext (x y : sliceQuotientObjects J A B δ V)
      {z : sliceQuotientObjects J A B δ V}
      {f h : x ⊗ y ⟶ z}
      (test : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        f.toIso.hom.hom.hom.app (op W) (sliceContractedSection J A B δ V x y W p q) =
          h.toIso.hom.hom.hom.app (op W) (sliceContractedSection J A B δ V x y W p q)) : f = h := by
    apply local_hom_ext (fun W => locallyNonempty x W ⊓ locallyNonempty y W)
      (fun W => (J.over V).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W))
    rintro W Z k ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨sliceContractedSection J A B δ V x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q),
      test Z _ _⟩
  have tensorV {x x' y y' : sliceQuotientObjects J A B δ V} (f : x ⟶ x') (h : y ⟶ y')
      (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      (f ⊗ₘ h).toIso.hom.hom.hom.app (op W) (sliceContractedSection J A B δ V x y W p q) =
        sliceContractedSection J A B δ V x' y' W (f.toIso.hom.hom.hom.app (op W) p)
          (h.toIso.hom.hom.hom.app (op W) q) :=
    (contractedProductSliceLaws J A B δ V).2.2 f h W p q
  have balanceU {x y : sliceQuotientObjects J A B δ U} (W : Over U)
      (a : (A.over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      sliceContractedSection J A B δ U x y W
          (abelianSheafToGrpSheafObjEquiv (A.over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (A.over U)
          (op W) (Multiplicative.ofAdd a) • sliceContractedSection J A B δ U x y W p q :=
    ((contractedProductSliceLaws J A B δ U).1.2.1
      x y W a p q).1
  have εeval : ∀ (hG : (QuotientObject.pullbackFunctor J A B δ g).Monoidal),
      (∀ (x y : sliceQuotientObjects J A B δ U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hG;
          (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x) ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q)) =
          sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q) →
      ∀ (Z : Over V),
        (letI := hG;
          (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom.toIso.hom.hom.hom.app (op Z)
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0)))) =
          (eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) := by
    intro hG hsecG Z
    letI := hG
    have hsecG' : ∀ (x y : sliceQuotientObjects J A B δ U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x) ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q) =
          sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q :=
      fun x y W p q => hsecG x y W p q
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op ((Over.map g).obj Z)))
      (((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (abelianSheafToGrpSheafObjEquiv (A.over U)
          (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) :
        (𝟙_ (sliceQuotientObjects J A B δ U)).torsor.sheaf.obj.obj (op ((Over.map g).obj Z)))
      (((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
        ((eV).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (A.over V)
            (op Z) (Multiplicative.ofAdd 0)))) :
        (𝟙_ (sliceQuotientObjects J A B δ U)).torsor.sheaf.obj.obj (op ((Over.map g).obj Z)))
    obtain ⟨a0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj Z))).surjective a
    obtain ⟨a1, rfl⟩ := Multiplicative.ofAdd.surjective a0
    have hunV : (λ_ ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U)))).hom.toIso.hom.hom.hom.app (op Z)
        (sliceContractedSection J A B δ V (𝟙_ (sliceQuotientObjects J A B δ V)) ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) Z
          ((eV).iso.hom.hom.hom.app (op Z)
            (abelianSheafToGrpSheafObjEquiv (A.over V)
              (op Z) (Multiplicative.ofAdd 0)))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (A.over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) :=
      (Classical.choose_spec (contractedProductSliceLaws J _ _
        δ V).1.2.2.2.1 _ Z _).1
    have hunU : (λ_ (𝟙_ (sliceQuotientObjects J A B δ U))).hom.toIso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (sliceContractedSection J A B δ U (𝟙_ (sliceQuotientObjects J A B δ U)) (𝟙_ (sliceQuotientObjects J A B δ U)) ((Over.map g).obj Z)
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (A.over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) :=
      (Classical.choose_spec (contractedProductSliceLaws J _ _
        δ U).1.2.2.2.1 _ _ _).1
    have hlu := (Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).left_unitality (𝟙_ (sliceQuotientObjects J A B δ U))
    have happly := congrArg (fun φ : 𝟙_ (sliceQuotientObjects J A B δ V) ⊗ (QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U)) ⟶
        (QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U)) =>
        φ.toIso.hom.hom.hom.app (op Z)
          (sliceContractedSection J A B δ V (𝟙_ (sliceQuotientObjects J A B δ V)) ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) Z
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0)))
            ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (A.over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))))) hlu
    have step1 : ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom ▷ (QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))).toIso.hom.hom.hom.app (op Z)
        (sliceContractedSection J A B δ V (𝟙_ (sliceQuotientObjects J A B δ V)) ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) Z
          ((eV).iso.hom.hom.hom.app (op Z)
            (abelianSheafToGrpSheafObjEquiv (A.over V)
              (op Z) (Multiplicative.ofAdd 0)))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) Z
          ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) := by
      have h := tensorV (f := (Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom)
        (h := 𝟙 ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U)))) Z
        ((eV).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (A.over V)
            (op Z) (Multiplicative.ofAdd 0)))
        ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (A.over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
      rw [← MonoidalCategory.tensorHom_id]
      exact h
    have step2 : ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).μIso (𝟙_ (sliceQuotientObjects J A B δ U)) (𝟙_ (sliceQuotientObjects J A B δ U))).hom.toIso.hom.hom.hom.app (op Z)
        (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))) Z
          ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        sliceContractedSection J A B δ U (𝟙_ (sliceQuotientObjects J A B δ U)) (𝟙_ (sliceQuotientObjects J A B δ U)) ((Over.map g).obj Z)
          ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) :=
      hsecG' _ _ Z _ _
    have step3 : ((QuotientObject.pullbackFunctor J A B δ g).map (λ_ (𝟙_ (sliceQuotientObjects J A B δ U))).hom).toIso.hom.hom.hom.app (op Z)
        (sliceContractedSection J A B δ U (𝟙_ (sliceQuotientObjects J A B δ U)) (𝟙_ (sliceQuotientObjects J A B δ U)) ((Over.map g).obj Z)
          ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((eV).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (A.over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (λ_ (𝟙_ (sliceQuotientObjects J A B δ U))).hom.toIso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (sliceContractedSection J A B δ U (𝟙_ (sliceQuotientObjects J A B δ U)) (𝟙_ (sliceQuotientObjects J A B δ U)) ((Over.map g).obj Z)
            ((Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
              ((eV).iso.hom.hom.hom.app (op Z)
                (abelianSheafToGrpSheafObjEquiv (A.over V)
                  (op Z) (Multiplicative.ofAdd 0))))
            ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (A.over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) :=
      ev_map _ _ _
    rw [hunV, ev_comp, ev_comp, step1, step2, step3, ← ha, balanceU,
      (λ_ (𝟙_ (sliceQuotientObjects J A B δ U))).hom.toIso.hom.map_smul, hunU] at happly
    have ha1 : a1 = 0 := by
      have h1 : abelianSheafToGrpSheafObjEquiv (A.over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd a1) =
          abelianSheafToGrpSheafObjEquiv (A.over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) := by
        apply Sheaf.Torsor.smul_left_injective ((QuotientObject.pullbackFunctor J A B δ g).obj (𝟙_ (sliceQuotientObjects J A B δ U))).torsor
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
        show _ • _ = _ • _
        have h0 : abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) •
            ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (A.over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) =
          ((eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) := by
          rw [show abelianSheafToGrpSheafObjEquiv (A.over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) = 1 from by
              simp only [ofAdd_zero, map_one]]
          exact one_smul _ _
        exact happly.symm.trans h0.symm
      have h2 := (abelianSheafToGrpSheafObjEquiv (A.over U)
        (op ((Over.map g).obj Z))).injective h1
      have h3 := congrArg Multiplicative.toAdd h2
      rw [toAdd_ofAdd, toAdd_ofAdd] at h3
      exact h3
    show (Functor.CoreMonoidal.ofLaxMonoidal (QuotientObject.pullbackFunctor J A B δ g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
        ((eV).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (A.over V)
            (op Z) (Multiplicative.ofAdd 0))) =
      (eU).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (abelianSheafToGrpSheafObjEquiv (A.over U)
          (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))
    rw [← ha, ha1, ofAdd_zero, map_one, one_smul]
  have hsecR : ∀ (x y : sliceQuotientObjects J A B δ U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (letI := sliceContractedRestriction J A B δ g;
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J A B δ V ((QuotientObject.pullbackFunctor J A B δ g).obj x) ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q)) =
        sliceContractedSection J A B δ U x y ((Over.map g).obj W) p q :=
    fun x y W p q => sliceContractedRestriction_section J A B δ g x y W p q
  have hμIsoHom : ∀ (x y : sliceQuotientObjects J A B δ U),
      (letI := hF; (Functor.Monoidal.μIso (QuotientObject.pullbackFunctor J A B δ g) x y).hom) =
        (letI := sliceContractedRestriction J A B δ g; (Functor.Monoidal.μIso (QuotientObject.pullbackFunctor J A B δ g) x y).hom) := by
    intro x y
    apply tensor_hom_ext ((QuotientObject.pullbackFunctor J A B δ g).obj x) ((QuotientObject.pullbackFunctor J A B δ g).obj y)
    intro W p q
    exact (hsec x y W p q).trans (hsecR x y W p q).symm
  have hεIsoHom : (letI := hF; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom) =
      (letI := sliceContractedRestriction J A B δ g; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom) := by
    apply local_hom_ext (locallyNonempty (𝟙_ (sliceQuotientObjects J A B δ V)))
      (fun W => (𝟙_ (sliceQuotientObjects J A B δ V)).torsor.coversTop W)
    rintro W Z k ⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z))
      ((eV).iso.hom.hom.hom.app (op Z)
        (abelianSheafToGrpSheafObjEquiv (A.over V)
          (op Z) (Multiplicative.ofAdd 0)))
      ((𝟙_ (sliceQuotientObjects J A B δ V)).torsor.sheaf.obj.map i.op p)
    obtain ⟨b0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) (op Z)).surjective b
    obtain ⟨b1, rfl⟩ := Multiplicative.ofAdd.surjective b0
    refine ⟨(𝟙_ (sliceQuotientObjects J A B δ V)).torsor.sheaf.obj.map i.op p, ?_⟩
    have hmsF : ∀ (a : (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z)))
        (r : (𝟙_ (sliceQuotientObjects J A B δ V)).torsor.sheaf.obj.obj (op Z)),
        (letI := hF; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.hom.hom.app (op Z) (a • r) =
          a • (letI := hF; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.hom.hom.app (op Z) r :=
      fun a r => (letI := hF; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.map_smul (op Z) a r
    have hmsR : ∀ (a : (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z)))
        (r : (𝟙_ (sliceQuotientObjects J A B δ V)).torsor.sheaf.obj.obj (op Z)),
        (letI := sliceContractedRestriction J A B δ g; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.hom.hom.app (op Z) (a • r) =
          a • (letI := sliceContractedRestriction J A B δ g; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.hom.hom.app (op Z) r :=
      fun a r => (letI := sliceContractedRestriction J A B δ g; (Functor.Monoidal.εIso (QuotientObject.pullbackFunctor J A B δ g)).hom).toIso.hom.map_smul (op Z) a r
    rw [← hb, hmsF, hmsR, εeval hF hsec Z, εeval (sliceContractedRestriction J A B δ g) hsecR Z]
  have hε : (letI := hF; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) =
      (letI := sliceContractedRestriction J A B δ g; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) :=
    hεIsoHom
  have hμ : (letI := hF; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g)) =
      (letI := sliceContractedRestriction J A B δ g; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g)) := by
    ext x y
    exact hμIsoHom x y
  have hη : ∀ (a b : (QuotientObject.pullbackFunctor J A B δ g).Monoidal),
      (letI := a; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) =
        (letI := b; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) →
      (letI := a; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) =
        (letI := b; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) := by
    intro a b hab
    have h1 : (letI := a;
        Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g) ≫ Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) = 𝟙 _ := by
      letI := a
      exact Functor.Monoidal.η_ε _
    have h2 : (letI := b;
        Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g) ≫ Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) = 𝟙 _ := by
      letI := b
      exact Functor.Monoidal.ε_η _
    calc (letI := a; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g))
        = (letI := a; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) ≫
            (letI := b; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) ≫
            (letI := b; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) := by
          rw [show (letI := b; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) ≫
                (letI := b; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) = 𝟙 _ from h2,
            Category.comp_id]
      _ = ((letI := a; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) ≫
            (letI := a; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g))) ≫
            (letI := b; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) := by
          rw [← Category.assoc, ← hab]
      _ = (letI := b; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) := by
          rw [show (letI := a; Functor.OplaxMonoidal.η (QuotientObject.pullbackFunctor J A B δ g)) ≫
                (letI := a; Functor.LaxMonoidal.ε (QuotientObject.pullbackFunctor J A B δ g)) = 𝟙 _ from h1,
            Category.id_comp]
  have hδ : ∀ (a b : (QuotientObject.pullbackFunctor J A B δ g).Monoidal),
      (∀ (x y : sliceQuotientObjects J A B δ U),
        (letI := a; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y) =
          (letI := b; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y)) →
      (letI := a; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g)) =
        (letI := b; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g)) := by
    intro a b hab
    ext x y
    have h1 : (letI := a;
        Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y ≫ Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y) = 𝟙 _ := by
      letI := a
      exact Functor.Monoidal.δ_μ _ _ _
    have h2 : (letI := b;
        Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y ≫ Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) = 𝟙 _ := by
      letI := b
      exact Functor.Monoidal.μ_δ _ _ _
    calc (letI := a; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y)
        = (letI := a; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) ≫
            (letI := b; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y) ≫
            (letI := b; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) := by
          rw [show (letI := b; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y) ≫
                (letI := b; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) = 𝟙 _ from h2,
            Category.comp_id]
      _ = ((letI := a; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) ≫
            (letI := a; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y)) ≫
            (letI := b; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) := by
          rw [← Category.assoc, ← hab x y]
      _ = (letI := b; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) := by
          rw [show (letI := a; Functor.OplaxMonoidal.δ (QuotientObject.pullbackFunctor J A B δ g) x y) ≫
                (letI := a; Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y) = 𝟙 _ from h1,
            Category.id_comp]
  exact Functor.Monoidal.ext hε hμ (hη hF (sliceContractedRestriction J A B δ g) hε)
    (hδ hF (sliceContractedRestriction J A B δ g) (fun x y => hμIsoHom x y))

end Restriction

/-- The linear Picard structure of the quotient stack of a morphism of modules: the tensor
product is the contracted product of torsors and the scalar functors are pushforward along scalar
multiplication. -/
@[blueprint "module_quotient_linear_picard_data"]
def moduleQuotientLinearPicard
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N) :
    StructureSheafLinearPicardStack J O
      (abelianQuotientStack J ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) := by
  classical
  let A := (SheafOfModules.toSheaf (ringCatSheaf O)).obj M
  let B := (SheafOfModules.toSheaf (ringCatSheaf O)).obj N
  let δ : A ⟶ B := (SheafOfModules.toSheaf (ringCatSheaf O)).map d
  -- the contracted-product section, unit trivialization and the unit/balanced laws
  let μc : ∀ c : C, letI := sliceContractedMonoidal J A B δ c
      ∀ (x y : sliceQuotientObjects J A B δ c) (W : Over c),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W) :=
    fun c => sliceContractedSection J A B δ c
  let data := fun c : C => contractedProductSliceLaws J A B δ c
  have unitData (c : C) := (data c).1.2.2.2.1
  let eUni := fun c => Classical.choose (unitData c)
  have unitLaw := fun c => Classical.choose_spec (unitData c)
  let hBal : ∀ c : C, letI := sliceContractedMonoidal J A B δ c
      ∀ (x y : sliceQuotientObjects J A B δ c) (W : Over c)
        (a : (A.over c).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μc c x y W (abelianSheafToGrpSheafObjEquiv (A.over c) (op W)
            (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A.over c) (op W) (Multiplicative.ofAdd a) •
            μc c x y W p q :=
    fun c => by
      letI := sliceContractedMonoidal J A B δ c
      intro x y W a p q
      exact ((data c).1.2.1 x y W a p q).1
  let hUni : ∀ c : C, letI := sliceContractedMonoidal J A B δ c
      ∀ (y : sliceQuotientObjects J A B δ c) (W : Over c)
        (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μc c _ y W ((eUni c).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over c) (op W)
              (Multiplicative.ofAdd 0))) q) = q :=
    fun c => by
      letI := sliceContractedMonoidal J A B δ c
      intro y W q
      exact (unitLaw c y W q).1
  letI : ∀ c : C, MonoidalCategory (sliceQuotientObjects J A B δ c) :=
    fun c => sliceContractedMonoidal J A B δ c
  letI : ∀ c : C, SymmetricCategory (sliceQuotientObjects J A B δ c) :=
    fun c => sliceContractedSymmetric J A B δ c
  let Fmon {U V : C} (g : V ⟶ U) := sliceContractedRestriction J A B δ g
  let ρfam {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U)) := scalarRestrictionIso d g s
  letI := @Fmon
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar d c s).Braided := moduleScalarBraided d
  have hyp_a : ∀ {U V : C} (g : V ⟶ U)
      (x y : sliceQuotientObjects J A B δ U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B δ g) x y).toIso.hom.hom.hom.app
          (op W)
          (μc V ((QuotientObject.pullbackFunctor J A B δ g).obj x)
            ((QuotientObject.pullbackFunctor J A B δ g).obj y) W p q) =
        μc U x y ((Over.map g).obj W) p q :=
    fun g => sliceContractedRestriction_section J A B δ g
  have hyp_b : ∀ {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
      (x : sliceQuotientObjects J A B δ U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      ((ρfam g s).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen d U s x ((Over.map g).obj W) p) =
        moduleScalarGen d V (O.obj.map g.op s)
          ((QuotientObject.pullbackFunctor J A B δ g).obj x) W p :=
    fun g s => scalarRestrictionIso_gen d g s
  have hCoh := quotientRestriction_coherence_monoidal_gen J δ
    (fun c => sliceContractedMonoidal J A B δ c) μc Fmon hyp_a
  let hZero (c : C) := moduleScalarZero d c (μc c) (eUni c) (hBal c) (hUni c)
  have hM (c : C) := moduleScalar_monoidal_laws d c (μc c) (eUni c) (hBal c) (hUni c) (by rfl)
  have hRing (c : C) := moduleScalar_ring_laws d c (μc c) (eUni c) (hBal c) (hUni c) (by rfl)
  have hRest := moduleScalar_restriction_laws d μc eUni hBal hUni (by rfl) Fmon ρfam hyp_a hyp_b
  exact
      { groupoid := fun c => by
          change IsGroupoid (sliceQuotientObjects J A B δ c)
          infer_instance
        isStack := abelianQuotientStack_isStack J A B δ
        monoidal := fun c => sliceContractedMonoidal J A B δ c
        symmetric := fun c => sliceContractedSymmetric J A B δ c
        tensorInvertible := fun c x => by
          have inverseLaw := slicePicardInversesStrictCommutativity_of_laws J A B δ c
            (sliceContractedMonoidal J A B δ c) (sliceContractedSymmetric J A B δ c)
            (μc c) (data c)
          obtain ⟨y, _, _, _, hne⟩ := inverseLaw.1 x
          exact ⟨y, hne⟩
        restrictionMonoidal := fun f => Fmon f.as.unop
        restrictionIdMonoidal := hCoh.1
        restrictionCompMonoidal := fun f g => hCoh.2 f g
        scalar := fun c s => moduleScalar d c s
        scalarMonoidal := fun c s => (moduleScalarBraided d c s).toMonoidal
        scalarBraided := fun c s => moduleScalarBraided d c s
        scalarMul := fun c s t => moduleScalarMul d c s t
        scalarAdd := fun c s t => moduleScalarAdd d c s t
        scalarOne := fun c => moduleScalarOne d c
        scalarZero := hZero
        scalarMulMonoidal := fun c s t => (hM c).1 s t
        scalarOneMonoidal := fun c => (hM c).2.1
        scalarAdd_unit := fun c s t => (hM c).2.2.1 s t
        scalarAdd_tensor := fun c s t x y => (hM c).2.2.2.1 s t x y
        scalarZero_unit := fun c => (hM c).2.2.2.2.1
        scalarZero_tensor := fun c x y => (hM c).2.2.2.2.2 x y
        mul_assoc := fun c s t r x => (hRing c).1 s t r x
        one_mul := fun c s x => (hRing c).2.1 s x
        mul_one := fun c s x => (hRing c).2.2.1 s x
        add_assoc := fun c s t r x => (hRing c).2.2.2.1 s t r x
        zero_add := fun c s x => (hRing c).2.2.2.2.1 s x
        add_zero := fun c s x => (hRing c).2.2.2.2.2.1 s x
        add_comm := fun c s t x => (hRing c).2.2.2.2.2.2.1 s t x
        mul_add := fun c s t r x => (hRing c).2.2.2.2.2.2.2.1 s t r x
        add_mul := fun c s t r x => (hRing c).2.2.2.2.2.2.2.2.1 s t r x
        mul_zero := fun c s x => (hRing c).2.2.2.2.2.2.2.2.2.1 s x
        zero_mul := fun c s x => (hRing c).2.2.2.2.2.2.2.2.2.2 s x
        scalarRestriction := fun f s => ρfam f s
        scalarRestrictionMonoidal := fun f s => hRest.1 f s
        restriction_mul := fun f s t x => hRest.2.1 _ _ f s t x
        restriction_add := fun f s t x => hRest.2.2.1 _ _ f s t x
        restriction_one := fun f x => hRest.2.2.2.1 _ _ f x
        restriction_zero := fun f x => hRest.2.2.2.2.1 _ _ f x
        restriction_id := fun c s x => hRest.2.2.2.2.2.1 c s x
        restriction_comp := fun f g s x => hRest.2.2.2.2.2.2 _ _ _ f g s x }

/-- The comparison between a functor followed by an identity functor and the identity functor
followed by the functor. -/
private def identityComparison {E E' : Type*} [Category* E] [Category* E'] (S : E ⥤ E') :
    S ⋙ 𝟭 E' ≅ 𝟭 E ⋙ S :=
  S.rightUnitor ≪≫ S.leftUnitor.symm

private theorem identityComparison_hom_app {E E' : Type*} [Category* E] [Category* E']
    (S : E ⥤ E') (x : E) : (identityComparison S).hom.app x = 𝟙 (S.obj x) :=
  Category.id_comp _

private theorem identityComparison_inv_app {E E' : Type*} [Category* E] [Category* E']
    (S : E ⥤ E') (x : E) : (identityComparison S).inv.app x = 𝟙 (S.obj x) :=
  Category.id_comp _

private theorem eq_comp_identities {E : Type*} [Category* E] {X Y : E} (m : X ⟶ Y)
    {a b : X ⟶ X} {c e : Y ⟶ Y} (ha : a = 𝟙 X) (hb : b = 𝟙 X) (hc : c = 𝟙 Y) (he : e = 𝟙 Y) :
    m = a ≫ b ≫ m ≫ c ≫ e := by
  subst ha hb hc he
  simp

private theorem eq_comp_identities₃ {E : Type*} [Category* E] {X Y : E} (m : X ⟶ Y)
    {a : X ⟶ X} {c e : Y ⟶ Y} (ha : a = 𝟙 X) (hc : c = 𝟙 Y) (he : e = 𝟙 Y) :
    m = a ≫ m ≫ c ≫ e := by
  subst ha hc he
  simp

private theorem eq_comp_identities₁ {E : Type*} [Category* E] {X Y : E} (m : X ⟶ Y)
    {a : X ⟶ X} (ha : a = 𝟙 X) : m = a ≫ m := by
  subst ha
  simp

section Chosen

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J RingCat.{w}} [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} O} (d : M ⟶ N)

/-- The chosen and the contracted monoidal structures of a restriction functor agree through the
comparison of the two tensor products. -/
private theorem restriction_identity_square {U V : C} (g : V ⟶ U)
    (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) :
    (@Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) V) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) V)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) V) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) V) (𝟭 _)
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) V).toMonoidal.toLaxMonoidal
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj x)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj y) ≫
      @Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) V) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) V)
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g)
        (quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d))
          g.op.toLoc).toLaxMonoidal x y :
      (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) V).tensorObj
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj x)
        ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj y) ⟶
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj
        ((Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U).tensorObj x y)) =
    @Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) V) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) V)
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g)
        (sliceContractedRestriction J _ _ ((SheafOfModules.toSheaf O).map d) g).toLaxMonoidal x y ≫
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).map
        (@Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (Classical.choose (abelianQuotientStack_picardStructure J _ _
            ((SheafOfModules.toSheaf O).map d)) U)
          (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U) (𝟭 _)
          (quotientPicardIdentityBraided _ _
            ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal x y) := by
  refine sliceContracted_hom_ext_of_local _ _
    (sliceQuotient_sections_local J _ _ _ V _) (sliceQuotient_sections_local J _ _ _ V _)
    (fun _ p => p) (fun _ q => q) fun W p q => ?_
  refine ((congrArg _ (quotientPicardIdentityBraided_section _ _ _ V _ _ W p q)).trans
    (quotientPicardRestriction_section d g x y W p q)).trans ?_
  exact ((congrArg _ (sliceContractedRestriction_section J _ _ _ g x y W p q)).trans
    (quotientPicardIdentityBraided_section _ _ _ U x y ((Over.map g).obj W) p q)).symm

/-- The chosen and the contracted monoidal structures of a scalar functor agree through the
comparison of the two tensor products. -/
private theorem scalar_identity_square (U : C) (s : O.obj.obj (op U))
    (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) :
    (@Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U) (𝟭 _)
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal
        ((moduleScalar d U s).obj x) ((moduleScalar d U s).obj y) ≫
      @Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U)
        (moduleScalar d U s) (scalarChosenBraided d U s).toMonoidal.toLaxMonoidal x y :
      (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U).tensorObj
        ((moduleScalar d U s).obj x) ((moduleScalar d U s).obj y) ⟶
      (moduleScalar d U s).obj ((Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U).tensorObj x y)) =
    @Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U)
        (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
        (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U)
        (moduleScalar d U s) (moduleScalarBraided d U s).toMonoidal.toLaxMonoidal x y ≫
      (moduleScalar d U s).map
        (@Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (Classical.choose (abelianQuotientStack_picardStructure J _ _
            ((SheafOfModules.toSheaf O).map d)) U)
          (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U) (𝟭 _)
          (quotientPicardIdentityBraided _ _
            ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal x y) := by
  refine sliceContracted_hom_ext_of_local _ _
    (sliceQuotient_sections_local J _ _ _ U x) (sliceQuotient_sections_local J _ _ _ U y)
    (fun W p => moduleScalarGen d U s x W p) (fun W q => moduleScalarGen d U s y W q)
    fun W p q => ?_
  have h₁ := scalarChosenBraided_spec d U s x y W p q 0 0
  have h₂ := (moduleScalarBraided_exists d U s).choose_spec.1 x y W p q 0 0
  simp only [ofAdd_zero, map_one, one_smul, add_zero] at h₁ h₂
  refine ((congrArg _ (quotientPicardIdentityBraided_section _ _ _ U _ _ W _ _)).trans
    h₁).trans ?_
  exact ((congrArg _ h₂).trans ((moduleScalar_map_gen d U s _ W _).trans
    (congrArg _ (quotientPicardIdentityBraided_section _ _ _ U x y W p q)))).symm

private theorem identity_naturality_id {E : Type*} [Category* E] {X Y : E} {a : X ⟶ Y}
    {b : Y ⟶ X} (h : a ≫ b = 𝟙 X) : 𝟙 X ≫ 𝟙 X = a ≫ b := by simp [h]

private theorem identity_naturality_comp {E E' : Type*} [Category* E] [Category* E'] (S : E' ⥤ E)
    {X : E} {Y : E'} {a : X ⟶ S.obj Y} {b : S.obj Y ⟶ X} (h : a ≫ b = 𝟙 X) :
    𝟙 X ≫ 𝟙 X = a ≫ (𝟙 (S.obj Y) ≫ 𝟙 (S.obj Y)) ≫ S.map (𝟙 Y ≫ 𝟙 Y) ≫ b := by simp [h]

/-- The comparison of a restriction functor of the quotient stack followed by the identity with the
identity followed by the restriction functor is monoidal from the chosen structure to the one of
the contracted product. -/
private theorem restriction_identityComparison_isMonoidal {U V : C} (f : V ⟶ U) :
    @NatTrans.IsMonoidal (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
      (Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d)) U)
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) V) _
      (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) V)
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f ⋙ 𝟭 _)
      (𝟭 _ ⋙ QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f)
      (identityComparison
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f)).hom
      (@Functor.LaxMonoidal.comp _ _ (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U) _ _
        (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) V) _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) V)
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f) (𝟭 _)
        (quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d))
          f.op.toLoc).toLaxMonoidal
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) V).toMonoidal.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp _ _ (Classical.choose (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d)) U) _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) U) _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) V) (𝟭 _)
        (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f)
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal
        (sliceContractedRestriction J _ _
          ((SheafOfModules.toSheaf O).map d) f).toLaxMonoidal) :=
  isMonoidal_identity_square _ _ _ _
    (quotientPicardIdentityBraided _ _ ((SheafOfModules.toSheaf O).map d) U).toMonoidal
    (quotientPicardIdentityBraided _ _ ((SheafOfModules.toSheaf O).map d) V).toMonoidal
    (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) f)
    (quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d)) f.op.toLoc)
    (sliceContractedRestriction J _ _ ((SheafOfModules.toSheaf O).map d) f)
    _ (identityComparison_hom_app _) (restriction_identity_square d f)

private theorem scalar_identityComparison_isMonoidal (U : C) (s : O.obj.obj (op U)) :
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d)) U
    @NatTrans.IsMonoidal (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
      (Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d)) U)
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
      (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U)
      (moduleScalar d U s ⋙ 𝟭 _) (𝟭 _ ⋙ moduleScalar d U s)
      (identityComparison (moduleScalar d U s)).hom
      (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) U) (moduleScalar d U s) (𝟭 _)
        (scalarChosenBraided d U s).toMonoidal.toLaxMonoidal
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp _ _ _ _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) U) _ _ (sliceContractedMonoidal J _ _
          ((SheafOfModules.toSheaf O).map d) U) (𝟭 _) (moduleScalar d U s)
        (quotientPicardIdentityBraided _ _
          ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal
        (moduleScalarBraided d U s).toMonoidal.toLaxMonoidal) :=
  isMonoidal_identity_square _ _ _ _
    (quotientPicardIdentityBraided _ _ ((SheafOfModules.toSheaf O).map d) U).toMonoidal
    (quotientPicardIdentityBraided _ _ ((SheafOfModules.toSheaf O).map d) U).toMonoidal
    (moduleScalar d U s) (scalarChosenBraided d U s).toMonoidal
    (moduleScalarBraided d U s).toMonoidal
    _ (identityComparison_hom_app _) (scalar_identity_square d U s)

end Chosen

section Pullback

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)

/-- The comparison of the chosen Picard structure of the quotient stack of a morphism of modules
with its linear structure for the contracted product: the underlying morphism is the identity and
the scalar functors are the same. -/
@[blueprint "module_quotient_picard_pullback_data"]
def quotientPicardPullbackData :
    LinearPicardPullbackData (moduleQuotientLinearPicard O d)
      (abelianQuotientStack J ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) where
  groupoid c := (moduleQuotientLinearPicard O d).groupoid c
  isStack := abelianQuotientStack_isStack J _ _ _
  monoidal c := Classical.choose (abelianQuotientStack_picardStructure J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) c
  symmetric c := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d))) c
  restrictionMonoidal f :=
    quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) f
  functor c := 𝟭 (sliceQuotientObjects J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)
  functorBraided c := quotientPicardIdentityBraided _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c
  naturality f := identityComparison (QuotientObject.pullbackFunctor J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f.as.unop)
  naturalityMonoidal f := restriction_identityComparison_isMonoidal d f.as.unop
  naturality_id c x := identity_naturality_id
    (E := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)
    (Cat.Hom.hom_inv_id_toNatTrans_app ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)).mapId ⟨op c⟩) x)
  naturality_comp {_ _ e} f g x := identity_naturality_comp
    (E := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) e)
    (QuotientObject.pullbackFunctor J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) g)
    (Cat.Hom.hom_inv_id_toNatTrans_app ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)).mapComp f.op.toLoc g.op.toLoc) x)
  isEquivalence c := inferInstanceAs
    (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)
      c)).IsEquivalence
  scalar c s := moduleScalar d c s
  scalarBraided c s := scalarChosenBraided d c s
  scalarIso c s := identityComparison (moduleScalar d c s)
  scalarIso_isMonoidal c s := scalar_identityComparison_isMonoidal d c s
  scalarIso_isMonoidal_braided c s := scalar_identityComparison_isMonoidal d c s
  scalarMul c s t := moduleScalarMul d c s t
  scalarMul_map c s t x := eq_comp_identities₃
    (E := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)
    ((moduleScalarMul d c s t).hom.app x) (identityComparison_hom_app _ x)
    ((congrArg (moduleScalar d c s).map (identityComparison_inv_app (moduleScalar d c t) x)).trans
      ((moduleScalar d c s).map_id _)) (identityComparison_inv_app _ _)
  scalarOne c := moduleScalarOne d c
  scalarOne_map c x := eq_comp_identities₁
    (E := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)
    ((moduleScalarOne d c).hom.app x) (identityComparison_hom_app _ x)
  scalarAdd c s t :=
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) c
    @transportAdd _ _ _ _ (𝟭 (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)) _ _
      _ (sliceContractedMonoidal J _ _ _ c)
      (quotientPicardIdentityBraided _ _ _ c).toMonoidal _ _ _ _ _ _
      (identityComparison (moduleScalar d c (s + t))) (identityComparison (moduleScalar d c s))
      (identityComparison (moduleScalar d c t)) ((moduleQuotientLinearPicard O d).scalarAdd c s t)
  scalarAdd_map c s t x :=
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) c
    @transportAdd_map _ _ _ _ (𝟭 (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)) _ _
      _ (sliceContractedMonoidal J _ _ _ c)
      (quotientPicardIdentityBraided _ _ _ c).toMonoidal _ _ _ _ _ _
      (identityComparison (moduleScalar d c (s + t))) (identityComparison (moduleScalar d c s))
      (identityComparison (moduleScalar d c t)) ((moduleQuotientLinearPicard O d).scalarAdd c s t) x
  scalarZero c :=
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) c
    @transportZero _ _ _ _ (𝟭 (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)) _ _
      _ (sliceContractedMonoidal J _ _ _ c)
      (quotientPicardIdentityBraided _ _ _ c).toMonoidal _ _
      (identityComparison (moduleScalar d c 0)) ((moduleQuotientLinearPicard O d).scalarZero c)
  scalarZero_map c x :=
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) c
    @transportZero_map _ _ _ _ (𝟭 (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) c)) _ _
      _ (sliceContractedMonoidal J _ _ _ c)
      (quotientPicardIdentityBraided _ _ _ c).toMonoidal _ _
      (identityComparison (moduleScalar d c 0)) ((moduleQuotientLinearPicard O d).scalarZero c) x
  scalarRestriction f s := scalarRestrictionIso d f s
  scalarRestriction_map {c e} f s x := eq_comp_identities
    (E := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) e)
    ((scalarRestrictionIso d f s).hom.app x) (Category.id_comp _)
    ((congrArg (QuotientObject.pullbackFunctor J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f).map
        (identityComparison_hom_app (moduleScalar d c s) x)).trans (CategoryTheory.Functor.map_id _ _))
    ((congrArg (moduleScalar d e (O.obj.map f.op s)).map (Category.id_comp _)).trans
      (CategoryTheory.Functor.map_id _ _)) (identityComparison_inv_app _ _)

/-- The linear Picard structure of the quotient stack of a morphism of modules for its chosen
Picard structure. -/
@[blueprint "module_quotient_chosen_linear_picard"]
def quotientPicardLinear :
    StructureSheafLinearPicardStack J O
      (abelianQuotientStack J ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) :=
  (quotientPicardPullbackData O d).linearPicardPullback

end Pullback

end HodgeAtoms.Stack
