module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_effective_descent.carrier_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_effective_descent.torsor_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_effective_descent.toB_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_effective_descent.coherence_commutation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- Every descent datum of quotient objects `[B/A]` along a covering sieve is effective. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.effective_descent"]
theorem abelianQuotientStack_essSurj_of_sieve : ∀ {S : C} (R : Sieve S) (hR : R ∈ J S),
    ((abelianQuotientStack J A B d).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).EssSurj := by
  intro S R hR
  refine ⟨fun D => ?_⟩
  obtain ⟨carrier, carrierIso, comparison, hcompEq, hcompCompat, hcmpHom⟩ :=
    abelianQuotientStack_essSurj_carrierDescent J A B d R hR D
  obtain ⟨act, hact, -⟩ := descendActionAndTorsorConditions J A R hR carrier
    (fun f => (D.obj f).torsor) carrierIso comparison hcompEq hcompCompat
  rcases hact with ⟨hmap, hzero, hadd, hequiv, hprops⟩
  obtain ⟨hfree, htrans, hnonempt⟩ := hprops act ⟨hmap, hzero, hadd, hequiv⟩
  obtain ⟨P, hP, hμ⟩ := abelianQuotientStack_essSurj_torsorDescent
    J A B d R hR D carrier carrierIso comparison hcompEq hcompCompat
    act hmap hzero hadd hequiv hfree htrans hnonempt
  subst hP
  choose μ hμhom hμeq using hμ
  have hμhom' : ∀ i, (μ i).hom.hom = (carrierIso i).hom := by
    intro i
    have h := hμhom i
    simp only [eqToHom_refl] at h
    exact h
  have carrierIso_equivariant : ∀ (f : R.arrows.category) (W : Over f.obj.left)
      (a : (A.over f.obj.left).obj.obj (op W))
      (p : (Torsor.pullback J A f.obj.hom P).sheaf.obj.obj (op W)),
      (carrierIso f).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
            (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W)
            (Multiplicative.ofAdd a) •
          (carrierIso f).hom.hom.app (op W) p := by
    intro f W a p
    rw [← hμhom' f]
    exact hμeq f W a p
  obtain ⟨toB, toBnat, toBeq, toBloc⟩ := abelianQuotientStack_essSurj_toBDescent
    J A B d R hR D P carrierIso carrierIso_equivariant comparison hcompEq hcompCompat hcmpHom
  let M : sliceQuotientObjects J A B d S := ⟨P, toB, toBnat, toBeq⟩
  have eComp : ∀ (i : R.arrows.category) (X : Over i.obj.left)
      (p : (Torsor.pullback J A i.obj.hom P).sheaf.obj.obj (op X)),
      (D.obj i).toB X ((μ i).hom.hom.hom.app (op X) p) =
        ((QuotientObject.pullback J A B d i.obj.hom M).toB X p) := by
    intro i X p
    show (D.obj i).toB X ((μ i).hom.hom.hom.app (op X) p) =
      toB ((Over.map i.obj.hom).obj X) p
    rw [hμhom' i]
    exact (toBloc i X p).symm
  have eCompInv : ∀ (i : R.arrows.category) (X : Over i.obj.left)
      (q : (D.obj i).torsor.sheaf.obj.obj (op X)),
      ((QuotientObject.pullback J A B d i.obj.hom M).toB X
          ((μ i).inv.hom.hom.app (op X) q)) =
        (D.obj i).toB X q := by
    intro i X q
    have hi : (μ i).hom.hom.hom.app (op X) ((μ i).inv.hom.hom.app (op X) q) = q :=
      congrArg (fun k : (D.obj i).torsor ⟶ (D.obj i).torsor => k.hom.hom.app (op X) q)
        (μ i).inv_hom_id
    rw [← eComp i X, hi]
  let e : ∀ (i : R.arrows.category),
      (((abelianQuotientStack J A B d).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).obj M).obj i ≅ D.obj i :=
    fun i => ⟨{ toIso := μ i, compatible := eComp i },
      { toIso := (μ i).symm, compatible := eCompInv i },
      QuotientIso.ext (μ i).self_symm_id, QuotientIso.ext (μ i).symm_self_id⟩
  have heHom : ∀ i, (e i).hom.toIso.hom.hom = (carrierIso i).hom := hμhom'
  refine ⟨M, ⟨Pseudofunctor.DescentData.isoMk e ?_⟩⟩
  · intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    exact abelianQuotientStack_essSurj_coherenceCommutation J A B d R hR D M e comparison
      carrierIso hcompCompat hcmpHom heHom q f₁ f₂ hf₁ hf₂

end HodgeAtoms.Stack
