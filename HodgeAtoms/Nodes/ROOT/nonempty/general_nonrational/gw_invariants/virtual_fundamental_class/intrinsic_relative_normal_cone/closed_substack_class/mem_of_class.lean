module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.locally_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.flat_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates

/-!
# Membership in a closed substack and classes of quotient objects

Let the total category of a stack `E` map fully to that of a quotient stack `[B/A]` on the big flat
site of a stack over a base scheme, over the underlying schemes. Whether a point of `E` lies in a
closed substack depends only on the class of its image in the cokernel of `A ⟶ B`.
-/

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A point which maps to a point of a closed substack lies in it. -/
theorem ClosedSubstack.prop_of_hom {E : StackInGroupoids.{0}} (D : ClosedSubstack E)
    {a b : E.toSchPseudofunctor.CoGrothendieck} (m : a ⟶ b)
    (hb : D.objects.prop ⟨op b.base⟩ b.fiber) : D.objects.prop ⟨op a.base⟩ a.fiber := by
  have := D.isClosedUnderIsomorphisms
  have := D.isClosedUnderMapObj
  have := E.isGroupoid a.base
  exact (D.objects.prop _).prop_of_iso (asIso m.fiber).symm (D.objects.map_obj hb m.base.op.toLoc)

/-- Membership in a closed substack may be checked after restriction along the maps of an fppf
covering sieve. -/
theorem ClosedSubstack.prop_of_fppf_sieve {E : StackInGroupoids.{0}} (D : ClosedSubstack E)
    {T : Scheme.{0}} (x : E.toSchPseudofunctor.obj ⟨op T⟩) (R : Sieve T)
    (hR : R ∈ Scheme.fppfTopology T)
    (h : ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      D.objects.prop ⟨op T'⟩ ((E.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) :
    D.objects.prop ⟨op T⟩ x := by
  have := D.isClosedUnderIsomorphisms
  have := D.isClosedUnderMapObj
  have : E.toSchPseudofunctor.IsStack Scheme.fppfTopology := E.isStack
  have : D.objects.fullsubcategory.IsStack Scheme.fppfTopology := D.isStack
  exact (SmoothArtin.local_saturated_predicates Scheme.fppfTopology
    (fun S => E.isGroupoid S.unop) D.objects).1.mp inferInstance x R hR h

/-- Let `M` be a full functor from the total category of `E` to that of the quotient stack `[B/A]`
on the big flat site of a stack, over the underlying schemes. Let `a` and `b` be points of `E`, and
`ρ` a map between the points of the site under their images, such that the class of the image of `a`
is the restriction along `ρ` of the class of the image of `b`. If `b` lies in a closed substack of
`E`, then so does `a`. -/
theorem ClosedSubstack.prop_of_quotientObjectClass_eq {S : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
    {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
    (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
    [HasSheafify J AddCommGrpCat.{1}] {A B : Sheaf J AddCommGrpCat.{1}} {d : A ⟶ B}
    {E : StackInGroupoids.{0}} (D : ClosedSubstack E)
    (M : E.toSchPseudofunctor.CoGrothendieck ⥤ (abelianQuotientStack J A B d).CoGrothendieck)
    [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor)
    (a b : E.toSchPseudofunctor.CoGrothendieck) (ρ : (M.obj a).base ⟶ (M.obj b).base)
    (hclass : quotientObjectClass (M.obj a).base
        (show sliceQuotientObjects J A B d (M.obj a).base from (M.obj a).fiber) =
      (Limits.cokernel d).obj.map ρ.op (quotientObjectClass (M.obj b).base
        (show sliceQuotientObjects J A B d (M.obj b).base from (M.obj b).fiber)))
    (hb : D.objects.prop ⟨op b.base⟩ b.fiber) : D.objects.prop ⟨op a.base⟩ a.fiber := by
  subst hJ
  let y : sliceQuotientObjects _ A B d (M.obj a).base :=
    QuotientObject.pullback _ A B d ρ (M.obj b).fiber
  obtain ⟨R, hR, hiso⟩ := quotientObjectClass_locally_iso (M.obj a).base
    (show sliceQuotientObjects _ A B d (M.obj a).base from (M.obj a).fiber) y
    (hclass.trans (quotientObjectClass_pullback ρ _).symm)
  obtain ⟨R', hR', hRR'⟩ := flatSite_exists_fppf_sieve F site _ R hR
  refine D.prop_of_fppf_sieve a.fiber (R'.pullback (hM.inv.app a))
    (Scheme.fppfTopology.pullback_stable _ hR') fun T' h hh => ?_
  let a' : E.toSchPseudofunctor.CoGrothendieck :=
    ⟨T', (E.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj a.fiber⟩
  let r : a' ⟶ a := ⟨h, 𝟙 _⟩
  have hr : R (M.map r).base := by
    refine hRR' _ ?_
    have e : ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map (M.map r).base).base.left =
        hM.hom.app a' ≫ h ≫ hM.inv.app a :=
      ((Iso.eq_comp_inv (hM.app a)).mpr (hM.hom.naturality r)).trans (Category.assoc _ _ _)
    rw [e]
    exact R'.downward_closed hh _
  obtain ⟨i⟩ := hiso _ hr
  let c : (abelianQuotientStack _ A B d).CoGrothendieck := ⟨(M.obj a).base, y⟩
  let n₁ : M.obj a' ⟶ c := ⟨(M.map r).base, (M.map r).fiber ≫ i.hom⟩
  let n₂ : c ⟶ M.obj b := ⟨ρ, 𝟙 _⟩
  obtain ⟨m, -⟩ := M.map_surjective (n₁ ≫ n₂)
  exact D.prop_of_hom m hb

end HodgeAtoms.Stack
