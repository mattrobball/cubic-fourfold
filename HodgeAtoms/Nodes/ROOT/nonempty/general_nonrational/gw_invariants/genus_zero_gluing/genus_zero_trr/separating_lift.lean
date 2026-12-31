module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor X ⟶ StackInGroupoids.toSchPseudofunctor Z)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- An object of a stack over a base is the value at the identity of a map from its scheme, over the base. -/
theorem exists_schemeOverStack_hom {S W : Scheme.{0}} {Q : StackOver S}
    (q : Q.X.toSchPseudofunctor.obj ⟨op W⟩) :
    ∃ (k : W ⟶ S) (τ : StackOver.Hom (schemeOverStack (Over.mk k)) Q),
      Nonempty (at(τ.left,W).obj ⟨⟨𝟙 W⟩⟩ ≅ q) := by
  let F := Q.X.toSchPseudofunctor
  let t : StackInGroupoids.Hom (schemeStack W) Q.X := (Pseudofunctor.yonedaPullback.{1} F W).obj q
  let ε := (Pseudofunctor.yonedaCounitIso.{1} F W).app q
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj W ⟶ yoneda.obj S, t.vcomp Q.toBase = Pseudofunctor.ofPresheafMap α :=
    Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp Q.toBase)
  refine ⟨yoneda.preimage α, Over.homMk t (hα.trans ?_), ⟨ε⟩⟩
  exact congrArg Pseudofunctor.ofPresheafMap (yoneda.map_preimage α).symm

/-- A point of a stack comes from an object over an algebraically closed field. -/
theorem StackPoints.exists_isAlgClosed_rep {X : StackInGroupoids.{0}} (x : StackPoints X) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (hK : IsSpecOfField (Spec (.of K)))
      (q : X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩), StackPoints.mk ⟨Spec (.of K), hK, q⟩ = x := by
  obtain ⟨⟨S, hS, a⟩, rfl⟩ := x.exists_rep
  obtain ⟨k, hk, ⟨eK⟩⟩ := id hS
  let _ : Field k := hk.toField
  let ρ : Spec (.of (AlgebraicClosure k)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ eK.inv
  have hK : IsSpecOfField (Spec (.of (AlgebraicClosure k))) :=
    ⟨.of (AlgebraicClosure k), Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine ⟨AlgebraicClosure k, inferInstance, inferInstance, hK,
    (X.toSchPseudofunctor.map ρ.op.toLoc).toFunctor.obj a, ?_⟩
  exact StackPoints.mk_eq_of_pullback_iso hK hS hK (𝟙 _) ρ
    ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op (Spec (.of (AlgebraicClosure k)))⟩)).app _)

/-- **A map lifts to an open part if its geometric points do.** Let `r : Z ⟶ W` be an open immersion and
`f : W ⟶ C` fully faithful on objects over each scheme. A map `u' : Q ⟶ W` lifts to `Z` if over each algebraically
closed field every value of `f u'` is a value of `f r`. -/
theorem exists_lift_of_geometric_points {Q Z W : StackOver S₀} {C : StackInGroupoids.{0}}
    (hQ : IsSeparatedDMFiniteType Q) (r : StackOver.Hom Z W)
    (hr : representableOpenImmersion W.X.toSchPseudofunctor Z.X.toSchPseudofunctor r.left)
    (f : StackInGroupoids.Hom W.X C) (hf : ∀ T : Scheme.{0}, at(f,T).Faithful ∧ at(f,T).Full)
    (u' : StackOver.Hom Q W)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (q : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ∃ z : Z.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
        Nonempty (at(f,(Spec (.of K))).obj (at(r.left,(Spec (.of K))).obj z) ≅
          at(f,(Spec (.of K))).obj (at(u'.left,(Spec (.of K))).obj q))) :
    ∃ u : StackOver.Hom Q Z, Cell(Q.X,W.X;u.left.vcomp r.left,u'.left) := by
  have hp : ∀ y : StackPoints Q.X, stackPointsMap u'.left y ∈ Set.range (stackPointsMap r.left) := by
    intro y
    obtain ⟨K, _, _, hK, q, rfl⟩ := y.exists_isAlgClosed_rep
    obtain ⟨z, ⟨i⟩⟩ := h K q
    have := (hf (Spec (.of K))).1
    have := (hf (Spec (.of K))).2
    let i' := at(f,(Spec (.of K))).preimageIso i
    refine ⟨StackPoints.mk ⟨Spec (.of K), hK, z⟩, ?_⟩
    exact (stackPointsMap_mk r.left _ hK z).trans ((StackPoints.mk_eq_of_pullback_iso hK hK hK (𝟙 _) (𝟙 _)
      ((W.X.toSchPseudofunctor.map (𝟙 (Spec (.of K))).op.toLoc).toFunctor.mapIso i')).trans
        (stackPointsMap_mk u'.left _ hK q).symm)
  obtain ⟨u, ⟨c⟩⟩ := exists_lift_through_open hQ (show Q.toOver ⟶ Q.toOver from 𝟙 _) u'.left r.left hr
    fun x => hp _
  have c' : @Iso (Q.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (u.vcomp r.left) u'.left := c ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u'.left
  have hb : u.vcomp Z.toBase = Q.toBase := by
    have hr' : r.left.vcomp W.toBase = Z.toBase := Over.w r
    have hu' : u'.left.vcomp W.toBase = Q.toBase := Over.w u'
    refine Eq.trans ?_ hu'
    rw [← hr']
    exact hom_schemeStack_eq_of_iso
      ((Bicategory.associator (B := SchPseudofunctor.{0}) u r.left W.toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' W.toBase)
  exact ⟨Over.homMk u hb, ⟨c'⟩⟩

end HodgeAtoms.Stack
