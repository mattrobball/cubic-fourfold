module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_maps
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "at(" v "," T "," j ")" =>
  (CoGrothendieck.map v).obj (CoGrothendieck.mk T ⟨⟨j⟩⟩)
local notation "top(" q "," T ")" => at(q,T,𝟙 T)
local notation "sm" => schemeStackMap
local notation "Cell(" X "," Z ";" f "," g ")" => @Iso (StackInGroupoids.toSchPseudofunctor X ⟶
  StackInGroupoids.toSchPseudofunctor Z) Pseudofunctor.StrongTrans.homCategory f g
variable {Q U : StackInGroupoids.{0}} {π : StackInGroupoids.Hom U Q}
  {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (K.map f) (b z) (b w) f.base}
  (A : SectionStack K b h (U := U.toSchPseudofunctor) π)

/-- The universal point on the chart of a stack of sections evaluates
at an arbitrary test map to that map itself. -/
theorem crossChart_point {S C : Scheme.{0}} (q : StackInGroupoids.Hom (schemeStack S) Q)
    (v : StackInGroupoids.Hom (schemeStack C) U)
    (k : (CoGrothendieck.map π).obj top(v,C) ⟶ top(q,S))
    (c : C ⟶ K.obj top(q,S)) (hc : (A.point top(v,C)).1 ≫ K.map k = c)
    {N : Scheme.{0}} (j : N ⟶ C) :
    ∃ l : (CoGrothendieck.map π).obj at(v,N,j) ⟶ top(q,S),
      l.base = j ≫ k.base ∧ (A.point at(v,N,j)).1 ≫ K.map l = j ≫ c := by
  let a : (CoGrothendieck.mk N ⟨⟨j⟩⟩ : CoGrothendieck (schemeStack C).toSchPseudofunctor) ⟶
      CoGrothendieck.mk C ⟨⟨𝟙 C⟩⟩ :=
    ⟨j, Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj C) (Category.comp_id j).symm⟩
  let f := (CoGrothendieck.map v).map a
  refine ⟨(CoGrothendieck.map π).map f ≫ k, rfl, ?_⟩
  rw [K.map_comp, ← Category.assoc, A.point_comp f, Category.assoc, hc]
  rfl

/-- A point lifting a marking in the chart represents the same map to
the stack of sections as the marked section of the family. -/
theorem crossChart_section {S C : Scheme.{0}} (q : StackInGroupoids.Hom (schemeStack S) Q)
    (v : StackInGroupoids.Hom (schemeStack C) U) (t : StackInGroupoids.Hom Q U)
    (μ : S ⟶ C)
    (ψ : (CoGrothendieck.map π).obj at(v,S,μ) ⟶ (CoGrothendieck.map π).obj top(q.vcomp t,S))
    (hb : ψ.base = 𝟙 S)
    (he : (A.point at(v,S,μ)).1 ≫ K.map ψ = (A.point top(q.vcomp t,S)).1) :
    Nonempty Cell(schemeStack S,U;(sm μ).vcomp v,q.vcomp t) := by
  obtain ⟨f,_,_⟩ := A.exists_lift (a := at(v,S,μ)) (c := top(q.vcomp t,S)) (𝟙 S) ψ hb
    (sectionPresheaf_map_eq K b h ψ _ _ (by rw [hb]; exact he.trans (Category.id_comp _).symm))
  let g := f ≫ (U.toSchPseudofunctor.mapId ⟨op S⟩).hom.toNatTrans.app (top(q.vcomp t,S)).fiber
  let e : (top((sm μ).vcomp v,S)).fiber ≅ (top(q.vcomp t,S)).fiber := by
    change (v.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S ≫ μ⟩⟩ ≅ _
    rw [Category.id_comp]
    exact asIso g
  exact ⟨(StackInGroupoids.yonedaEquiv S U).functor.preimageIso e⟩

/-- The cartesian chart of a stack of sections can be taken to identify
the marked map and all the test points simultaneously. -/
theorem exists_crossChart {S : Scheme.{0}} (q : StackInGroupoids.Hom (schemeStack S) Q)
    (t : StackInGroupoids.Hom Q U) (μ : S ⟶ K.obj top(q,S))
    (hμ : μ ≫ b top(q,S) = 𝟙 S)
    (θ : top(q,S) ⟶ (CoGrothendieck.map π).obj top(q.vcomp t,S))
    (hb : θ.base = 𝟙 S) (he : μ ≫ K.map θ = (A.point top(q.vcomp t,S)).1) :
    ∃ v : StackInGroupoids.Hom (schemeStack (K.obj top(q,S))) U,
      IsTwoCartesian v (sm (b top(q,S))) π q ∧
      Nonempty Cell(schemeStack S,U;(sm μ).vcomp v,q.vcomp t) ∧
      ∀ (N : Scheme.{0}) (j : N ⟶ K.obj top(q,S)),
        ∃ l : (CoGrothendieck.map π).obj at(v,N,j) ⟶ top(q,S),
          l.base = j ≫ b top(q,S) ∧ (A.point at(v,N,j)).1 ≫ K.map l = j := by
  obtain ⟨v,sq,k,hk,hc⟩ := A.exists_chart (Q := Q) (U := U) q (𝟙 _) (b top(q,S)) (Category.id_comp _)
  have pt := fun (N : Scheme.{0}) (j : N ⟶ K.obj top(q,S)) =>
    crossChart_point A q v k (𝟙 _) hc j
  refine ⟨v,sq,?_,?_⟩
  · obtain ⟨l,hl,hl'⟩ := pt S μ
    refine crossChart_section A q v t μ (l ≫ θ) ?_ ?_
    · change l.base ≫ θ.base = _
      rw [hl,hk,hμ,hb]
      exact Category.id_comp _
    · rw [K.map_comp, ← Category.assoc,hl',Category.comp_id]
      exact he
  · intro N j
    obtain ⟨l,hl,hl'⟩ := pt N j
    exact ⟨l,hl.trans (congrArg (j ≫ ·) hk),hl'.trans (Category.comp_id _)⟩

end HodgeAtoms
