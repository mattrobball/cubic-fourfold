module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

/-! # The chart of a stack of sections, and smooth points of the members of the family -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

variable {Q U : StackInGroupoids.{u}} {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
  {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}

/-- **A chart of a stack of sections is a member of the family.** Let `x` be an object of the stack of sections with an
arrow `c` from its image to `w`, such that every arrow from an image to `w` factors uniquely through `c`. Then the base
of `x` is the member of the family at `w`, by the point of `x`. -/
theorem SectionStack.isIso_point_of_isTerminal (A : SectionStack K b h π) {x : CoGrothendieck U.toSchPseudofunctor}
    {w : CoGrothendieck Q.toSchPseudofunctor} (c : (CoGrothendieck.map π).obj x ⟶ w)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) : IsIso ((A.point x).1 ≫ K.map c) := by
  obtain ⟨hc⟩ := hc
  let P := CoGrothendieck.map π
  let ψ := (A.point x).1 ≫ K.map c
  have hψ : ψ ≫ b w = c.base := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h c).w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.base) (A.point x).2).trans (Category.id_comp _))
  -- arrows into `w` factor uniquely through `c`
  have fac {d} (γ : P.obj d ⟶ w) : ∃ δ : d ⟶ x, P.map δ ≫ c = γ :=
    ⟨(hc.from (CostructuredArrow.mk γ)).left, CostructuredArrow.w (hc.from (CostructuredArrow.mk γ))⟩
  have uniq {d} (δ δ' : d ⟶ x) (e : P.map δ ≫ c = P.map δ' ≫ c) : δ = δ' := by
    let f : CostructuredArrow P w := CostructuredArrow.mk (P.map δ' ≫ c)
    let m₁ : f ⟶ CostructuredArrow.mk c := CostructuredArrow.homMk δ e
    let m₂ : f ⟶ CostructuredArrow.mk c := CostructuredArrow.homMk δ' rfl
    exact congrArg CommaMorphism.left (hc.hom_ext m₁ m₂)
  have value {d} (δ : d ⟶ x) : (A.point d).1 ≫ K.map (P.map δ ≫ c) = δ.base ≫ ψ := by
    rw [K.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ K.map c) (A.point_comp δ)).trans (Category.assoc _ _ _)
  have surj {T : Scheme.{u}} (r : T ⟶ K.obj w) : ∃ p : T ⟶ x.base, p ≫ ψ = r := by
    let t : T ⟶ w.base := r ≫ b w
    let m := (Q.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj w.fiber
    let q : (CoGrothendieck.mk T m : CoGrothendieck Q.toSchPseudofunctor) ⟶ w := ⟨t, 𝟙 _⟩
    let s := (h q).lift r (𝟙 T) (Category.id_comp _).symm
    have hs : s ≫ K.map q = r := (h q).lift_fst _ _ _
    obtain ⟨d, θ, hθ⟩ := A.exists_point T m ⟨s, (h q).lift_snd _ _ _⟩
    let I := CoGrothendieck.ι Q.toSchPseudofunctor T
    have hθ' : s ≫ K.map (I.map θ.hom) = (A.point (CoGrothendieck.mk T d)).1 := by
      have e := sectionPresheaf_map_comp K b h (I.map θ.hom) (A.point (CoGrothendieck.mk T d))
      rw [hθ] at e
      exact e.trans (Category.id_comp _)
    obtain ⟨δ, hδ⟩ := fac (d := CoGrothendieck.mk T d) (I.map θ.inv ≫ q)
    refine ⟨δ.base, ?_⟩
    have hi : I.map θ.hom ≫ I.map θ.inv = 𝟙 _ := by rw [← I.map_comp, θ.hom_inv_id, I.map_id]
    rw [← value δ, hδ, ← hθ', Category.assoc, ← K.map_comp, ← Category.assoc (I.map θ.hom), hi, Category.id_comp, hs]
  have inj {T : Scheme.{u}} (p p' : T ⟶ x.base) (e : p ≫ ψ = p' ≫ ψ) : p = p' := by
    let d := (U.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x.fiber
    let d' := (U.toSchPseudofunctor.map p'.op.toLoc).toFunctor.obj x.fiber
    let δ : (CoGrothendieck.mk T d : CoGrothendieck U.toSchPseudofunctor) ⟶ x := ⟨p, 𝟙 _⟩
    let δ' : (CoGrothendieck.mk T d' : CoGrothendieck U.toSchPseudofunctor) ⟶ x := ⟨p', 𝟙 _⟩
    have hb : p' ≫ c.base = p ≫ c.base :=
      (congrArg (p' ≫ ·) hψ.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b w) e.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) hψ))))
    obtain ⟨ε, hε, hε'⟩ := StackBigFlatSite.factor_over Q.toSchPseudofunctor Q.isGroupoid (P.map δ ≫ c)
      (P.map δ' ≫ c) (𝟙 T) ((Category.id_comp _).trans hb)
    have pt : (A.point (CoGrothendieck.mk T d)).1 ≫ K.map ε = (A.point (CoGrothendieck.mk T d')).1 := by
      apply (h (P.map δ' ≫ c)).hom_ext
      · rw [Category.assoc, ← K.map_comp, hε', value δ, value δ']
        exact e
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h ε).w).trans ?_)
        rw [hε, ← Category.assoc]
        exact (Category.comp_id _).trans ((A.point (CoGrothendieck.mk T d)).2.trans
          (A.point (CoGrothendieck.mk T d')).2.symm)
    obtain ⟨φ, rfl⟩ := exists_ι_map_of_base_eq_id ε hε
    obtain ⟨g, hg, -⟩ := A.exists_vertical φ pt
    have hg' : P.map ((CoGrothendieck.ι _ T).map g) = (CoGrothendieck.ι _ T).map φ := by
      rw [← hg]
      exact coGrothendieck_map_ι_map π T g
    have := uniq δ ((CoGrothendieck.ι _ T).map g ≫ δ') (by
      rw [P.map_comp, hg', Category.assoc]
      exact hε'.symm)
    exact (congrArg (fun m => m.base) this).trans (Category.id_comp _)
  obtain ⟨p, hp⟩ := surj (𝟙 _)
  refine ⟨p, inj _ _ ?_, hp⟩
  rw [Category.assoc, hp]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Smooth points in a chart.** In the situation of a chart `c` of a stack of sections, an object `d` with an arrow to
the chart defines a point of the member of the family at `d`. This point is smooth exactly when its image in the chart
is a smooth point of the chart over its base. -/
theorem SectionStack.mem_smoothLocus_iff (A : SectionStack K b h π) {x d : CoGrothendieck U.toSchPseudofunctor}
    {w : CoGrothendieck Q.toSchPseudofunctor} (c : (CoGrothendieck.map π).obj x ⟶ w)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) [LocallyOfFinitePresentation c.base] [Flat c.base]
    (δ : d ⟶ x) [LocallyOfFinitePresentation (b ((CoGrothendieck.map π).obj d))] (t : d.base) :
    (A.point d).1 t ∈ (b ((CoGrothendieck.map π).obj d)).smoothLocus ↔ δ.base t ∈ c.base.smoothLocus := by
  have := A.isIso_point_of_isTerminal c hc
  let ψ := (A.point x).1 ≫ K.map c
  let γ := (CoGrothendieck.map π).map δ ≫ c
  have hψ : ψ ≫ b w = c.base := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h c).w).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.base) (A.point x).2).trans (Category.id_comp _))
  have hb : b w = inv ψ ≫ c.base := by rw [← hψ, IsIso.inv_hom_id_assoc]
  have : LocallyOfFinitePresentation (b w) := by rw [hb]; infer_instance
  have : Flat (b w) := by rw [hb]; infer_instance
  have sq : IsPullback ψ c.base (b w) (𝟙 w.base) := IsPullback.of_horiz_isIso ⟨by rw [hψ, Category.comp_id]⟩
  have s₁ := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inl inferInstance)
  have s₂ := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (h γ) (.inl inferInstance)
  have e : (A.point d).1 ≫ K.map γ = δ.base ≫ ψ := by
    rw [K.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ K.map c) (A.point_comp δ)).trans (Category.assoc _ _ _)
  rw [s₁, s₂]
  change K.map γ ((A.point d).1 t) ∈ (b w).smoothLocus ↔ ψ (δ.base t) ∈ (b w).smoothLocus
  exact iff_of_eq (congrArg (· ∈ (b w).smoothLocus) ((Scheme.Hom.comp_apply (A.point d).1 (K.map γ) t).symm.trans
    ((congrArg (fun m : d.base ⟶ K.obj w => m t) e).trans (Scheme.Hom.comp_apply δ.base ψ t))))

end HodgeAtoms.Stack
