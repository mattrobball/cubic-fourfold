module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

/-! # Charts of a stack of sections

The stack of sections of a family of schemes `K` over `Q` is, over a scheme `T` with a map to `Q`, the
member of `K` at `T`. -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

section Points
variable {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {K : CoGrothendieck Q ⥤ Scheme.{u}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
  {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {π : U ⟶ Q}

/-- The points of a stack of sections are compatible with its arrows. -/
theorem SectionStack.point_comp (A : SectionStack K b h π) {x y : CoGrothendieck U} (f : x ⟶ y) :
    (A.point x).1 ≫ K.map ((CoGrothendieck.map π).map f) = f.base ≫ (A.point y).1 :=
  (congrArg (fun s => s.1 ≫ K.map ((CoGrothendieck.map π).map f)) (A.natural f)).symm.trans
    (sectionPresheaf_map_comp K b h ((CoGrothendieck.map π).map f) (A.point y))

/-- The points of a stack of sections are compatible with the arrows over a fixed scheme. -/
theorem SectionStack.point_vertical (A : SectionStack K b h π) {R : Scheme.{u}}
    {x y : U.obj ⟨op R⟩} (f : x ⟶ y) :
    (A.point (CoGrothendieck.mk R x)).1 ≫
        K.map ((CoGrothendieck.ι Q R).map ((π.app ⟨op R⟩).toFunctor.map f)) =
      (A.point (CoGrothendieck.mk R y)).1 := by
  have e := A.point_comp ((CoGrothendieck.ι U R).map f)
  rw [coGrothendieck_map_ι_map] at e
  exact e.trans (Category.id_comp _)

/-- An arrow of the base over a fixed scheme that carries the point of `x` to the point of `y` comes
from exactly one arrow. -/
theorem SectionStack.exists_vertical (A : SectionStack K b h π) {R : Scheme.{u}}
    {x y : U.obj ⟨op R⟩} (θ : (π.app ⟨op R⟩).toFunctor.obj x ⟶ (π.app ⟨op R⟩).toFunctor.obj y)
    (e : (A.point (CoGrothendieck.mk R x)).1 ≫ K.map ((CoGrothendieck.ι Q R).map θ) =
      (A.point (CoGrothendieck.mk R y)).1) :
    ∃! f : x ⟶ y, (π.app ⟨op R⟩).toFunctor.map f = θ :=
  A.lift R x y θ (sectionPresheaf_map_eq K b h _ _ _ (e.trans (Category.id_comp _).symm))

end Points

section Scheme
variable {T : Scheme.{u}}

/-- The map to `T` that an object of the total category of the stack of `T` is. -/
private abbrev mapOf (w : CoGrothendieck (schemeStack T).toSchPseudofunctor) : w.base ⟶ T :=
  Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op w.base) w.fiber

private theorem fibre_hom_eq {R : Scheme.{u}} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨op R⟩}
    (f g : x ⟶ y) : f = g := by
  let x' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op R))) := x
  let y' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op R))) := y
  exact Subsingleton.elim (α := x'.down ⟶ y'.down) f g

private theorem mapOf_arrow {w w' : CoGrothendieck (schemeStack T).toSchPseudofunctor} (f : w ⟶ w') :
    mapOf w = f.base ≫ mapOf w' :=
  Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) f.fiber

private theorem arrow_eq {w w' : CoGrothendieck (schemeStack T).toSchPseudofunctor} (f g : w ⟶ w')
    (e : f.base = g.base) : f = g := by
  obtain ⟨t, f⟩ := f
  obtain ⟨t', g⟩ := g
  obtain rfl : t = t' := e
  exact congrArg _ (fibre_hom_eq f g)

/-- The arrow from a map to `T` to the identity of `T`. -/
private def toTop (w : CoGrothendieck (schemeStack T).toSchPseudofunctor) :
    w ⟶ CoGrothendieck.mk T (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) :=
  ⟨mapOf w, Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj T)
    (show mapOf w = mapOf w ≫ 𝟙 T from (Category.comp_id _).symm)⟩

end Scheme

variable {Q U : StackInGroupoids.{u}} {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
  {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}} {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
    IsPullback (K.map f) (b z) (b w) f.base}

set_option quotPrecheck false in
/-- The object of `Q` over `T` given by a map from `T`. -/
local notation "top(" a "," T ")" =>
  Prefunctor.obj (Functor.toPrefunctor (CoGrothendieck.map a)) (CoGrothendieck.mk T
    (⟨⟨𝟙 T⟩⟩ : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj ⟨op T⟩))

/-- **The chart of a stack of sections over a scheme.** Let `V` be the member of the family `K` at the
object of `Q` over `T` given by `a`. Then there is a map from `V` to the stack of sections, over `a`,
that makes `V` the base change of the stack of sections to `T`. The point of its value at the identity of
`V` is the identity, read in `V`. -/
theorem SectionStack.exists_chart (A : SectionStack K b h π) {T V : Scheme.{u}}
    (a : (schemeStack T).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) (c : V ⟶ K.obj top(a,T)) [IsIso c]
    (t : V ⟶ T) (ht : c ≫ b top(a,T) = t) :
    ∃ v : (schemeStack V).toSchPseudofunctor ⟶ U.toSchPseudofunctor,
      IsTwoCartesian v (schemeStackMap t) π a ∧
      ∃ k : (CoGrothendieck.map π).obj top(v,V) ⟶ top(a,T),
        k.base = t ∧ (A.point top(v,V)).1 ≫ K.map k = c := by
  let p : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor := schemeStackMap t
  let r (w : CoGrothendieck (schemeStack V).toSchPseudofunctor) :
      (CoGrothendieck.map (p ≫ a)).obj w ⟶ top(a,T) :=
    (CoGrothendieck.map a).map (toTop ((CoGrothendieck.map p).obj w))
  have r_base (w) : (r w).base = mapOf w ≫ t := rfl
  have r_comp {w w'} (f : w ⟶ w') : (CoGrothendieck.map (p ≫ a)).map f ≫ r w' = r w := by
    rw [coGrothendieck_map_comp_map]
    refine ((CoGrothendieck.map a).map_comp _ _).symm.trans (congrArg _ (arrow_eq _ _ ?_))
    exact (mapOf_arrow ((CoGrothendieck.map p).map f)).symm
  have hs (w) : (mapOf w ≫ c) ≫ b top(a,T) = 𝟙 w.base ≫ (r w).base := by
    rw [Category.assoc, ht, Category.id_comp, r_base]
  let s (w : CoGrothendieck (schemeStack V).toSchPseudofunctor) :
      (sectionPresheaf K b h).obj (op ((CoGrothendieck.map (p ≫ a)).obj w)) :=
    ⟨(h (r w)).lift (mapOf w ≫ c) (𝟙 _) (hs w), (h (r w)).lift_snd _ _ _⟩
  have s_r (w) : (s w).1 ≫ K.map (r w) = mapOf w ≫ c := (h (r w)).lift_fst _ _ _
  have s_nat {w w'} (f : w ⟶ w') :
      (sectionPresheaf K b h).map ((CoGrothendieck.map (p ≫ a)).map f).op (s w') = s w := by
    refine sectionPresheaf_map_eq K b h _ _ _ ((h (r w')).hom_ext ?_ ?_)
    · rw [Category.assoc, ← K.map_comp, r_comp, s_r, Category.assoc, s_r, ← Category.assoc,
        mapOf_arrow f]
      rfl
    · rw [Category.assoc, (h _).w, ← Category.assoc, (s w).2, Category.assoc, (s w').2,
        Category.id_comp, Category.comp_id]
  obtain ⟨v, ε, hv⟩ := A.exists_map (F := schemeStack V) (p ≫ a) s s_nat
  let e {R : Scheme.{u}} (x : (schemeStack V).toSchPseudofunctor.obj ⟨op R⟩) :
      (π.app ⟨op R⟩).toFunctor.obj ((v.app ⟨op R⟩).toFunctor.obj x) ≅
        (a.app ⟨op R⟩).toFunctor.obj ((p.app ⟨op R⟩).toFunctor.obj x) :=
    { hom := (ε.hom.as.app ⟨op R⟩).toNatTrans.app x
      inv := (ε.inv.as.app ⟨op R⟩).toNatTrans.app x
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op R⟩).toNatTrans.app x) ε.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op R⟩).toNatTrans.app x) ε.inv_hom_id }
  have point_e {R : Scheme.{u}} (x : (schemeStack V).toSchPseudofunctor.obj ⟨op R⟩) :
      (A.point (CoGrothendieck.mk R ((v.app ⟨op R⟩).toFunctor.obj x))).1 ≫
        K.map ((CoGrothendieck.ι _ R).map (e x).hom) = (s (CoGrothendieck.mk R x)).1 :=
    (congrArg (fun q => q.1 ≫ K.map ((CoGrothendieck.ι _ R).map (e x).hom)) (hv R x)).symm.trans
      ((sectionPresheaf_map_comp K b h _ _).trans (Category.id_comp _))
  refine ⟨v, isTwoCartesian_of_withCell (cell := ε) (isTwoCartesianWithCell_iff_points.2
    ⟨fun _ _ _ f g _ _ => fibre_hom_eq f g, ?_, ?_⟩),
    (CoGrothendieck.ι _ V).map (e ⟨⟨𝟙 V⟩⟩).hom ≫ r (CoGrothendieck.mk V ⟨⟨𝟙 V⟩⟩),
    ?_, ?_⟩
  · rintro ⟨⟨R⟩⟩ x y f d hfd
    have hs' : (s (CoGrothendieck.mk R x)).1 ≫
        K.map ((CoGrothendieck.ι _ R).map ((a.app ⟨op R⟩).toFunctor.map d)) =
          (s (CoGrothendieck.mk R y)).1 := by
      rw [← point_e x, ← point_e y, ← A.point_vertical f, Category.assoc, Category.assoc,
        ← K.map_comp, ← K.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]
      exact congrArg (fun q => _ ≫ K.map ((CoGrothendieck.ι _ R).map q)) hfd.symm
    have hr : (CoGrothendieck.ι _ R).map ((a.app ⟨op R⟩).toFunctor.map d) ≫
        r (CoGrothendieck.mk R y) = r (CoGrothendieck.mk R x) := by
      rw [← coGrothendieck_map_ι_map]
      refine ((CoGrothendieck.map a).map_comp _ _).symm.trans (congrArg _ (arrow_eq _ _ ?_))
      exact (mapOf_arrow ((CoGrothendieck.ι _ R).map d)).symm
    have hxy : mapOf (CoGrothendieck.mk R x) = mapOf (CoGrothendieck.mk R y) := by
      refine (cancel_mono c).1 ?_
      rw [← s_r, ← s_r, ← hr, K.map_comp, ← Category.assoc, hs']
    let g : x ⟶ y := Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) hxy
    refine ⟨g, (A.exists_vertical _ (A.point_vertical f)).unique ?_ rfl, fibre_hom_eq _ _⟩
    refine (cancel_mono (e y).hom).1 (Eq.trans ?_ hfd.symm)
    refine ((ε.hom.as.app ⟨op R⟩).toNatTrans.naturality g).trans ?_
    exact congrArg (fun q => (e x).hom ≫ (a.app ⟨op R⟩).toFunctor.map q) (fibre_hom_eq _ d)
  · rintro ⟨⟨R⟩⟩ y g θ
    have := Q.isGroupoid
    let w := CoGrothendieck.mk (F := (schemeStack T).toSchPseudofunctor) R g
    let σ : R ⟶ K.obj ((CoGrothendieck.map a).obj w) :=
      (A.point (CoGrothendieck.mk R y)).1 ≫ K.map ((CoGrothendieck.ι _ R).map θ)
    have hσ : σ ≫ b _ = 𝟙 R := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h _).w).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (A.point _).2).trans ?_)
      exact Category.id_comp _
    let q : R ⟶ V := σ ≫ K.map ((CoGrothendieck.map a).map (toTop w)) ≫ inv c
    have hqc : q ≫ c = σ ≫ K.map ((CoGrothendieck.map a).map (toTop w)) := by
      simp only [q, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hq : q ≫ t = mapOf w := by
      rw [← ht, ← Category.assoc, hqc]
      refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·)
        (h ((CoGrothendieck.map a).map (toTop w))).w).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ _) hσ).trans (Category.id_comp _)
    let x : (schemeStack V).toSchPseudofunctor.obj ⟨op R⟩ := ⟨⟨q⟩⟩
    let d : (p.app ⟨op R⟩).toFunctor.obj x ⟶ g :=
      Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj T) hq
    have hr : (CoGrothendieck.ι _ R).map ((a.app ⟨op R⟩).toFunctor.map d) ≫
        (CoGrothendieck.map a).map (toTop w) = r (CoGrothendieck.mk R x) := by
      rw [← coGrothendieck_map_ι_map]
      refine ((CoGrothendieck.map a).map_comp _ _).symm.trans (congrArg _ (arrow_eq _ _ ?_))
      exact (mapOf_arrow ((CoGrothendieck.ι _ R).map d)).symm
    have hx : (s (CoGrothendieck.mk R x)).1 ≫
        K.map ((CoGrothendieck.ι _ R).map ((a.app ⟨op R⟩).toFunctor.map d)) = σ := by
      refine (h ((CoGrothendieck.map a).map (toTop w))).hom_ext ?_ ?_
      · rw [Category.assoc, ← K.map_comp, hr, s_r, ← hqc]
        rfl
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h _).w).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (s _).2).trans ?_)))
        exact (Category.id_comp _).trans hσ.symm
    let ψ := (e x).hom ≫ (a.app ⟨op R⟩).toFunctor.map d ≫ inv θ
    have hθ : K.map ((CoGrothendieck.ι _ R).map θ) ≫ K.map ((CoGrothendieck.ι _ R).map (inv θ)) =
        𝟙 _ := by
      rw [← K.map_comp, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, K.map_id]
    obtain ⟨f, hf, -⟩ := A.exists_vertical (x := (v.app ⟨op R⟩).toFunctor.obj x) (y := y) ψ (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc, point_e,
        ← Category.assoc, hx]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ).trans (Category.comp_id _)))
    refine ⟨x, f, d, ?_⟩
    change (π.app ⟨op R⟩).toFunctor.map f ≫ θ = (e x).hom ≫ (a.app ⟨op R⟩).toFunctor.map d
    rw [hf, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · refine (Category.id_comp _).trans ((r_base _).trans (Category.id_comp t))
  · rw [K.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ K.map (r _)) (point_e ⟨⟨𝟙 V⟩⟩)).trans
      ((s_r _).trans (Category.id_comp c))

end HodgeAtoms.Stack
