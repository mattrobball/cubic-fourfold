module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_map
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-! # Maps into a stack of sections

A map from a stack `F` over `Q` to the stack of sections of a family of schemes over `Q` is a natural
choice of a section for each object of `F`. -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (cartesianLift eq_ι_map_comp_cartesianLift)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

variable {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {K : CoGrothendieck Q ⥤ Scheme.{u}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}

private theorem presheaf_map_comp (S : (CoGrothendieck Q)ᵒᵖ ⥤ Type u) {x y z : CoGrothendieck Q}
    (p : x ⟶ y) (q : y ⟶ z) (a : S.obj (op z)) :
    S.map (p ≫ q).op a = S.map p.op (S.map q.op a) := by
  rw [op_comp, S.map_comp]; rfl

private theorem ι_comp_cartesianLift {R S : Scheme.{u}} {y : Q.obj ⟨op R⟩} (x : Q.obj ⟨op S⟩)
    (t : R ⟶ S) (v : y ⟶ (Q.map t.op.toLoc).toFunctor.obj x) :
    (CoGrothendieck.ι Q R).map v ≫ cartesianLift x t =
      (CoGrothendieck.Hom.mk t v : CoGrothendieck.mk R y ⟶ CoGrothendieck.mk S x) :=
  (eq_ι_map_comp_cartesianLift
    (CoGrothendieck.Hom.mk t v : CoGrothendieck.mk R y ⟶ CoGrothendieck.mk S x)).symm

private theorem ι_comp_mk {R S : Scheme.{u}} {y z : Q.obj ⟨op R⟩} (x : Q.obj ⟨op S⟩)
    (t : R ⟶ S) (w : z ⟶ y) (v : y ⟶ (Q.map t.op.toLoc).toFunctor.obj x) :
    (CoGrothendieck.ι Q R).map w ≫
        (CoGrothendieck.Hom.mk t v : CoGrothendieck.mk R y ⟶ CoGrothendieck.mk S x) =
      CoGrothendieck.Hom.mk t (w ≫ v) := by
  rw [← ι_comp_cartesianLift, ← ι_comp_cartesianLift, CategoryTheory.Functor.map_comp, Category.assoc]

private theorem map_mk {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (π : U ⟶ Q)
    {R S : Scheme.{u}} {y : U.obj ⟨op R⟩} {x : U.obj ⟨op S⟩} (t : R ⟶ S)
    (g : y ⟶ (U.map t.op.toLoc).toFunctor.obj x) :
    (CoGrothendieck.map π).map
        (CoGrothendieck.Hom.mk t g : CoGrothendieck.mk R y ⟶ CoGrothendieck.mk S x) =
      CoGrothendieck.Hom.mk t ((π.app ⟨op R⟩).toFunctor.map g ≫
        (π.naturality t.op.toLoc).hom.toNatTrans.app x) :=
  congrArg (fun q => (CoGrothendieck.Hom.mk t q :
      CoGrothendieck.mk R ((π.app ⟨op R⟩).toFunctor.obj y) ⟶
        CoGrothendieck.mk S ((π.app ⟨op S⟩).toFunctor.obj x)))
    (CoGrothendieck.map_map_fiber π
      (CoGrothendieck.Hom.mk t g : CoGrothendieck.mk R y ⟶ CoGrothendieck.mk S x))

private theorem map_cartesianLift {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (π : U ⟶ Q)
    {R S : Scheme.{u}} (x : U.obj ⟨op S⟩) (t : R ⟶ S) :
    (CoGrothendieck.map π).map (cartesianLift x t) =
      CoGrothendieck.Hom.mk t ((π.naturality t.op.toLoc).hom.toNatTrans.app x) :=
  congrArg (fun q => (CoGrothendieck.Hom.mk t q :
      CoGrothendieck.mk R ((π.app ⟨op R⟩).toFunctor.obj ((U.map t.op.toLoc).toFunctor.obj x)) ⟶
        CoGrothendieck.mk S ((π.app ⟨op S⟩).toFunctor.obj x)))
    (CoGrothendieck.map_map_cartesianLift_fiber π x t)

private theorem exists_lift_mk {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {π : U ⟶ Q}
    (A : SectionStack K b h π) {R S : Scheme.{u}} (y : U.obj ⟨op R⟩) (x : U.obj ⟨op S⟩) (t : R ⟶ S)
    (v : (π.app ⟨op R⟩).toFunctor.obj y ⟶
      (Q.map t.op.toLoc).toFunctor.obj ((π.app ⟨op S⟩).toFunctor.obj x))
    (e : (sectionPresheaf K b h).map (Quiver.Hom.op (CoGrothendieck.Hom.mk t v :
        CoGrothendieck.mk R ((π.app ⟨op R⟩).toFunctor.obj y) ⟶
          CoGrothendieck.mk S ((π.app ⟨op S⟩).toFunctor.obj x))) (A.point (CoGrothendieck.mk S x)) =
      A.point (CoGrothendieck.mk R y)) :
    ∃! g : y ⟶ (U.map t.op.toLoc).toFunctor.obj x,
      (π.app ⟨op R⟩).toFunctor.map g ≫ (π.naturality t.op.toLoc).hom.toNatTrans.app x = v := by
  let ν := (Cat.Hom.toNatIso (π.naturality t.op.toLoc)).app x
  have hθ : (v ≫ ν.inv) ≫ ν.hom = v :=
    (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) ν.inv_hom_id).trans (Category.comp_id _))
  have e' : (sectionPresheaf K b h).map ((CoGrothendieck.ι Q R).map (v ≫ ν.inv)).op
      (A.point (CoGrothendieck.mk R ((U.map t.op.toLoc).toFunctor.obj x))) =
        A.point (CoGrothendieck.mk R y) := by
    refine (congrArg _ (A.natural (cartesianLift x t)).symm).trans ?_
    refine (presheaf_map_comp _ _ _ _).symm.trans (Eq.trans ?_ e)
    refine congrArg (fun q => (sectionPresheaf K b h).map (Quiver.Hom.op q)
      (A.point (CoGrothendieck.mk S x))) ?_
    refine (congrArg (_ ≫ ·) (map_cartesianLift π x t)).trans ((ι_comp_mk _ t _ _).trans ?_)
    exact congrArg (fun q => (CoGrothendieck.Hom.mk t q :
      CoGrothendieck.mk R ((π.app ⟨op R⟩).toFunctor.obj y) ⟶
        CoGrothendieck.mk S ((π.app ⟨op S⟩).toFunctor.obj x))) hθ
  obtain ⟨g, hg, hu⟩ := A.lift R y _ (v ≫ ν.inv) e'
  refine ⟨g, (congrArg (· ≫ ν.hom) hg).trans hθ, fun g' hg' => hu g' ?_⟩
  exact (Iso.eq_comp_inv ν).2 hg'

/-- An arrow of the base that matches the sections of two objects of a stack of sections comes from
exactly one arrow between these objects. -/
theorem SectionStack.exists_lift {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {π : U ⟶ Q}
    (A : SectionStack K b h π) {a c : CoGrothendieck U} (t : a.base ⟶ c.base)
    (ψ : (CoGrothendieck.map π).obj a ⟶ (CoGrothendieck.map π).obj c) (ht : ψ.base = t)
    (e : (sectionPresheaf K b h).map ψ.op (A.point c) = A.point a) :
    ∃! g : a.fiber ⟶ (U.map t.op.toLoc).toFunctor.obj c.fiber,
      (CoGrothendieck.map π).map (CoGrothendieck.Hom.mk t g : a ⟶ c) = ψ := by
  subst ht
  obtain ⟨R, y⟩ := a
  obtain ⟨S, x⟩ := c
  obtain ⟨t, v⟩ := ψ
  obtain ⟨g, hg, hu⟩ := exists_lift_mk A y x t v e
  refine ⟨g, (map_mk π t g).trans (congrArg (fun q => (CoGrothendieck.Hom.mk t q :
    CoGrothendieck.mk R ((π.app ⟨op R⟩).toFunctor.obj y) ⟶
      CoGrothendieck.mk S ((π.app ⟨op S⟩).toFunctor.obj x))) hg), fun g' hg' => hu g' ?_⟩
  exact eq_of_heq (CoGrothendieck.Hom.mk.inj ((map_mk π t g').symm.trans hg')).2

/-- Two arrows of a stack of sections with the same image in the base are equal. -/
theorem SectionStack.map_injective {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {π : U ⟶ Q}
    (A : SectionStack K b h π) {a c : CoGrothendieck U} (φ φ' : a ⟶ c)
    (e : (CoGrothendieck.map π).map φ = (CoGrothendieck.map π).map φ') : φ = φ' := by
  have hb : φ.base = φ'.base := congrArg (fun q => q.base) e
  obtain ⟨t, g⟩ := φ
  obtain ⟨t', g'⟩ := φ'
  subst hb
  exact congrArg _ ((A.exists_lift t _ rfl (A.natural _)).unique e rfl)

/-- **Maps into a stack of sections.** A section for each object of a stack `F` over `Q`, natural for all
arrows, comes from a map from `F` to the stack of sections, over `Q`. -/
theorem SectionStack.exists_map {U F : StackInGroupoids.{u}} {π : U.toSchPseudofunctor ⟶ Q}
    (A : SectionStack K b h π) (f : F.toSchPseudofunctor ⟶ Q)
    (s : ∀ z, (sectionPresheaf K b h).obj (op ((CoGrothendieck.map f).obj z)))
    (hs : ∀ {z w} (k : z ⟶ w),
      (sectionPresheaf K b h).map ((CoGrothendieck.map f).map k).op (s w) = s z) :
    ∃ (g : F.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (ε : g ≫ π ≅ f),
      ∀ (T : Scheme.{u}) (x : F.toSchPseudofunctor.obj ⟨op T⟩),
        (sectionPresheaf K b h).map ((CoGrothendieck.ι Q T).map
          ((ε.hom.as.app ⟨op T⟩).toNatTrans.app x)).op (s (CoGrothendieck.mk T x)) =
        A.point (CoGrothendieck.mk T ((g.app ⟨op T⟩).toFunctor.obj x)) := by
  classical
  let S := sectionPresheaf K b h
  have comp {x y z : CoGrothendieck Q} (p : x ⟶ y) (q : y ⟶ z) (a : S.obj (op z)) :
      S.map (p ≫ q).op a = S.map p.op (S.map q.op a) := presheaf_map_comp S p q a
  choose u θ hu using fun z : CoGrothendieck F.toSchPseudofunctor =>
    A.exists_point z.base ((CoGrothendieck.map f).obj z).fiber (s z)
  let X (z : CoGrothendieck F.toSchPseudofunctor) : CoGrothendieck U.toSchPseudofunctor :=
    CoGrothendieck.mk z.base (u z)
  let Θ (z : CoGrothendieck F.toSchPseudofunctor) :
      (CoGrothendieck.map f).obj z ≅ (CoGrothendieck.map π).obj (X z) :=
    (CoGrothendieck.ι Q z.base).mapIso (θ z)
  have hΘ (z) : S.map (Θ z).hom.op (A.point (X z)) = s z := hu z
  have hΘ' (z) : S.map (Θ z).inv.op (s z) = A.point (X z) := by
    rw [← hΘ z, ← comp, Iso.inv_hom_id, op_id, S.map_id]; rfl
  let ψ {z w : CoGrothendieck F.toSchPseudofunctor} (k : z ⟶ w) :
      (CoGrothendieck.map π).obj (X z) ⟶ (CoGrothendieck.map π).obj (X w) :=
    (Θ z).inv ≫ (CoGrothendieck.map f).map k ≫ (Θ w).hom
  have hψb {z w : CoGrothendieck F.toSchPseudofunctor} (k : z ⟶ w) : (ψ k).base = k.base :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hψ {z w : CoGrothendieck F.toSchPseudofunctor} (k : z ⟶ w) :
      S.map (ψ k).op (A.point (X w)) = A.point (X z) := by
    rw [comp, comp, hΘ, hs, hΘ']
  choose g hg _ using fun (z w : CoGrothendieck F.toSchPseudofunctor) (k : z ⟶ w) =>
    A.exists_lift (a := X z) (c := X w) k.base (ψ k) (hψb k) (hψ k)
  have := U.isGroupoid
  obtain ⟨α, η, nat⟩ := exists_strongTrans_of_total F.toSchPseudofunctor U.toSchPseudofunctor u
    (fun {z w} k => g z w k)
    (fun z => A.map_injective _ _ ((hg z z (𝟙 z)).trans (by
      change (Θ z).inv ≫ (CoGrothendieck.map f).map (𝟙 z) ≫ (Θ z).hom = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
      exact ((CoGrothendieck.map π).map_id _).symm)))
    (fun {x y z} k l => A.map_injective _ _ ((hg x z (k ≫ l)).trans (by
      refine Eq.trans ?_ ((CoGrothendieck.map π).map_comp _ _).symm
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (hg x y k) (hg y z l)).symm
      change (Θ x).inv ≫ (CoGrothendieck.map f).map (k ≫ l) ≫ (Θ z).hom =
        ((Θ x).inv ≫ (CoGrothendieck.map f).map k ≫ (Θ y).hom) ≫
          (Θ y).inv ≫ (CoGrothendieck.map f).map l ≫ (Θ z).hom
      simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc])))
  let H (z : CoGrothendieck F.toSchPseudofunctor) :
      (CoGrothendieck.map α).obj z ≅ X z := (CoGrothendieck.ι _ z.base).mapIso (η z.base z.fiber)
  have nat' {z w : CoGrothendieck F.toSchPseudofunctor} (k : z ⟶ w) :
      (CoGrothendieck.map π).map ((CoGrothendieck.map α).map k) ≫ (CoGrothendieck.map π).map (H w).hom =
        (CoGrothendieck.map π).map (H z).hom ≫ ψ k := by
    rw [← CategoryTheory.Functor.map_comp]
    exact (congrArg (CoGrothendieck.map π).map (nat k)).trans
      (((CoGrothendieck.map π).map_comp _ _).trans (congrArg (_ ≫ ·) (hg z w k)))
  let E (z : CoGrothendieck F.toSchPseudofunctor) :
      (CoGrothendieck.map (α ≫ π)).obj z ≅ (CoGrothendieck.map f).obj z :=
    (CoGrothendieck.map π).mapIso (H z) ≪≫ (Θ z).symm
  obtain ⟨ε, hε⟩ := exists_strongTransIso_of_total (α ≫ π) f
    (NatIso.ofComponents E (fun {z w} k => by
      rw [coGrothendieck_map_comp_map]
      change (CoGrothendieck.map π).map ((CoGrothendieck.map α).map k) ≫
          (CoGrothendieck.map π).map (H w).hom ≫ (Θ w).inv =
        ((CoGrothendieck.map π).map (H z).hom ≫ (Θ z).inv) ≫ (CoGrothendieck.map f).map k
      rw [← Category.assoc, nat' k]
      change (_ ≫ (Θ z).inv ≫ (CoGrothendieck.map f).map k ≫ (Θ w).hom) ≫ (Θ w).inv = _
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
    (fun z => Category.comp_id _)
  refine ⟨α, ε, fun T x => ?_⟩
  rw [hε T x]
  change S.map ((CoGrothendieck.map π).map (H ⟨T, x⟩).hom ≫ (Θ ⟨T, x⟩).inv).op (s ⟨T, x⟩) = _
  rw [comp, hΘ']
  exact A.natural (H ⟨T, x⟩).hom

end HodgeAtoms.Stack
