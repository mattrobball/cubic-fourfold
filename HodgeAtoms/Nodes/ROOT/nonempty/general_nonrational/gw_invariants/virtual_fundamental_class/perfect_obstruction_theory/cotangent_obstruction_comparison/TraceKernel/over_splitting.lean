module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_module_over_right_adjoint

public section
open CategoryTheory
namespace HodgeAtoms.Stack
universe w

/-- The equation behind the section `t`: both sides agree after the unit. -/
private theorem splitting_chase {E : Type*} [Category* E] {n m u y k : E}
    {η : n ⟶ m} {t : m ⟶ u} {l : n ⟶ k} {b : k ⟶ u} {q : u ⟶ y} {p : k ⟶ n}
    {a : n ⟶ y} {e : m ⟶ y} (h : η ≫ t = l ≫ b) (h₂ : b ≫ q = p ≫ a)
    (hl : l ≫ p = 𝟙 n) (h₃ : a = η ≫ e) : η ≫ t ≫ q = η ≫ e := by
  rw [← Category.assoc, h, Category.assoc, h₂, ← Category.assoc, hl, Category.id_comp, h₃]

/-- Let `L` be extension of scalars along a map of sheaves of rings. A section
over `V` of a map `p : X ⟶ N` gives a section over `V` of every map `q` that
extends `L p` up to an isomorphism `e`. Its values on the image of `N` are the
values of the given section followed by the adjoint of `b`. -/
theorem overSplitting_of_adjunction
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {B R : Sheaf J RingCat.{w}} (α : B ⟶ R)
    {L : SheafOfModules.{w} B ⥤ SheafOfModules.{w} R}
    (adj : L ⊣ SheafOfModules.restrictScalars.{w} α)
    {X N : SheafOfModules.{w} B} (p : X ⟶ N) {U Y : SheafOfModules.{w} R}
    (b : L.obj X ⟶ U) (q : U ⟶ Y) (e : L.obj N ≅ Y) (hb : b ≫ q = L.map p ≫ e.hom)
    (V : C) (l : N.over V ⟶ X.over V) (hl : l ≫ p.over V = 𝟙 _) :
    ∃ t : Y.over V ⟶ U.over V, t ≫ q.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : N.val.obj ((Over.forget V).op.obj T)),
        (t.val.app T).hom
          ((((adj.homEquiv _ _) e.hom).val.app ((Over.forget V).op.obj T)).hom x) =
        (((adj.homEquiv _ _) b).val.app ((Over.forget V).op.obj T)).hom
          ((l.val.app T).hom x) := by
  let G := SheafOfModules.restrictScalars.{w} ((J.overPullback RingCat.{w} V).map α)
  have hbij := fun Z => bijective_over_restrictScalars_unit.{w, w, w} α V adj N Z
  obtain ⟨t, ht⟩ := (hbij (U.over V)).2 (l ≫ ((adj.homEquiv _ _) b).over V)
  have ht' : (adj.unit.app N).over V ≫ G.map t = l ≫ ((adj.homEquiv _ _) b).over V := ht
  have h₁ : (adj.homEquiv _ _) b ≫ (SheafOfModules.restrictScalars.{w} α).map q =
      p ≫ (adj.homEquiv _ _) e.hom :=
    (adj.homEquiv_naturality_right b q).symm.trans
      ((congrArg (adj.homEquiv _ _) hb).trans (adj.homEquiv_naturality_left p e.hom))
  have h₂ : ((adj.homEquiv _ _) b).over V ≫ G.map (q.over V) =
      p.over V ≫ ((adj.homEquiv _ _) e.hom).over V :=
    ((SheafOfModules.overFunctor B V).map_comp _ _).symm.trans
      ((congrArg (SheafOfModules.overFunctor B V).map h₁).trans
        ((SheafOfModules.overFunctor B V).map_comp _ _))
  have h₃ : ((adj.homEquiv _ _) e.hom).over V =
      (adj.unit.app N).over V ≫ G.map (e.hom.over V) :=
    (congrArg (SheafOfModules.overFunctor B V).map (adj.homEquiv_unit _ _ _)).trans
      ((SheafOfModules.overFunctor B V).map_comp _ _)
  have hq : t ≫ q.over V = e.hom.over V :=
    (hbij (Y.over V)).1 ((congrArg (fun f => (adj.unit.app N).over V ≫ f)
      (G.map_comp t (q.over V))).trans (splitting_chase ht' h₂ hl h₃))
  refine ⟨e.inv.over V ≫ t, ?_, fun T x => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (e.inv.over V ≫ ·) hq).trans ?_)
    exact ((SheafOfModules.overFunctor R V).map_comp _ _).symm.trans
      ((congrArg (SheafOfModules.overFunctor R V).map e.inv_hom_id).trans
        ((SheafOfModules.overFunctor R V).map_id _))
  · have hv := congrArg (fun f => (f.val.app T).hom x) ht'
    have he : ∀ y : (L.obj N).val.obj ((Over.forget V).op.obj T),
        (e.inv.val.app ((Over.forget V).op.obj T)).hom
          ((e.hom.val.app ((Over.forget V).op.obj T)).hom y) = y := fun y =>
      congrArg (fun f => (f.val.app ((Over.forget V).op.obj T)).hom y) e.hom_inv_id
    have hu := congrArg (fun f => (f.val.app ((Over.forget V).op.obj T)).hom x)
      (adj.homEquiv_unit _ _ e.hom)
    exact (congrArg (fun y => (t.val.app T).hom
      ((e.inv.val.app ((Over.forget V).op.obj T)).hom y)) hu).trans
        ((congrArg (t.val.app T).hom (he _)).trans hv)

end HodgeAtoms.Stack
