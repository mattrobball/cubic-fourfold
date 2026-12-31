module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.free_abelian_sheaf_elements
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import StacksFrontier.CategoryTheory.Sites.AbelianRestrictionExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_vanishing_of_exact_functors

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.Cohomology.SheafOfSets Stacks.Sites.Elements

namespace HodgeAtoms

universe w w' w'' u

/-- Restriction of abelian sheaves along functors related by a natural transformation. -/
noncomputable def restrictNatTrans {C D : Type u} [SmallCategory C] [SmallCategory D]
    (JC : GrothendieckTopology C) (JD : GrothendieckTopology D) (a b : C ⥤ D)
    [a.IsContinuous JC JD] [b.IsContinuous JC JD] (α : a ⟶ b) :
    b.sheafPushforwardContinuous AddCommGrpCat.{u} JC JD ⟶
      a.sheafPushforwardContinuous AddCommGrpCat.{u} JC JD where
  app N := ⟨{ app := fun X => N.obj.map (α.app X.unop).op
              naturality := fun X Y f => by
                change N.obj.map (b.map f.unop).op ≫ N.obj.map _ =
                  N.obj.map _ ≫ N.obj.map (a.map f.unop).op
                rw [← N.obj.map_comp, ← N.obj.map_comp, ← op_comp, ← op_comp, α.naturality] }⟩
  naturality N N' f := by
    apply Sheaf.hom_ext
    ext X : 2
    exact (f.hom.naturality (α.app X.unop).op).symm

theorem restrictNatTrans_app {C D : Type u} [SmallCategory C] [SmallCategory D]
    (JC : GrothendieckTopology C) (JD : GrothendieckTopology D) (a b : C ⥤ D)
    [a.IsContinuous JC JD] [b.IsContinuous JC JD] (α : a ⟶ b)
    (N : Sheaf JD AddCommGrpCat.{u}) (X : Cᵒᵖ) :
    ((restrictNatTrans JC JD a b α).app N).hom.app X = N.obj.map (α.app X.unop).op := by
  unfold restrictNatTrans
  rfl

theorem isIso_restrictNatTrans_app {C D : Type u} [SmallCategory C] [SmallCategory D]
    (JC : GrothendieckTopology C) (JD : GrothendieckTopology D) (a b : C ⥤ D)
    [a.IsContinuous JC JD] [b.IsContinuous JC JD] (α : a ⟶ b)
    (N : Sheaf JD AddCommGrpCat.{u}) (h : ∀ X, IsIso (N.obj.map (α.app X).op)) :
    IsIso ((restrictNatTrans JC JD a b α).app N) := by
  have : ∀ X, IsIso (((restrictNatTrans JC JD a b α).app N).hom.app X) := fun X => by
    rw [restrictNatTrans_app]; exact h X.unop
  have : IsIso ((restrictNatTrans JC JD a b α).app N).hom := NatIso.isIso_of_isIso_app _
  exact (isIso_iff_of_reflects_iso _ (sheafToPresheaf JC AddCommGrpCat.{u})).1 this

section Homotopy

variable {T B G : Type u} [SmallCategory T] [SmallCategory B] [SmallCategory G]
  (JT : GrothendieckTopology T) (JB : GrothendieckTopology B) (JG : GrothendieckTopology G)
  [HasExt.{w} (Sheaf JT AddCommGrpCat.{u})] [HasExt.{w''} (Sheaf JG AddCommGrpCat.{u})]

/-- Cohomology classes over the elements of a sheaf of sets `L'` on a site `T` which are
restricted from a larger site `B` vanish when the two functors to `B` which compare them with a
third site `G` give a vanishing class there. -/
theorem freeAbelianSheaf_ext_eq_zero_of_homotopy
    {L L' : Sheaf JT (Type u)} (m : L' ⟶ L)
    [HasExt.{w'} (Sheaf (localizedTopology JT L') AddCommGrpCat.{u})]
    (r : T ⥤ B) [r.IsContinuous JT JB]
    (j : CostructuredArrow (yoneda (C := T)) L'.obj ⥤ B)
    [j.IsContinuous (localizedTopology JT L') JB] [j.IsCocontinuous (localizedTopology JT L') JB]
    (q : CostructuredArrow (yoneda (C := T)) L'.obj ⥤ G)
    [q.IsContinuous (localizedTopology JT L') JG] [q.IsCocontinuous (localizedTopology JT L') JG]
    (i : G ⥤ B) [i.IsContinuous JG JB] [i.IsCocontinuous JG JB]
    (ι : j ⟶ CostructuredArrow.proj (yoneda (C := T)) L'.obj ⋙ r) (v : j ⟶ q ⋙ i)
    {K : Sheaf JT AddCommGrpCat.{u}} (K' : Sheaf JB AddCommGrpCat.{u})
    (θ : K ⟶ (r.sheafPushforwardContinuous AddCommGrpCat.{u} JT JB).obj K') [IsIso θ]
    (hι : ∀ X, IsIso (K'.obj.map (ι.app X).op))
    (W : G) (ρ : q ⟶ (Functor.const _).obj W)
    {U : T} (p : L.obj.obj (op U)) (f : i.obj W ⟶ r.obj U)
    (H : ∀ X : CostructuredArrow (yoneda (C := T)) L'.obj,
      ∃ (E : T) (k : X.left ⟶ U) (d₀ d₁ : E ⟶ U) (e : j.obj X ⟶ r.obj E),
        L.obj.map k.op p = m.hom.app (op X.left) (yonedaEquiv X.hom) ∧
        L.obj.map d₀.op p = L.obj.map d₁.op p ∧
        e ≫ r.map d₀ = ι.app X ≫ r.map k ∧
        e ≫ r.map d₁ = v.app X ≫ i.map (ρ.app X) ≫ f)
    {n : ℕ} (ξ : Ext.{w} (freeAbelianSheafOn JT L) K n)
    (g : (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JG).obj (yoneda.obj W) ⟶
      (r.sheafPullback AddCommGrpCat.{u} JT JB ⋙
        i.sheafPushforwardContinuous AddCommGrpCat.{u} JG JB).obj (freeAbelianSheafOn JT L))
    (hg : g.hom.app (op W) ((freeUnit JG (yoneda.obj W)).app (op W) (𝟙 W)) =
      ((r.sheafPullback AddCommGrpCat.{u} JT JB).obj (freeAbelianSheafOn JT L)).obj.map f.op
        (((r.sheafAdjunctionContinuous AddCommGrpCat.{u} JT JB).unit.app
          (freeAbelianSheafOn JT L)).hom.app (op U) ((freeUnit JT L.obj).app (op U) p)))
    [(r.sheafPullback AddCommGrpCat.{u} JT JB).Additive]
    [PreservesFiniteLimits (r.sheafPullback AddCommGrpCat.{u} JT JB)]
    [PreservesFiniteColimits (r.sheafPullback AddCommGrpCat.{u} JT JB)]
    [PreservesFiniteLimits (i.sheafPushforwardContinuous AddCommGrpCat.{u} JG JB)]
    [PreservesFiniteColimits (i.sheafPushforwardContinuous AddCommGrpCat.{u} JG JB)]
    [PreservesFiniteColimits (j.sheafPushforwardContinuous AddCommGrpCat.{u}
      (localizedTopology JT L') JB)]
    [PreservesFiniteColimits (q.sheafPushforwardContinuous AddCommGrpCat.{u}
      (localizedTopology JT L') JG)]
    (h : (Ext.mk₀ g).comp (ξ.mapExactFunctor (r.sheafPullback AddCommGrpCat.{u} JT JB ⋙
      i.sheafPushforwardContinuous AddCommGrpCat.{u} JG JB)) (zero_add n) = 0) :
    (Ext.mk₀ ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JT).map m.hom)).comp ξ
      (zero_add n) = 0 := by
  let A := freeAbelianSheafOn JT L
  let π := inverseImage JT L'
  let rs := r.sheafPushforwardContinuous AddCommGrpCat.{u} JT JB
  let rp := r.sheafPullback AddCommGrpCat.{u} JT JB
  let adj : rp ⊣ rs := r.sheafAdjunctionContinuous AddCommGrpCat.{u} JT JB
  let js := j.sheafPushforwardContinuous AddCommGrpCat.{u} (localizedTopology JT L') JB
  let qs := q.sheafPushforwardContinuous AddCommGrpCat.{u} (localizedTopology JT L') JG
  let is := i.sheafPushforwardContinuous AddCommGrpCat.{u} JG JB
  have : (CostructuredArrow.proj (yoneda (C := T)) L'.obj ⋙ r).IsContinuous
      (localizedTopology JT L') JB := Functor.isContinuous_comp _ _ _ JT _
  have : (q ⋙ i).IsContinuous (localizedTopology JT L') JB :=
    Functor.isContinuous_comp _ _ _ JG _
  let τ0 : rs ⋙ π ⟶ js := restrictNatTrans (localizedTopology JT L') JB j
    (CostructuredArrow.proj (yoneda (C := T)) L'.obj ⋙ r) ι
  let υ0 : is ⋙ qs ⟶ js := restrictNatTrans (localizedTopology JT L') JB j (q ⋙ i) v
  let τ : π ⟶ rp ⋙ js :=
    { app := fun M => π.map (adj.unit.app M) ≫ τ0.app (rp.obj M)
      naturality := fun M N f => by
        rw [Category.assoc]
        refine Eq.trans ?_ (congrArg (π.map (adj.unit.app M) ≫ ·) (τ0.naturality (rp.map f)))
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ τ0.app (rp.obj N)) ?_
        exact (π.map_comp _ _).symm.trans
          ((congrArg π.map (adj.unit.naturality f)).trans (π.map_comp _ _)) }
  let υ : (rp ⋙ is) ⋙ qs ⟶ rp ⋙ js :=
    { app := fun M => υ0.app (rp.obj M)
      naturality := fun M N f => υ0.naturality (rp.map f) }
  have : IsIso (τ0.app K') := isIso_restrictNatTrans_app _ _ _ _ ι K' hι
  let κ0 : rp.obj K ⟶ K' := (adj.homEquiv _ _).symm θ
  have hκ0 : adj.unit.app K ≫ rs.map κ0 = θ :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  let κ : js.obj (rp.obj K) ⟶ π.obj K := js.map κ0 ≫ inv (τ0.app K') ≫ π.map (inv θ)
  have hκ : τ.app K ≫ κ = 𝟙 _ := by
    have h1 : τ0.app (rp.obj K) ≫ js.map κ0 = π.map (rs.map κ0) ≫ τ0.app K' :=
      (τ0.naturality κ0).symm
    change (π.map (adj.unit.app K) ≫ τ0.app (rp.obj K)) ≫ js.map κ0 ≫ inv (τ0.app K') ≫
      π.map (inv θ) = _
    rw [Category.assoc, reassoc_of% h1, IsIso.hom_inv_id_assoc, ← Category.assoc,
      ← π.map_comp, hκ0, ← π.map_comp, IsIso.hom_inv_id, π.map_id]
    rfl
  let rr : pointSheaf (localizedTopology JT L') ⟶
      qs.obj ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JG).obj (yoneda.obj W)) :=
    ofSections (localizedTopology JT L')
      (fun X => (freeUnit JG (yoneda.obj W)).app (op (q.obj X.unop)) (ρ.app X.unop))
      (fun X Y t => by
        have h2 : q.map t.unop ≫ ρ.app X.unop = ρ.app Y.unop :=
          (ρ.naturality t.unop).trans (Category.comp_id _)
        exact (forgetAbelian_naturality (freeUnit JG (yoneda.obj W)) (q.map t.unop).op
          (ρ.app X.unop)).symm.trans
          (congrArg ((freeUnit JG (yoneda.obj W)).app (op (q.obj Y.unop))) h2))
  have hflatπ : PreservesFiniteLimits π := inferInstance
  have hz : (tautologicalUnit JT L' ≫
        π.map ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JT).map m.hom)) ≫ τ.app A =
      (rr ≫ qs.map g) ≫ υ.app A := by
    apply hom_ext_freeUnit
    intro X x
    obtain ⟨E, k, d₀, d₁, e, hk, hd, he₀, he₁⟩ := H X.unop
    let N := rp.obj A
    let a₀ : N.obj.obj (op (r.obj U)) :=
      (adj.unit.app A).hom.app (op U) ((freeUnit JT L.obj).app (op U) p)
    have hu : ∀ {E : T} (d : E ⟶ U), (adj.unit.app A).hom.app (op E)
        ((freeUnit JT L.obj).app (op E) (L.obj.map d.op p)) = N.obj.map (r.map d).op a₀ := by
      intro E d
      refine (congrArg ((adj.unit.app A).hom.app (op E))
        (forgetAbelian_naturality (freeUnit JT L.obj) d.op p)).trans ?_
      exact abelian_naturality (adj.unit.app A).hom d.op ((freeUnit JT L.obj).app (op U) p)
    have hcomp : ∀ {b₁ b₂ b₃ : B} (s : b₁ ⟶ b₂) (t : b₂ ⟶ b₃) (y : N.obj.obj (op b₃)),
        N.obj.map s.op (N.obj.map t.op y) = N.obj.map (s ≫ t).op y := by
      intro b₁ b₂ b₃ s t y
      rw [op_comp, N.obj.map_comp]
      rfl
    have hL : ((tautologicalUnit JT L' ≫ π.map
        ((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JT).map m.hom)) ≫ τ.app A).hom.app X
          ((freeUnit (localizedTopology JT L') _).app X x) =
        N.obj.map (ι.app X.unop).op ((adj.unit.app A).hom.app (op X.unop.left)
          ((freeUnit JT L.obj).app (op X.unop.left)
            (m.hom.app (op X.unop.left) (yonedaEquiv X.unop.hom)))) := by
      refine congrArg (fun y => N.obj.map (ι.app X.unop).op
        ((adj.unit.app A).hom.app (op X.unop.left) y)) ?_
      refine Eq.trans (congrArg (((Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JT).map
        m.hom).hom.app (op X.unop.left)) (tautologicalUnit_freeUnit JT L' X x)) ?_
      exact freeAbelianSheaf_map_freeUnit JT m.hom (op X.unop.left) (yonedaEquiv X.unop.hom)
    have hR : ((rr ≫ qs.map g) ≫ υ.app A).hom.app X
          ((freeUnit (localizedTopology JT L') _).app X x) =
        N.obj.map (v.app X.unop).op (N.obj.map (i.map (ρ.app X.unop)).op (N.obj.map f.op a₀)) := by
      refine congrArg (N.obj.map (v.app X.unop).op) ?_
      refine Eq.trans (congrArg (g.hom.app (op (q.obj X.unop))) (ofSections_freeUnit _ _ _ X x)) ?_
      have h1 := forgetAbelian_naturality (freeUnit JG (yoneda.obj W)) (ρ.app X.unop).op (𝟙 W)
      have h2 : ρ.app X.unop ≫ 𝟙 W = ρ.app X.unop := Category.comp_id _
      refine Eq.trans (congrArg (g.hom.app (op (q.obj X.unop)))
        ((congrArg ((freeUnit JG (yoneda.obj W)).app (op (q.obj X.unop))) h2).symm.trans h1)) ?_
      refine (abelian_naturality g.hom (ρ.app X.unop).op _).trans ?_
      exact congrArg (N.obj.map (i.map (ρ.app X.unop)).op) hg
    rw [hL, hR, ← hk, hu, hcomp, hcomp, hcomp, Category.assoc, ← he₀, ← he₁, ← hcomp, ← hcomp, ← hu, ← hu, hd]
  have hE : PreservesFiniteLimits (extensionByZero JT L') :=
    have := Stacks.Sites.LocalizationShriek.preservesFiniteLimits_sheafPullback L'.obj JT
    preservesFiniteLimits_of_natIso (Functor.sheafPullbackConstruction.sheafPullbackIso
      (CostructuredArrow.proj (yoneda (C := T)) L'.obj) AddCommGrpCat.{u}
      (localizedTopology JT L') JT).symm
  have : PreservesFiniteColimits (extensionByZero JT L') :=
    have := (extensionByZeroAdjunction JT L').leftAdjoint_preservesColimits
    inferInstance
  have := isIso_tautologicalUnit_adjoint JT L'
  refine ext_eq_zero_of_adjunction (extensionByZeroAdjunction JT L')
    (((extensionByZeroAdjunction JT L').homEquiv _ _).symm (tautologicalUnit JT L')) _ ?_
  let φ : freeAbelianSheafOn JT L' ⟶ A :=
    (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JT).map m.hom
  have h5 : (Ext.mk₀ (tautologicalUnit JT L')).comp
      (((Ext.mk₀ φ).comp ξ (zero_add n)).mapExactFunctor π) (zero_add n) = 0 := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]
    exact ext_mapExactFunctor_eq_zero_of_retraction π (rp ⋙ js) (rp ⋙ is) qs τ υ ξ κ hκ _ g rr
      hz h
  rw [Equiv.apply_symm_apply]
  exact h5

end Homotopy

end HodgeAtoms
