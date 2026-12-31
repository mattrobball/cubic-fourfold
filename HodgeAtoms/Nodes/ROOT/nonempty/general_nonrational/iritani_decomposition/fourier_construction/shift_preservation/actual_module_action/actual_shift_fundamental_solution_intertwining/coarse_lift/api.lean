module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- An analytic point in the image of the coarse factor to a scheme comes from
a stack object with exactly that evaluation. -/
theorem coarseModuliFactorOver_lift {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    (F : Over S) (f : StackOver.Hom X (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F)))
    (x : ComplexPoint F)
    (hx : complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F)) x ∈
      Set.range (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ f).val)) :
    ∃ t : X.X.toSchPseudofunctor.obj ⟨op S⟩,
      pt (yoneda.obj F.left) ((f.left.app ⟨op S⟩).toFunctor.obj t) = x.left := by
  obtain ⟨z, hz⟩ := hx
  have hb : IsGeometricPointBijection X.X M.left π.left := hπ.2
  obtain ⟨t, ht⟩ := hb.exists_obj ℂ z.val
  refine ⟨t, ?_⟩
  let g := coarseModuliFactorOver hX π hπ f
  obtain ⟨α⟩ := g.property
  have h := hom_eq (yoneda.obj F.left) ((α.app ⟨op S⟩).toNatTrans.app t)
  have he : g.val.left.hom.app (op S) z.val = x.left ≫ 𝟙 F.left :=
    congrArg (fun y : complexAlgebraicSpaceRealization.obj ((Over.post AlgSpace.ofScheme).obj F) =>
      (y.val : S ⟶ F.left)) hz
  rw [Category.comp_id, ← ht] at he
  exact h.symm.trans he

/-- A point of the coarse space lifts to a stack object whose evaluations at a finite
family of maps to one scheme are the evaluations induced on the coarse space. -/
theorem coarseModuliFactorOver_lift_ev {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    {n : ℕ} (F : Over S)
    (f : Fin n → StackOver.Hom X (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F)))
    (u : ↥(complexAlgebraicSpaceRealization.obj M)) :
    ∃ t : X.X.toSchPseudofunctor.obj ⟨op S⟩, ∀ m,
      pt (yoneda.obj F.left) (((f m).left.app ⟨op S⟩).toFunctor.obj t) =
        (((IsHomeomorph.homeomorph
          (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map
            (coarseModuliFactorOver hX π hπ (f m)).val).hom u).left) := by
  have hb : IsGeometricPointBijection X.X M.left π.left := hπ.2
  obtain ⟨t, ht⟩ := hb.exists_obj ℂ u.val
  refine ⟨t, fun m => ?_⟩
  let g := coarseModuliFactorOver hX π hπ (f m)
  obtain ⟨α⟩ := g.property
  have h := hom_eq (yoneda.obj F.left) ((α.app ⟨op S⟩).toNatTrans.app t)
  have hz' : (complexAlgebraicSpaceRealization.map g.val) u =
      complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom u)) :=
    by
    have h2 := (IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).apply_symm_apply
      ((complexAlgebraicSpaceRealization.map g.val) u)
    simpa using h2.symm
  have he : g.val.left.hom.app (op S) u.val =
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom u).left ≫ 𝟙 F.left) :=
    congrArg (fun y : complexAlgebraicSpaceRealization.obj
      ((Over.post AlgSpace.ofScheme).obj F) => (y.val : S ⟶ F.left)) hz'
  rw [Category.comp_id, ← ht] at he
  exact h.symm.trans he

/-- A stack object over the complex numbers whose coarse point lies over the identity
determines a point of the coarse space at which every coarse evaluation is the
evaluation of the object. -/
theorem coarseModuliFactorOver_ev_pt {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    (t : X.X.toSchPseudofunctor.obj ⟨op S⟩)
    (hx : M.hom.hom.app (op S) (pt M.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj t)) = 𝟙 S) :
    ∃ u : ↥(complexAlgebraicSpaceRealization.obj M), ∀ (F : Over S)
      (f : StackOver.Hom X (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F))),
      pt (yoneda.obj F.left) (((f.left.app ⟨op S⟩).toFunctor.obj t)) =
        (((IsHomeomorph.homeomorph
          (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ f).val).hom
            u).left) := by
  refine ⟨(Subtype.mk _ hx : {x : M.left.obj.obj (op S) // M.hom.hom.app (op S) x = 𝟙 S}), fun F f => ?_⟩
  let g := coarseModuliFactorOver hX π hπ f
  obtain ⟨α⟩ := g.property
  have h := hom_eq (yoneda.obj F.left) ((α.app ⟨op S⟩).toNatTrans.app t)
  have hz' : (complexAlgebraicSpaceRealization.map g.val) (Subtype.mk _ hx) =
      complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom (Subtype.mk _ hx))) :=
    by
    have h2 := (IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).apply_symm_apply
      ((complexAlgebraicSpaceRealization.map g.val) (Subtype.mk _ hx))
    exact h2.symm
  have he : g.val.left.hom.app (op S)
      (Subtype.val (Subtype.mk (pt M.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj t)) hx)) =
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom (Subtype.mk _ hx)).left ≫
        𝟙 F.left) :=
    congrArg (fun y : complexAlgebraicSpaceRealization.obj
      ((Over.post AlgSpace.ofScheme).obj F) => (y.val : S ⟶ F.left)) hz'
  rw [Category.comp_id] at he
  exact h.symm.trans he

/-- The coarse evaluation at a stack object whose coarse point is the chart point
of a complex point is the chart evaluation at that complex point. -/
theorem coarseModuliFactorOver_ev_pt_schemeMap {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    (t : X.X.toSchPseudofunctor.obj ⟨op S⟩)
    (hx : M.hom.hom.app (op S) (pt M.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj t)) = 𝟙 S)
    {Z : Over S} (aZ : (Over.post AlgSpace.ofScheme).obj Z ⟶ M) (w : ComplexPoint Z)
    (hw : pt M.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj t) =
      aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)))
    (F : Over S)
    (f : StackOver.Hom X (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F))) :
    pt (yoneda.obj F.left) (((f.left.app ⟨op S⟩).toFunctor.obj t)) =
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ f).val).hom
          ((complexAlgebraicSpaceSchemeMap Z aZ).hom w)).left) := by
  have hval : ((complexAlgebraicSpaceSchemeMap Z aZ).hom w).val =
      pt M.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj t) := by
    rw [hw]
    have hnat := ConcreteCategory.congr_hom (aZ.left.hom.naturality w.left.op) (𝟙 Z.left)
    change aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) =
      M.left.obj.map w.left.op (aZ.left.hom.app (op Z.left) (𝟙 Z.left)) at hnat
    change M.left.obj.map w.left.op (aZ.left.hom.app (op Z.left) (𝟙 Z.left)) =
      aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left))
    exact hnat.symm
  let g := coarseModuliFactorOver hX π hπ f
  obtain ⟨α⟩ := g.property
  have h := hom_eq (yoneda.obj F.left) ((α.app ⟨op S⟩).toNatTrans.app t)
  have hz' : (complexAlgebraicSpaceRealization.map g.val)
        ((complexAlgebraicSpaceSchemeMap Z aZ).hom w) =
      complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom
          ((complexAlgebraicSpaceSchemeMap Z aZ).hom w))) := by
    have h2 := (IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).apply_symm_apply
      ((complexAlgebraicSpaceRealization.map g.val) ((complexAlgebraicSpaceSchemeMap Z aZ).hom w))
    exact h2.symm
  have he : g.val.left.hom.app (op S)
      (((complexAlgebraicSpaceSchemeMap Z aZ).hom w).val) =
      (((IsHomeomorph.homeomorph
        (complexAlgebraicSpaceSchemeMap F (𝟙 ((Over.post AlgSpace.ofScheme).obj F))).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map g.val).hom
          ((complexAlgebraicSpaceSchemeMap Z aZ).hom w)).left ≫ 𝟙 F.left) :=
    congrArg (fun y : complexAlgebraicSpaceRealization.obj
      ((Over.post AlgSpace.ofScheme).obj F) => (y.val : S ⟶ F.left)) hz'
  rw [Category.comp_id, hval] at he
  exact h.symm.trans he

end HodgeAtoms.Stack
