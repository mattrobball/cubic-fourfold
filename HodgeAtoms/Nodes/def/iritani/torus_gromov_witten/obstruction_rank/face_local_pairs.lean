module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInSourceRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.Ideal.AssociatedGraded

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe w

namespace HodgeAtoms
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace Stack

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  (π : RingedToposMorphism R S)
  (M0 : SheafOfModules.{w} (ringCatSheaf S))

/-- To test equality of module sections it suffices to work locally where
two given inverse image ring sections come from a common generalized point. -/
theorem eq_of_forall_pullback_pairs {A0 : Sheaf J CommRingCat.{w}} {U : D}
    {s t : M0.val.obj (op U)}
    (x y : ((Sheaf.ringedInverseImage π.geometric).obj A0).obj.obj (op U))
    (h : ∀ (U' : D) (f : U' ⟶ U) (V : C)
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U')) (z z₂ : A0.obj.obj (op V)),
      cotangentPulledBackRingSections π.geometric (𝟙 _) p z =
        ((Sheaf.ringedInverseImage π.geometric).obj A0).obj.map f.op x →
      cotangentPulledBackRingSections π.geometric (𝟙 _) p z₂ =
        ((Sheaf.ringedInverseImage π.geometric).obj A0).obj.map f.op y →
      M0.val.map f.op s = M0.val.map f.op t) : s = t := by

  have eval_directImage_postcomp {C D : Type w} [SmallCategory C] [SmallCategory D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      (g : GeometricMorphism J K) {W : C} {V : D} {X₁ X₂ : Sheaf K (Type w)}
      (h : X₁ ⟶ X₂)
      (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V))
      (s : (g.R.obj X₁).obj.obj (op W)) :
      h.hom.app (op V) (evaluateDirectImageSection (F := X₁) g a s) =
        evaluateDirectImageSection (F := X₂) g a ((g.R.map h).hom.app (op W) s) := by
    unfold evaluateDirectImageSection
    have h1 : yonedaEquiv.symm ((g.R.map h).hom.app (op W) s) =
        yonedaEquiv.symm s ≫ (sheafToPresheaf J (Type w)).map (g.R.map h) :=
      (yonedaEquiv_symm_naturality_right _ _ _).symm
    rw [h1, (sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm,
      g.adj.homEquiv_naturality_right_symm]
    rfl

  have geometric_L_locally_pulledBack_pair {C D : Type w} [SmallCategory C] [SmallCategory D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      (g : GeometricMorphism J K) (F : Sheaf J (Type w))
      (V : D) (y₁ y₂ : (g.L.obj F).obj.obj (op V)) :
      ({ arrows := fun V' v =>
           ∃ (W : C)
             (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
             (s₁ s₂ : F.obj.obj (op W)),
             (g.L.obj F).obj.map v.op y₁ =
               evaluateDirectImageSection (F := g.L.obj F) g a
                 ((g.adj.unit.app F).hom.app (op W) s₁) ∧
             (g.L.obj F).obj.map v.op y₂ =
               evaluateDirectImageSection (F := g.L.obj F) g a
                 ((g.adj.unit.app F).hom.app (op W) s₂)
         downward_closed := by
           intro V₁ V₂ f ⟨W, a, s₁, s₂, h₁, h₂⟩ g'
           refine ⟨W, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map g'.op a,
             s₁, s₂, ?_, ?_⟩
           · rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h₁,
               ← evaluateDirectImageSection_point_map]
           · rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h₂,
               ← evaluateDirectImageSection_point_map] } : Sieve V) ∈ K V := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : Limits.PreservesFiniteLimits g.L := g.preservesFiniteLimits
    let : Limits.PreservesFiniteProducts g.L := inferInstance
    let : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    let P : Sheaf J (Type w) := MonoidalCategory.tensorObj F F
    let Q : Sheaf K (Type w) := MonoidalCategory.tensorObj (g.L.obj F) (g.L.obj F)
    let e : Q ≅ g.L.obj P := Functor.Monoidal.μIso g.L F F
    have he_fst : e.hom ≫ g.L.map (CartesianMonoidalCategory.fst F F) =
        CartesianMonoidalCategory.fst (g.L.obj F) (g.L.obj F) :=
      Functor.Monoidal.μ_fst g.L F F
    have he_snd : e.hom ≫ g.L.map (CartesianMonoidalCategory.snd F F) =
        CartesianMonoidalCategory.snd (g.L.obj F) (g.L.obj F) :=
      Functor.Monoidal.μ_snd g.L F F
    let z : (g.L.obj P).obj.obj (op V) := e.hom.hom.app (op V) ((y₁, y₂) : Q.obj.obj (op V))
    refine K.superset_covering ?_ (inverseImage_section_locally_pulledBack g P V z)
    intro V' v hv
    rcases hv with ⟨W, a, s, hs⟩
    let s₁ : F.obj.obj (op W) := (CartesianMonoidalCategory.fst F F).hom.app (op W) s
    let s₂ : F.obj.obj (op W) := (CartesianMonoidalCategory.snd F F).hom.app (op W) s
    refine ⟨W, a, s₁, s₂, ?_, ?_⟩
    · have h1 := congrArg (fun t => (g.L.map (CartesianMonoidalCategory.fst F F)).hom.app (op V') t) hs
      have hnatL := congrArg (fun m => m z)
        ((g.L.map (CartesianMonoidalCategory.fst F F)).hom.naturality v.op)
      dsimp only [types_comp_apply] at hnatL
      erw [hnatL] at h1
      have hz1 : (g.L.map (CartesianMonoidalCategory.fst F F)).hom.app (op V) z = y₁ := by
        exact congrArg (fun m => m.hom.app (op V) ((y₁, y₂) : Q.obj.obj (op V))) he_fst
      rw [hz1] at h1
      rw [h1, eval_directImage_postcomp]
      congr 1
      exact (congrArg (fun m => m.hom.app (op W) s)
        (g.adj.unit.naturality (CartesianMonoidalCategory.fst F F))).symm
    · have h2 := congrArg (fun t => (g.L.map (CartesianMonoidalCategory.snd F F)).hom.app (op V') t) hs
      have hnatL := congrArg (fun m => m z)
        ((g.L.map (CartesianMonoidalCategory.snd F F)).hom.naturality v.op)
      dsimp only [types_comp_apply] at hnatL
      erw [hnatL] at h2
      have hz2 : (g.L.map (CartesianMonoidalCategory.snd F F)).hom.app (op V) z = y₂ := by
        exact congrArg (fun m => m.hom.app (op V) ((y₁, y₂) : Q.obj.obj (op V))) he_snd
      rw [hz2] at h2
      rw [h2, eval_directImage_postcomp]
      congr 1
      exact (congrArg (fun m => m.hom.app (op W) s)
        (g.adj.unit.naturality (CartesianMonoidalCategory.snd F F))).symm

  have ringed_unit_eq_geometric_unit {C D : Type w} [SmallCategory C] [SmallCategory D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      (g : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w}) (W : C) (s : A.obj.obj (op W)) :
      let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
        (𝟙 ((Sheaf.ringedInverseImage g).obj A))
      (t.hom.app (op W) s : (g.R.obj (g.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj A))).obj.obj (op W)) =
        (g.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj A)).hom.app (op W) s := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : Limits.PreservesFiniteLimits g.L := g.preservesFiniteLimits
    let : Limits.PreservesFiniteProducts g.L := inferInstance
    let : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    let : Limits.PreservesFiniteProducts g.R := inferInstance
    let : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    let : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
    let E₁ := Sheaf.sheafCommRingEquivCommRingObj J
    let E₂ := Sheaf.sheafCommRingEquivCommRingObj K
    let L' := (finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w)) g.L).1
    let R' := (finiteProductCommRingObjectTransport.1 (Sheaf K (Type w)) (Sheaf J (Type w)) g.R).1
    let tr := finiteProductCommRingObjectTransport.2.2.2.2
      (Sheaf J (Type w)) (Sheaf K (Type w)) g.L g.R g.adj
    let a : L' ⊣ R' := tr.1
    have hU : (a.unit.app (E₁.functor.obj A)).hom =
        g.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj A) :=
      eq_of_heq (tr.2.2.2.1 (E₁.functor.obj A))
    have hA := congrArg (fun m => m.hom.app (op W) s) hU
    have h1 : (E₂.symm.toAdjunction.homEquiv (L'.obj (E₁.functor.obj A))
        (E₂.inverse.obj (L'.obj (E₁.functor.obj A))))
        (𝟙 (E₂.inverse.obj (L'.obj (E₁.functor.obj A)))) =
        𝟙 (L'.obj (E₁.functor.obj A)) := by
      ext
      rfl
    have h2 : a.homEquiv (E₁.functor.obj A) (L'.obj (E₁.functor.obj A))
        (𝟙 (L'.obj (E₁.functor.obj A))) = a.unit.app (E₁.functor.obj A) := by
      rw [Adjunction.homEquiv_unit]
      erw [R'.map_id, Category.comp_id]
    have hComp : (((E₁.toAdjunction.comp a).comp E₂.symm.toAdjunction).homEquiv A
        (E₂.inverse.obj (L'.obj (E₁.functor.obj A)))
        (𝟙 (E₂.inverse.obj (L'.obj (E₁.functor.obj A))))).hom.app (op W) s =
        ((a.unit.app (E₁.functor.obj A)).hom).hom.app (op W) s := by
      rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
      dsimp only [Equiv.trans_apply]
      erw [h1, h2]
      rfl
    exact hComp.trans hA

  let A := (sheafCompose J (forget CommRingCat.{w})).obj A0
  let T := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M0)
  have hsh := (isSheaf_iff_isSheaf_of_type K T.obj).mp T.property _
    (geometric_L_locally_pulledBack_pair π.geometric A U x y)
  refine hsh.isSeparatedFor (fun V f _ => T.obj.map f.op s) s t (fun V f _ => rfl) ?_
  intro U' f ⟨V, p, z, z₂, hx, hy⟩
  apply Eq.symm
  refine h U' f V p z z₂ ?_ ?_
  · have hh := (cotangentPulledBackRingSections_exists π.geometric
      (𝟙 ((Sheaf.ringedInverseImage π.geometric).obj A0)) p).choose_spec z
    exact hh.trans ((congrArg (evaluateDirectImageSection (F := π.geometric.L.obj A)
      π.geometric p) (ringed_unit_eq_geometric_unit π.geometric A0 V z)).trans hx.symm)
  · have hh := (cotangentPulledBackRingSections_exists π.geometric
      (𝟙 ((Sheaf.ringedInverseImage π.geometric).obj A0)) p).choose_spec z₂
    exact hh.trans ((congrArg (evaluateDirectImageSection (F := π.geometric.L.obj A)
      π.geometric p) (ringed_unit_eq_geometric_unit π.geometric A0 V z₂)).trans hy.symm)

end Stack

end HodgeAtoms
