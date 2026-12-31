module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInSourceRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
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

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- The conormal module `K ⊗_A O_F` of a morphism `i : F ⟶ X` of Deligne–Mumford stacks, where
`A = i⁻¹ O_X` and `K` is the kernel of the structure map `A ⟶ O_F` on the small étale site. -/
@[blueprint "dm_conormal_module"]
def dmConormalModule {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) :=
  cotangentKernelInQuotientRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap

/-- The sections of `A = i⁻¹ O_X` over an étale object of `F`. -/
abbrev dmConormalAmbientRing {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) :
    Sheaf (etaleTopology F.toSchPseudofunctor) CommRingCat.{u + 1} :=
  (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
    (structureSheafCommRing X.toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `K ⟶ A` of the kernel of `A = i⁻¹ O_X ⟶ O_F`, on sections. -/
def dmConormalKernelInclusion {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    (dmConormalAmbientRing i hX hF).obj.obj (op V) :=
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _)
    ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))))).val.app (op V) x

set_option backward.isDefEq.respectTransparency false in
/-- The map `K ⟶ K ⊗_A O_F = C_{F/X}`, on sections. -/
def dmConormalClass {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    (dmConormalModule i hX hF).val.obj (op V) :=
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app
    (cotangentKernelInSourceRing.{u + 1} φ)).val.app (op V) x

/-- The section of `A = i⁻¹ O_X` obtained by pulling back a function `s` on an étale object `W`
of `X` along a section of the inverse image of the sheaf represented by `W`. -/
def dmConormalPulledBackFunction {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W)) :
    (dmConormalAmbientRing i hX hF).obj.obj (op V) :=
  cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i hX hF).geometric
    (𝟙 (dmConormalAmbientRing i hX hF)) a s

/-- Evaluate a section of the direct image of a module along a section of the inverse image
of the sheaf represented by an étale object. -/
def dmEvaluateDirectImage {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.obj
      (op W)) :
    M.val.obj (op V) :=
  evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)
    (inducedEtaleRingedToposMorphism i hX hF).geometric a y

/-- A morphism `d : C_{F/X} ⟶ i^* Ω_{X/Y}` is the conormal differential when it sends the class
of a section `x` of `K` to `d x`: whenever `x` is the pullback of a function `s` on an étale
object of `X`, the class of `x` goes to the pullback of `d s`. -/
@[blueprint "is_dm_conormal_differential"]
def IsDmConormalDifferential {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (d : dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1) : Prop :=
  let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap
  ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)),
    dmConormalKernelInclusion i hX hF V x = dmConormalPulledBackFunction i hX hF a s →
    d.val.app (op V) (dmConormalClass i hX hF V x) =
      dmEvaluateDirectImage i hX hF _ a
        (((dmModulePullbackAdj i hX hF).unit.app Ω.1).val.app (op W) (Ω.2.d s))

section ConormalDifferentialHelpers

open MonoidalCategory CartesianMonoidalCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

universe w

private theorem eval_directImage_nat_arg {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {W : C} {V₁ V₂ : D} {X' : Sheaf K (Type w)}
    (f : V₁ ⟶ V₂)
    (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V₂))
    (s : (g.R.obj X').obj.obj (op W)) :
    X'.obj.map f.op (evaluateDirectImageSection (F := X') g a s) =
      evaluateDirectImageSection (F := X') g
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op a) s := by
  unfold evaluateDirectImageSection
  exact (congrArg (fun m => m a)
    (((g.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm s))).hom.naturality f.op)).symm

private theorem eval_directImage_postcomp {C D : Type w} [SmallCategory C] [SmallCategory D]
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

private theorem geometric_L_locally_pulledBack {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (F : Sheaf J (Type w))
    (V : D) (y : (g.L.obj F).obj.obj (op V)) :
    ({ arrows := fun V' v =>
         ∃ (W : C)
           (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
           (s : F.obj.obj (op W)),
           (g.L.obj F).obj.map v.op y =
             evaluateDirectImageSection (F := g.L.obj F) g a
               ((g.adj.unit.app F).hom.app (op W) s)
       downward_closed := by
         intro V₁ V₂ f ⟨W, a, s, h⟩ g'
         refine ⟨W, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map g'.op a, s, ?_⟩
         rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h,
           eval_directImage_nat_arg] } : Sieve V) ∈ K V := by
  let P : (V : D) → (g.L.obj F).obj.obj (op V) → Prop := fun V y =>
    ({ arrows := fun V' v =>
         ∃ (W : C)
           (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
           (s : F.obj.obj (op W)),
           (g.L.obj F).obj.map v.op y =
             evaluateDirectImageSection (F := g.L.obj F) g a
               ((g.adj.unit.app F).hom.app (op W) s)
       downward_closed := by
         intro V₁ V₂ f ⟨W, a, s, h⟩ g'
         refine ⟨W, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map g'.op a, s, ?_⟩
         rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h,
           eval_directImage_nat_arg] } : Sieve V) ∈ K V
  have hP_map : ∀ {V₁ V₂ : D} (f : V₁ ⟶ V₂) (y : (g.L.obj F).obj.obj (op V₂)),
      P V₂ y → P V₁ ((g.L.obj F).obj.map f.op y) := by
    intro V₁ V₂ f y hy
    refine K.superset_covering ?_ (K.pullback_stable f hy)
    intro V₃ g' ⟨W, a, s, h⟩
    refine ⟨W, a, s, ?_⟩
    rw [← h, ← types_comp_apply ((g.L.obj F).obj.map f.op) ((g.L.obj F).obj.map g'.op),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
  have hP_local : ∀ {V : D} (y : (g.L.obj F).obj.obj (op V)) (R : Sieve V),
      R ∈ K V → (∀ ⦃V' : D⦄ (f : V' ⟶ V), R f → P V' ((g.L.obj F).obj.map f.op y)) → P V y := by
    intro V y R hR hloc
    refine K.transitive hR _ ?_
    intro V' f hf
    refine K.superset_covering ?_ (hloc f hf)
    intro V'' g' ⟨W, a, s, h⟩
    refine ⟨W, a, s, ?_⟩
    rw [← h, ← types_comp_apply ((g.L.obj F).obj.map f.op) ((g.L.obj F).obj.map g'.op),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
  let U_pre : Dᵒᵖ ⥤ Type w :=
    { obj := fun V => { y : (g.L.obj F).obj.obj V // P V.unop y }
      map := fun {V₂ V₁} f => TypeCat.ofHom fun y =>
        ⟨(g.L.obj F).obj.map f y.1, by
          induction V₂ with | op V₂ =>
          induction V₁ with | op V₁ =>
          exact hP_map f.unop y.1 y.2⟩
      map_id := fun V => by
        ext ⟨y, hy⟩
        exact congrArg (fun m => m y) ((g.L.obj F).obj.map_id V)
      map_comp := fun {V₃ V₂ V₁} f₁ f₂ => by
        ext ⟨y, hy⟩
        exact congrArg (fun m => m y) ((g.L.obj F).obj.map_comp f₁ f₂) }
  have hU_sheaf : Presheaf.IsSheaf K U_pre := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro V R hR x hx
    have hGL : Presieve.IsSheafFor (g.L.obj F).obj R.arrows :=
      (isSheaf_iff_isSheaf_of_type K (g.L.obj F).obj).mp (g.L.obj F).property R hR
    let x' : Presieve.FamilyOfElements (g.L.obj F).obj R.arrows := fun V' f hf => (x f hf).1
    have hx' : x'.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomp
      exact congrArg Subtype.val (hx g₁ g₂ hf₁ hf₂ hcomp)
    obtain ⟨y, hy_amalg, hy_uniq⟩ := hGL x' hx'
    have hyP : P V y := by
      refine hP_local y R hR ?_
      intro V' f hf
      rw [hy_amalg f hf]
      exact (x f hf).2
    refine ⟨⟨y, hyP⟩, ?_, ?_⟩
    · intro V' f hf
      exact Subtype.ext (hy_amalg f hf)
    · intro ⟨y', hy'⟩ hy'_amalg
      exact Subtype.ext (hy_uniq y' (fun V' f hf => congrArg Subtype.val (hy'_amalg f hf)))
  let U : Sheaf K (Type w) := ⟨U_pre, hU_sheaf⟩
  let ιU : U ⟶ g.L.obj F :=
    ⟨{ app := fun V => TypeCat.ofHom fun y => y.1
       naturality := fun _ _ _ => rfl }⟩
  let m_of : ∀ (W : C) (s : F.obj.obj (op W)),
      g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W)) ⟶ U := fun W s =>
    let Y_W := (presheafToSheaf J (Type w)).obj (yoneda.obj W)
    let f_s : Y_W ⟶ F :=
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).symm (yonedaEquiv.symm s)
    ⟨{ app := fun V' => match V' with
        | op V' => TypeCat.ofHom fun a =>
            ⟨(g.L.map f_s).hom.app (op V') a, by
              refine K.superset_covering ?_ (K.top_mem V')
              intro V'' v _
              refine ⟨W, (g.L.obj Y_W).obj.map v.op a, s, ?_⟩
              have hnat := congrArg (fun m => m a) ((g.L.map f_s).hom.naturality v.op)
              dsimp only [types_comp_apply] at hnat
              rw [← hnat]
              unfold evaluateDirectImageSection
              have h1 : yonedaEquiv.symm ((g.adj.unit.app F).hom.app (op W) s) =
                  yonedaEquiv.symm s ≫ (sheafToPresheaf J (Type w)).map (g.adj.unit.app F) :=
                (yonedaEquiv_symm_naturality_right _ _ _).symm
              rw [h1, (sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm]
              have h2 : (g.adj.homEquiv Y_W (g.L.obj F)).symm (f_s ≫ g.adj.unit.app F) =
                  g.L.map f_s := by
                have h3 : (g.adj.homEquiv Y_W (g.L.obj F)) (g.L.map f_s) =
                    f_s ≫ g.adj.unit.app F := by
                  simp [Adjunction.homEquiv_unit]
                rw [← h3]
                exact (g.adj.homEquiv Y_W (g.L.obj F)).symm_apply_apply (g.L.map f_s)
              exact congrArg (fun m => m.hom.app (op V'') ((g.L.obj Y_W).obj.map v.op a)) h2.symm⟩
       naturality := fun {V₁ V₂} v => by
         induction V₁ with | op V₁ =>
         induction V₂ with | op V₂ =>
         ext a
         exact congrArg (fun m => m a) ((g.L.map f_s).hom.naturality v) }⟩
  let ηU_val : ∀ (W : C) (s : F.obj.obj (op W)), (g.R.obj U).obj.obj (op W) := fun W s =>
    yonedaEquiv
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) (g.R.obj U))
        ((g.adj.homEquiv _ U) (m_of W s)))
  have hι_ηU : ∀ (W : C) (s : F.obj.obj (op W)),
      (g.R.map ιU).hom.app (op W) (ηU_val W s) = (g.adj.unit.app F).hom.app (op W) s := by
    intro W s
    dsimp only [ηU_val]
    let Y_W := (presheafToSheaf J (Type w)).obj (yoneda.obj W)
    let f_s : Y_W ⟶ F :=
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).symm (yonedaEquiv.symm s)
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_naturality_right, ← yonedaEquiv_symm_naturality_right,
      Equiv.symm_apply_apply]
    have hcomp : m_of W s ≫ ιU = g.L.map f_s := by
      ext V' a
      induction V' with | op V' => rfl
    have h3 : (g.adj.homEquiv Y_W (g.L.obj F)) (g.L.map f_s) = f_s ≫ g.adj.unit.app F := by
      simp [Adjunction.homEquiv_unit]
    erw [← (sheafificationAdjunction J (Type w)).homEquiv_naturality_right]
    rw [← g.adj.homEquiv_naturality_right, hcomp, h3,
      (sheafificationAdjunction J (Type w)).homEquiv_naturality_right,
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).apply_symm_apply]
    rfl
  have hRι_inj : ∀ {W : C} (t₁ t₂ : (g.R.obj U).obj.obj (op W)),
      (g.R.map ιU).hom.app (op W) t₁ = (g.R.map ιU).hom.app (op W) t₂ → t₁ = t₂ := by
    intro W t₁ t₂ h
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm.injective
    apply (g.adj.homEquiv _ _).symm.injective
    ext V' a
    induction V' with | op V' =>
    have h' := congrArg (fun t => evaluateDirectImageSection (F := g.L.obj F) g a t) h
    rw [← eval_directImage_postcomp g ιU, ← eval_directImage_postcomp g ιU] at h'
    exact h'
  let ηU : F ⟶ g.R.obj U :=
    ⟨{ app := fun W => match W with
        | op W => TypeCat.ofHom fun s => ηU_val W s
       naturality := fun {W₁ W₂} f => by
         induction W₁ with | op W₁ =>
         induction W₂ with | op W₂ =>
         ext s
         apply hRι_inj
         have hnat := congrArg (fun m => m (ηU_val W₁ s)) ((g.R.map ιU).hom.naturality f)
         have hnat2 := congrArg (fun m => m s) ((g.adj.unit.app F).hom.naturality f)
         dsimp only [CategoryTheory.Functor.id_obj, types_comp_apply] at hnat hnat2
         change (g.R.map ιU).hom.app (op W₂) (ηU_val W₂ (F.obj.map f s)) =
           (g.R.map ιU).hom.app (op W₂) ((g.R.obj U).obj.map f (ηU_val W₁ s))
         rw [hι_ηU, hnat, hι_ηU]
         exact hnat2 }⟩
  have hηU_comp : ηU ≫ g.R.map ιU = g.adj.unit.app F := by
    ext W s
    induction W with | op W =>
    exact hι_ηU W s
  let r : g.L.obj F ⟶ U := (g.adj.homEquiv F U).symm ηU
  have hr_comp : r ≫ ιU = 𝟙 (g.L.obj F) := by
    dsimp only [r]
    rw [← g.adj.homEquiv_naturality_right_symm, hηU_comp]
    have h1 : (g.adj.homEquiv F (g.L.obj F)) (𝟙 (g.L.obj F)) = g.adj.unit.app F := by
      simp [Adjunction.homEquiv_unit]
    rw [← h1]
    exact (g.adj.homEquiv F (g.L.obj F)).symm_apply_apply (𝟙 (g.L.obj F))
  have heq : (r.hom.app (op V) y).1 = y :=
    congrArg (fun m => m.hom.app (op V) y) hr_comp
  rw [← heq]
  exact (r.hom.app (op V) y).2

private theorem geometric_L_locally_pulledBack_pair {C D : Type w} [SmallCategory C] [SmallCategory D]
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
             eval_directImage_nat_arg]
         · rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h₂,
             eval_directImage_nat_arg] } : Sieve V) ∈ K V := by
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
  refine K.superset_covering ?_ (geometric_L_locally_pulledBack g P V z)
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

private theorem ringed_unit_eq_geometric_unit {C D : Type w} [SmallCategory C] [SmallCategory D]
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

private theorem conormal_eval_pullback_eq {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {X' : Sheaf K (Type w)}
    (D_X : (sheafCompose J (forget CommRingCat.{w})).obj A ⟶ g.R.obj X')
    {W : C} {V : D}
    (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V))
    (s : A.obj.obj (op W)) :
    ((g.adj.homEquiv _ _).symm D_X).hom.app (op V)
        (cotangentPulledBackRingSections g (𝟙 ((Sheaf.ringedInverseImage g).obj A)) a s) =
      evaluateDirectImageSection (F := X') g a (D_X.hom.app (op W) s) := by
  let A_T := (sheafCompose J (forget CommRingCat.{w})).obj A
  have h1 := (cotangentPulledBackRingSections_exists g
    (𝟙 ((Sheaf.ringedInverseImage g).obj A)) a).choose_spec s
  have h1' : cotangentPulledBackRingSections g (𝟙 ((Sheaf.ringedInverseImage g).obj A)) a s =
      evaluateDirectImageSection (F := g.L.obj A_T) g a
        ((g.adj.unit.app A_T).hom.app (op W) s) := by
    exact h1.trans (congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
      (ringed_unit_eq_geometric_unit g A W s))
  rw [h1']
  unfold evaluateDirectImageSection
  have h2 : yonedaEquiv.symm ((g.adj.unit.app A_T).hom.app (op W) s) =
      yonedaEquiv.symm s ≫ (sheafToPresheaf J (Type w)).map (g.adj.unit.app A_T) :=
    (yonedaEquiv_symm_naturality_right _ _ _).symm
  have h3 : yonedaEquiv.symm (D_X.hom.app (op W) s) =
      yonedaEquiv.symm s ≫ (sheafToPresheaf J (Type w)).map D_X :=
    (yonedaEquiv_symm_naturality_right _ _ _).symm
  rw [h2, h3, (sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm,
    (sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm]
  have h6 : g.adj.unit.app A_T ≫ g.R.map ((g.adj.homEquiv A_T X').symm D_X) = D_X := by
    have h := (g.adj.homEquiv A_T X').apply_symm_apply D_X
    rw [Adjunction.homEquiv_unit] at h
    exact h
  let yS : yoneda.obj W ⟶ A_T.obj := yonedaEquiv.symm s
  have h7 : ((g.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm yS ≫
        g.adj.unit.app A_T)) ≫ (g.adj.homEquiv A_T X').symm D_X =
      (g.adj.homEquiv _ _).symm
        (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm yS ≫ D_X) := by
    rw [← g.adj.homEquiv_naturality_right_symm, Category.assoc, h6]
    rfl
  exact congrArg (fun m => m.hom.app (op V) a) h7

private theorem eval_directImage_bin {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {V : C} {U : D}
    {X₁ X₂ X₃ : Sheaf K (Type w)}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (m : MonoidalCategory.tensorObj X₁ X₂ ⟶ X₃)
    (a₁ : (g.R.obj X₁).obj.obj (op V)) (a₂ : (g.R.obj X₂).obj.obj (op V)) :
    letI : MonoidalCategory (Sheaf J (Type w)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    letI : MonoidalCategory (Sheaf K (Type w)) :=
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    letI : Limits.PreservesFiniteProducts g.R := inferInstance
    letI : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
    evaluateDirectImageSection (F := X₃) g p
      ((Functor.LaxMonoidal.μ g.R X₁ X₂ ≫ g.R.map m).hom.app (op V) (a₁, a₂)) =
      m.hom.app (op U)
        (evaluateDirectImageSection (F := X₁) g p a₁,
         evaluateDirectImageSection (F := X₂) g p a₂) := by
  let : MonoidalCategory (Sheaf J (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts g.R := inferInstance
  let : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
  let lv : ∀ {Z : Sheaf J (Type w)}, Z.obj.obj (op V) → (Y ⟶ Z) := fun z =>
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) _).symm (yonedaEquiv.symm z)
  have N : ∀ {Z Z' : Sheaf J (Type w)} (h : Z ⟶ Z') (z : Z.obj.obj (op V)),
      lv (h.hom.app (op V) z) = lv z ≫ h := by
    intro Z Z' h z
    simp only [lv]
    rw [← yonedaEquiv_symm_naturality_right]
    exact (sheafificationAdjunction J _).homEquiv_naturality_right_symm _ _
  have NP : ∀ {Z Z' : Sheaf J (Type w)} (b₁ : Z.obj.obj (op V)) (b₂ : Z'.obj.obj (op V)),
      lv (Z := MonoidalCategory.tensorObj Z Z')
        ((b₁, b₂) : Z.obj.obj (op V) × Z'.obj.obj (op V)) =
        CartesianMonoidalCategory.lift (lv b₁) (lv b₂) := by
    intro Z Z' b₁ b₂
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst]; exact (N (CartesianMonoidalCategory.fst Z Z') _).symm
    · rw [CartesianMonoidalCategory.lift_snd]; exact (N (CartesianMonoidalCategory.snd Z Z') _).symm
  let ev : ∀ {Z' : Sheaf K (Type w)}, (Y ⟶ g.R.obj Z') → (g.L.obj Y ⟶ Z') :=
    fun {Z'} h => (g.adj.homEquiv Y Z').symm h
  have E2 : ∀ (f1 : Y ⟶ g.R.obj X₁) (f2 : Y ⟶ g.R.obj X₂),
      ev (CartesianMonoidalCategory.lift f1 f2 ≫ Functor.LaxMonoidal.μ g.R X₁ X₂ ≫
          g.R.map m) =
        CartesianMonoidalCategory.lift (ev f1) (ev f2) ≫ m := by
    intro f1 f2
    simp only [ev]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Adjunction.homEquiv_counit,
        Adjunction.homEquiv_counit, Category.assoc]
      erw [← g.adj.counit_naturality (CartesianMonoidalCategory.fst X₁ X₂)]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_fst]
      rw [CartesianMonoidalCategory.lift_fst]
    · rw [CartesianMonoidalCategory.lift_snd, Adjunction.homEquiv_counit,
        Adjunction.homEquiv_counit, Category.assoc]
      erw [← g.adj.counit_naturality (CartesianMonoidalCategory.snd X₁ X₂)]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_snd]
      rw [CartesianMonoidalCategory.lift_snd]
  change (ev (lv _)).hom.app (op U) p = _
  erw [N (Functor.LaxMonoidal.μ g.R X₁ X₂ ≫ g.R.map m) ((a₁, a₂) : _ × _), NP, E2]
  rfl

private theorem eval_directImage_add {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : Sheaf.RingedToposMorphism B B')
    (M' : SheafOfModules.{w} (ringCatSheaf B'))
    {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (y₁ y₂ : ((Sheaf.moduleDirectImage g).obj M').val.obj (op V)) :
    let F' := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M'
    @Eq (M'.val.obj (op U))
      (evaluateDirectImageSection (F := F') g.geometric p (y₁ + y₂))
      ((@id (M'.val.obj (op U)) (evaluateDirectImageSection (F := F') g.geometric p y₁)) +
        (@id (M'.val.obj (op U)) (evaluateDirectImageSection (F := F') g.geometric p y₂))) := by
  let F' := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M'
  let : MonoidalCategory (Sheaf K (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : AddGrpObj F' := Sheaf.moduleSheafAdditiveObject B' M'
  exact eval_directImage_bin g.geometric p (AddMonObj.add (X := F')) y₁ y₂

private theorem eval_directImage_smul {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : Sheaf.RingedToposMorphism B B')
    (M' : SheafOfModules.{w} (ringCatSheaf B'))
    {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (r : B.obj.obj (op V))
    (y : ((Sheaf.moduleDirectImage g).obj M').val.obj (op V)) :
    let F' := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M'
    @Eq (M'.val.obj (op U))
      (evaluateDirectImageSection (F := F') g.geometric p (r • y))
      ((cotangentPulledBackRingSections g.geometric g.structureMap p r) •
        (@id (M'.val.obj (op U)) (evaluateDirectImageSection (F := F') g.geometric p y))) := by
  let F' := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M'
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj B'
  let : MonoidalCategory (Sheaf J (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts g.geometric.R := inferInstance
  let : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let t_g : B ⟶ (Sheaf.ringedDirectImage g.geometric).obj B' :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv B B' g.structureMap
  have hsmul : (r • y : ((Sheaf.moduleDirectImage g).obj M').val.obj (op V)) =
      (Functor.LaxMonoidal.μ g.geometric.R SR F' ≫
        g.geometric.R.map (Sheaf.moduleSheafScalarAction B' M')).hom.app (op V)
        (t_g.hom.app (op V) r, y) := by
    let aR := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map t_g
    let fR := RingCat.Hom.hom (aR.hom.app (op V))
    let y0 : (ModuleCat.restrictScalars fR).obj
        ((Sheaf.moduleDirectImageOverDirectImageRing g M').val.obj (op V)) := y
    erw [ModuleCat.restrictScalars.smul_def fR r y0]
    rfl
  have hr := (cotangentPulledBackRingSections_exists g.geometric g.structureMap p).choose_spec r
  change cotangentPulledBackRingSections g.geometric g.structureMap p r =
    evaluateDirectImageSection (F := SR) g.geometric p (t_g.hom.app (op V) r) at hr
  rw [hr]
  change evaluateDirectImageSection (F := F') g.geometric p (r • y) = _
  rw [hsmul]
  exact eval_directImage_bin g.geometric p (Sheaf.moduleSheafScalarAction B' M')
    (t_g.hom.app (op V) r) y

private theorem cotangentPulledBackRingSections_comp {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {B B' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ B) (b : B ⟶ B')
    {W : C} {V : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V))
    (s : A.obj.obj (op W)) :
    cotangentPulledBackRingSections g (a ≫ b) p s =
      b.hom.app (op V) (cotangentPulledBackRingSections g a p s) := by
  let FB := (sheafCompose K (forget CommRingCat.{w})).obj B
  let FB' := (sheafCompose K (forget CommRingCat.{w})).obj B'
  have h1 := (cotangentPulledBackRingSections_exists g (a ≫ b) p).choose_spec s
  have h2 := (cotangentPulledBackRingSections_exists g a p).choose_spec s
  change cotangentPulledBackRingSections g (a ≫ b) p s = _ at h1
  change cotangentPulledBackRingSections g a p s = _ at h2
  rw [h1, h2]
  have hnat := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv_naturality_right a b
  rw [hnat]
  exact (eval_directImage_postcomp g ((sheafCompose K (forget CommRingCat.{w})).map b) p _).symm

end ConormalDifferentialHelpers

private theorem dmConormalDifferential_exists {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y) :
    ∃ d : dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1,
      IsDmConormalDifferential hF hX hY i p d := by
  let fi := inducedEtaleRingedToposMorphism i hX hF
  let g := fi.geometric
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology F.toSchPseudofunctor
  let A := structureSheafCommRing X.toSchPseudofunctor
  let A_T := (sheafCompose J (forget CommRingCat.{u + 1})).obj A
  let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap
  let M' := (dmModulePullback i hX hF).obj Ω.1
  let M'_T := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M'
  let ηΩ := (dmModulePullbackAdj i hX hF).unit.app Ω.1
  let D_X : A_T ⟶ g.R.obj M'_T :=
    ⟨{ app := fun W => match W with
        | op W => TypeCat.ofHom fun s => ηΩ.val.app (op W) (Ω.2.d s)
       naturality := fun {W₁ W₂} f => by
         induction W₁ with | op W₁ =>
         induction W₂ with | op W₂ =>
         ext s
         dsimp only [A_T, M'_T, types_comp_apply]
         have hd := Ω.2.d_map f s
         have hη := congrArg (fun m => m (Ω.2.d s)) (ηΩ.val.naturality f)
         dsimp only [types_comp_apply] at hη
         change ηΩ.val.app (op W₂) (Ω.2.d (A.obj.map f s)) =
           ((Sheaf.moduleDirectImage fi).obj M').val.map f (ηΩ.val.app (op W₁) (Ω.2.d s))
         erw [hd]
         exact hη }⟩
  let D : g.L.obj A_T ⟶ M'_T := (g.adj.homEquiv A_T M'_T).symm D_X
  have hD_eval : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (a : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op V))
      (s : A.obj.obj (op W)),
      D.hom.app (op V) (dmConormalPulledBackFunction i hX hF a s) =
        dmEvaluateDirectImage i hX hF M' a (ηΩ.val.app (op W) (Ω.2.d s)) :=
    fun W V a s => conormal_eval_pullback_eq g D_X a s
  have hSheafSep : ∀ {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
      (m₁ m₂ : M'.val.obj (op V)) (R : Sieve V),
      R ∈ K V → (∀ ⦃V'⦄ (v : V' ⟶ V), R v → M'.val.map v.op m₁ = M'.val.map v.op m₂) →
      m₁ = m₂ := by
    intro V m₁ m₂ R hR hloc
    have hS := (isSheaf_iff_isSheaf_of_type K M'_T.obj).mp M'_T.property R hR
    exact hS.isSeparatedFor (fun V' v _ => M'_T.obj.map v.op m₁) m₁ m₂ (fun _ _ _ => rfl) (fun V' v hv => (hloc v hv).symm)
  have hD_add : ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (y₁ y₂ : (dmConormalAmbientRing i hX hF).obj.obj (op V)),
      @Eq (M'.val.obj (op V))
        (D.hom.app (op V) (y₁ + y₂))
        ((@id (M'.val.obj (op V)) (D.hom.app (op V) y₁)) +
          (@id (M'.val.obj (op V)) (D.hom.app (op V) y₂))) := by
    intro V y₁ y₂
    refine hSheafSep _ _ _ (geometric_L_locally_pulledBack_pair g A_T V y₁ y₂) ?_
    intro V' v ⟨W, a, s₁, s₂, h₁, h₂⟩
    have h1' : (dmConormalAmbientRing i hX hF).obj.map v.op y₁ =
        dmConormalPulledBackFunction i hX hF a s₁ := by
      have h := (cotangentPulledBackRingSections_exists g
        (𝟙 (dmConormalAmbientRing i hX hF)) a).choose_spec s₁
      exact h₁.trans ((congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
        (ringed_unit_eq_geometric_unit g A W s₁).symm).trans h.symm)
    have h2' : (dmConormalAmbientRing i hX hF).obj.map v.op y₂ =
        dmConormalPulledBackFunction i hX hF a s₂ := by
      have h := (cotangentPulledBackRingSections_exists g
        (𝟙 (dmConormalAmbientRing i hX hF)) a).choose_spec s₂
      exact h₂.trans ((congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
        (ringed_unit_eq_geometric_unit g A W s₂).symm).trans h.symm)
    have hnat : ∀ (y : (dmConormalAmbientRing i hX hF).obj.obj (op V)),
        M'.val.map v.op (D.hom.app (op V) y) =
          D.hom.app (op V') ((dmConormalAmbientRing i hX hF).obj.map v.op y) := fun y =>
      (congrArg (fun m => m y) (D.hom.naturality v.op)).symm
    dsimp only [id]
    erw [(M'.val.map v.op).hom.map_add]
    rw [hnat, hnat, hnat, map_add, h1', h2']
    erw [← (cotangentPulledBackRingSections g (𝟙 (dmConormalAmbientRing i hX hF)) a).map_add s₁ s₂]
    erw [hD_eval, hD_eval, hD_eval]
    let s₁' : A.obj.obj (op W) := s₁
    let s₂' : A.obj.obj (op W) := s₂
    change dmEvaluateDirectImage i hX hF M' a (ηΩ.val.app (op W) (Ω.2.d (s₁' + s₂'))) = _
    rw [map_add, map_add]
    exact eval_directImage_add fi M' a (ηΩ.val.app (op W) (Ω.2.d s₁)) (ηΩ.val.app (op W) (Ω.2.d s₂))
  have hD_mul : ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (y₁ y₂ : (dmConormalAmbientRing i hX hF).obj.obj (op V)),
      @Eq (M'.val.obj (op V))
        (D.hom.app (op V) (y₁ * y₂))
        ((fi.structureMap.hom.app (op V) y₁) • (@id (M'.val.obj (op V)) (D.hom.app (op V) y₂)) +
          (fi.structureMap.hom.app (op V) y₂) • (@id (M'.val.obj (op V)) (D.hom.app (op V) y₁))) := by
    intro V y₁ y₂
    refine hSheafSep _ _ _ (geometric_L_locally_pulledBack_pair g A_T V y₁ y₂) ?_
    intro V' v ⟨W, a, s₁, s₂, h₁, h₂⟩
    have h1' : (dmConormalAmbientRing i hX hF).obj.map v.op y₁ =
        dmConormalPulledBackFunction i hX hF a s₁ := by
      have h := (cotangentPulledBackRingSections_exists g
        (𝟙 (dmConormalAmbientRing i hX hF)) a).choose_spec s₁
      exact h₁.trans ((congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
        (ringed_unit_eq_geometric_unit g A W s₁).symm).trans h.symm)
    have h2' : (dmConormalAmbientRing i hX hF).obj.map v.op y₂ =
        dmConormalPulledBackFunction i hX hF a s₂ := by
      have h := (cotangentPulledBackRingSections_exists g
        (𝟙 (dmConormalAmbientRing i hX hF)) a).choose_spec s₂
      exact h₂.trans ((congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
        (ringed_unit_eq_geometric_unit g A W s₂).symm).trans h.symm)
    have hnat : ∀ (y : (dmConormalAmbientRing i hX hF).obj.obj (op V)),
        M'.val.map v.op (D.hom.app (op V) y) =
          D.hom.app (op V') ((dmConormalAmbientRing i hX hF).obj.map v.op y) := fun y =>
      (congrArg (fun m => m y) (D.hom.naturality v.op)).symm
    have hnatφ : ∀ (y : (dmConormalAmbientRing i hX hF).obj.obj (op V)),
        (structureSheafCommRing F.toSchPseudofunctor).obj.map v.op (fi.structureMap.hom.app (op V) y) =
          fi.structureMap.hom.app (op V') ((dmConormalAmbientRing i hX hF).obj.map v.op y) := fun y =>
      (congrArg (fun m => m y) (fi.structureMap.hom.naturality v.op)).symm
    dsimp only [id]
    erw [(M'.val.map v.op).hom.map_add, PresheafOfModules.map_smul, PresheafOfModules.map_smul]
    rw [hnat, hnat, hnat]
    erw [hnatφ, hnatφ]
    rw [map_mul, h1', h2']
    erw [← (cotangentPulledBackRingSections g (𝟙 (dmConormalAmbientRing i hX hF)) a).map_mul s₁ s₂]
    erw [hD_eval, hD_eval, hD_eval]
    have hφ1 : fi.structureMap.hom.app (op V') (dmConormalPulledBackFunction i hX hF a s₁) =
        cotangentPulledBackRingSections g fi.structureMap a s₁ := by
      have h := (cotangentPulledBackRingSections_comp g (𝟙 (dmConormalAmbientRing i hX hF))
        fi.structureMap a s₁).symm
      rw [Category.id_comp] at h
      exact h
    have hφ2 : fi.structureMap.hom.app (op V') (dmConormalPulledBackFunction i hX hF a s₂) =
        cotangentPulledBackRingSections g fi.structureMap a s₂ := by
      have h := (cotangentPulledBackRingSections_comp g (𝟙 (dmConormalAmbientRing i hX hF))
        fi.structureMap a s₂).symm
      rw [Category.id_comp] at h
      exact h
    rw [hφ1, hφ2]
    let s₁' : A.obj.obj (op W) := s₁
    let s₂' : A.obj.obj (op W) := s₂
    change dmEvaluateDirectImage i hX hF M' a (ηΩ.val.app (op W) (Ω.2.d (s₁' * s₂'))) = _
    rw [Ω.2.d_mul, map_add, map_smul, map_smul]
    unfold dmEvaluateDirectImage
    rw [eval_directImage_add fi M' a, eval_directImage_smul fi M' a, eval_directImage_smul fi M' a]
    rfl
  let φ := fi.structureMap
  let ψ := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  let : (SheafOfModules.pushforward (F := 𝟭 _) ψ).IsRightAdjoint := by
    letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    exact SheafOfModules.instIsRightAdjointPushforward _
  let kerMod := cotangentKernelInSourceRing.{u + 1} φ
  have hKerZero : ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (x : kerMod.val.obj (op V)),
      φ.hom.app (op V) (dmConormalKernelInclusion i hX hF V x) = 0 := by
    intro V x
    have h := kernel.condition (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)
    exact congrArg (fun m => m.val.app (op V) x) h
  let u : kerMod ⟶ (SheafOfModules.pushforward (F := 𝟭 _) ψ).obj M' :=
    { val :=
        { app := fun V => match V with
            | op V =>
              let X_V := kerMod.val.obj (op V)
              let Y_V := ((SheafOfModules.pushforward (F := 𝟭 _) ψ).obj M').val.obj (op V)
              let fLin : @LinearMap _ _ _ _ (RingHom.id ((ringCatSheaf (dmConormalAmbientRing i hX hF)).obj.obj (op V)))
                  X_V Y_V X_V.isAddCommGroup.toAddCommMonoid Y_V.isAddCommGroup.toAddCommMonoid X_V.isModule Y_V.isModule :=
                { toFun := fun x => D.hom.app (op V) (dmConormalKernelInclusion i hX hF V x)
                  map_add' := fun x₁ x₂ => by
                    have h : dmConormalKernelInclusion i hX hF V (x₁ + x₂) =
                        dmConormalKernelInclusion i hX hF V x₁ +
                          dmConormalKernelInclusion i hX hF V x₂ :=
                      map_add _ x₁ x₂
                    rw [h]
                    exact hD_add V _ _
                  map_smul' := fun r x => by
                    let r' : (dmConormalAmbientRing i hX hF).obj.obj (op V) := r
                    have h : dmConormalKernelInclusion i hX hF V (r • x) =
                        r' * dmConormalKernelInclusion i hX hF V x :=
                      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app (op V)).hom.map_smul r x
                    rw [h]
                    have hm := hD_mul V r' (dmConormalKernelInclusion i hX hF V x)
                    rw [hKerZero V x, zero_smul, add_zero] at hm
                    exact hm }
              @ModuleCat.ofHom _ _ X_V Y_V X_V.isAddCommGroup X_V.isModule Y_V.isAddCommGroup Y_V.isModule fLin
          naturality := fun {V₁ V₂} f => by
            induction V₁ with | op V₁ =>
            induction V₂ with | op V₂ =>
            ext x
            have hnatK := congrArg (fun m => m x)
              ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.naturality f)
            have hnatD := congrArg (fun m => m (dmConormalKernelInclusion i hX hF V₁ x))
              (D.hom.naturality f)
            dsimp only [types_comp_apply] at hnatK hnatD
            change D.hom.app (op V₂) (dmConormalKernelInclusion i hX hF V₂ (kerMod.val.map f x)) =
              M'.val.map f (D.hom.app (op V₁) (dmConormalKernelInclusion i hX hF V₁ x))
            change dmConormalKernelInclusion i hX hF V₂ (kerMod.val.map f x) =
              (dmConormalAmbientRing i hX hF).obj.map f (dmConormalKernelInclusion i hX hF V₁ x) at hnatK
            rw [hnatK]
            exact hnatD } }
  let d : dmConormalModule i hX hF ⟶ M' :=
    ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv kerMod M').symm u
  have hd_class : ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (x : kerMod.val.obj (op V)),
      d.val.app (op V) (dmConormalClass i hX hF V x) =
        D.hom.app (op V) (dmConormalKernelInclusion i hX hF V x) := by
    intro V x
    have h := ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv kerMod M').apply_symm_apply u
    rw [Adjunction.homEquiv_unit] at h
    exact congrArg (fun m => m.val.app (op V) x) h
  refine ⟨d, ?_⟩
  intro W V a s x hx
  rw [hd_class V x, hx]
  exact hD_eval W V a s

private theorem dmConormalDifferential_unique {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y)
    (d₁ d₂ : dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1)
    (hd₁ : IsDmConormalDifferential hF hX hY i p d₁)
    (hd₂ : IsDmConormalDifferential hF hX hY i p d₂) :
    d₁ = d₂ := by
  let fi := inducedEtaleRingedToposMorphism i hX hF
  let g := fi.geometric
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology F.toSchPseudofunctor
  let A := structureSheafCommRing X.toSchPseudofunctor
  let A_T := (sheafCompose J (forget CommRingCat.{u + 1})).obj A
  let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap
  let M' := (dmModulePullback i hX hF).obj Ω.1
  let M'_T := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M'
  let φ := fi.structureMap
  let ψ := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  let : (SheafOfModules.pushforward (F := 𝟭 _) ψ).IsRightAdjoint := by
    letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    exact SheafOfModules.instIsRightAdjointPushforward _
  let kerMod := cotangentKernelInSourceRing.{u + 1} φ
  apply ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv kerMod M').injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  cases Vop with | op V =>
  ext x
  have h1 : (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv kerMod M') d₁).val.app (op V) x =
      d₁.val.app (op V) (dmConormalClass i hX hF V x) := by
    have h := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv_unit (f := d₁)
    exact congrArg (fun m => m.val.app (op V) x) h
  have h2 : (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv kerMod M') d₂).val.app (op V) x =
      d₂.val.app (op V) (dmConormalClass i hX hF V x) := by
    have h := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv_unit (f := d₂)
    exact congrArg (fun m => m.val.app (op V) x) h
  rw [h1, h2]
  have hS := (isSheaf_iff_isSheaf_of_type K M'_T.obj).mp M'_T.property _
    (geometric_L_locally_pulledBack g A_T V (dmConormalKernelInclusion i hX hF V x))
  refine hS.isSeparatedFor
    (fun V' v _ => M'_T.obj.map v.op (d₁.val.app (op V) (dmConormalClass i hX hF V x)))
    (d₁.val.app (op V) (dmConormalClass i hX hF V x))
    (d₂.val.app (op V) (dmConormalClass i hX hF V x))
    (fun _ _ _ => rfl) ?_
  intro V' v hv
  rcases hv with ⟨W, a, s, hs⟩
  have h1' : (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) =
      dmConormalPulledBackFunction i hX hF a s := by
    have h := (cotangentPulledBackRingSections_exists g
      (𝟙 (dmConormalAmbientRing i hX hF)) a).choose_spec s
    exact hs.trans ((congrArg (evaluateDirectImageSection (F := g.L.obj A_T) g a)
      (ringed_unit_eq_geometric_unit g A W s).symm).trans h.symm)
  have hnatK : dmConormalKernelInclusion i hX hF V' (kerMod.val.map v.op x) =
      (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) :=
    congrArg (fun m => m x)
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.naturality v.op)
  have hnatC : (dmConormalModule i hX hF).val.map v.op (dmConormalClass i hX hF V x) =
      dmConormalClass i hX hF V' (kerMod.val.map v.op x) :=
    (congrArg (fun m => m x)
      (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app kerMod).val.naturality v.op)).symm
  have hnatd₁ : M'.val.map v.op (d₁.val.app (op V) (dmConormalClass i hX hF V x)) =
      d₁.val.app (op V') ((dmConormalModule i hX hF).val.map v.op (dmConormalClass i hX hF V x)) :=
    (congrArg (fun m => m (dmConormalClass i hX hF V x)) (d₁.val.naturality v.op)).symm
  have hnatd₂ : M'.val.map v.op (d₂.val.app (op V) (dmConormalClass i hX hF V x)) =
      d₂.val.app (op V') ((dmConormalModule i hX hF).val.map v.op (dmConormalClass i hX hF V x)) :=
    (congrArg (fun m => m (dmConormalClass i hX hF V x)) (d₂.val.naturality v.op)).symm
  change M'.val.map v.op (d₂.val.app (op V) (dmConormalClass i hX hF V x)) =
    M'.val.map v.op (d₁.val.app (op V) (dmConormalClass i hX hF V x))
  rw [hnatd₁, hnatd₂, hnatC,
    hd₁ W V' a s (kerMod.val.map v.op x) (hnatK.trans h1'),
    hd₂ W V' a s (kerMod.val.map v.op x) (hnatK.trans h1')]

/-- The conormal differential exists and is unique. -/
@[blueprint "dm_conormal_differential_exists_unique"]
theorem existsUnique_isDmConormalDifferential {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y) :
    ∃! d : dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1,
      IsDmConormalDifferential hF hX hY i p d := by
  obtain ⟨d, hd⟩ := dmConormalDifferential_exists hF hX hY i p
  exact ⟨d, hd, fun d' hd' => dmConormalDifferential_unique hF hX hY i p d' d hd' hd⟩

end HodgeAtoms
