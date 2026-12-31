module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Artin.ContractionSituationOfSchemeCompletion

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms

/-- The wide pullback of a morphism with itself over `Fin 2` is the binary pullback. -/
private theorem exists_schemePowerTwo_iso_pullback {B : Scheme.{0}} (Y : Over B) :
    ∃ φ : widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom) ⟶
        pullback Y.hom Y.hom, IsIso φ ∧
      φ ≫ pullback.fst Y.hom Y.hom = WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ∧
      φ ≫ pullback.snd Y.hom Y.hom = WidePullback.π (fun _ : Fin 2 => Y.hom) 1 := by
  set φ : widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom) ⟶
      pullback Y.hom Y.hom :=
    pullback.lift (WidePullback.π (fun _ : Fin 2 => Y.hom) 0)
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 1)
      ((WidePullback.π_arrow _ 0).trans (WidePullback.π_arrow _ 1).symm) with hφdef
  set ψ : pullback Y.hom Y.hom ⟶
      widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom) :=
    WidePullback.lift (pullback.fst Y.hom Y.hom ≫ Y.hom)
      (fun j => if j = 0 then pullback.fst Y.hom Y.hom else pullback.snd Y.hom Y.hom)
      (by intro j; by_cases hj : j = 0 <;> simp [hj, pullback.condition]) with hψdef
  have hψ0 : ψ ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 =
      pullback.fst Y.hom Y.hom := by
    rw [hψdef, WidePullback.lift_π]; simp
  have hψ1 : ψ ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 =
      pullback.snd Y.hom Y.hom := by
    rw [hψdef, WidePullback.lift_π]; simp
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply WidePullback.hom_ext
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [Category.assoc, hψ0, hφdef, pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, hψ1, hφdef, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, hψdef, WidePullback.lift_base, ← Category.assoc, hφdef,
        pullback.lift_fst, WidePullback.π_arrow, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφdef, pullback.lift_fst, hψ0, Category.id_comp]
    · rw [Category.assoc, hφdef, pullback.lift_snd, hψ1, Category.id_comp]
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact ⟨ψ, hφψ, hψφ⟩
  · rw [hφdef]; exact pullback.lift_fst _ _ _
  · rw [hφdef]; exact pullback.lift_snd _ _ _

/-- The diagonal of a separated morphism, seen in the wide pullback over `Fin 2`, is a
closed immersion. -/
private theorem schemePowerTwo_diagonal_isClosedImmersion
    {B : Scheme.{0}} {Y P : Over B} [IsSeparated P.hom]
    (i : Y ⟶ P) [AlgebraicGeometry.IsClosedImmersion i.left] :
    AlgebraicGeometry.IsClosedImmersion (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left := by
  haveI : IsSeparated Y.hom := by
    have h : Y.hom = i.left ≫ P.hom := (Over.w i).symm
    rw [h]
    exact IsSeparated.comp_iff.mpr inferInstance
  show AlgebraicGeometry.IsClosedImmersion (WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
      (fun _ => Category.id_comp Y.hom) :
    Y.left ⟶ widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom))
  have hπ : ∀ k : Fin 2,
      WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
          (fun _ => Category.id_comp Y.hom) ≫
          WidePullback.π (fun _ : Fin 2 => Y.hom) k = 𝟙 Y.left := by
    intro k
    rw [WidePullback.lift_π]
  obtain ⟨φ, hφiso, hφ0, hφ1⟩ := exists_schemePowerTwo_iso_pullback Y
  haveI := hφiso
  have hliftφ : WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
        (fun _ => Category.id_comp Y.hom) ≫ φ =
      pullback.diagonal Y.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ0, hπ 0, pullback.diagonal_fst]
    · rw [Category.assoc, hφ1, hπ 1, pullback.diagonal_snd]
  have hdiag : WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
        (fun _ => Category.id_comp Y.hom) =
      pullback.diagonal Y.hom ≫ inv φ := by
    rw [← hliftφ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  haveI : AlgebraicGeometry.IsClosedImmersion (pullback.diagonal Y.hom) :=
    AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal
  rw [hdiag]
  infer_instance

/-- The inverse image in `Y ×_B Y` of the diagonal complement in `P ×_B P` is the complement
of the diagonal of `Y`. -/
private theorem schemePowerTwo_openCompl_eq
    {B : Scheme.{0}} {Y P : Over B} [IsSeparated P.hom]
    (i : Y ⟶ P) [AlgebraicGeometry.IsClosedImmersion i.left] :
    ((pullback.lift
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ i.left)
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ i.left)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) i.left P.hom).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) (Over.w i)).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) (Over.w i).symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) i.left
                    P.hom).symm))))) ⁻¹ᵁ
      ⟨(Set.range (pullback.diagonal P.hom))ᶜ,
        isOpen_compl_iff.mpr (pullback.diagonal P.hom).isClosedEmbedding.isClosed_range⟩ :
      Set ↥(widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom)))
    = (Set.range (WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
        (fun _ => Category.id_comp Y.hom) :
        Y.left ⟶ widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom)))ᶜ) := by
  set i2 : widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom) ⟶
      pullback P.hom P.hom :=
    pullback.lift
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ i.left)
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ i.left)
      ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) i.left P.hom).trans
        ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) (Over.w i)).trans
          ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
              ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) (Over.w i).symm).trans
                (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) i.left
                  P.hom).symm))))) with hi2def
  set diagX : Y.left ⟶ widePullback B (fun _ : Fin 2 => Y.left) (fun _ : Fin 2 => Y.hom) :=
    WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
      (fun _ => Category.id_comp Y.hom) with hdiagdef
  obtain ⟨φ, hφiso, hφ0, hφ1⟩ := exists_schemePowerTwo_iso_pullback Y
  haveI := hφiso
  set ψ : pullback Y.hom Y.hom ⟶ pullback P.hom P.hom :=
    pullback.map Y.hom Y.hom P.hom P.hom i.left i.left (𝟙 B)
      (by simp [Over.w i]) (by simp [Over.w i]) with hψdef
  have hψfst : ψ ≫ pullback.fst P.hom P.hom =
      pullback.fst Y.hom Y.hom ≫ i.left := by
    rw [hψdef]; exact pullback.lift_fst _ _ _
  have hψsnd : ψ ≫ pullback.snd P.hom P.hom =
      pullback.snd Y.hom Y.hom ≫ i.left := by
    rw [hψdef]; exact pullback.lift_snd _ _ _
  have hi2eq : i2 = φ ≫ ψ := by
    apply pullback.hom_ext
    · rw [hi2def, pullback.lift_fst, Category.assoc, hψfst, ← Category.assoc, hφ0]
    · rw [hi2def, pullback.lift_snd, Category.assoc, hψsnd, ← Category.assoc, hφ1]
  haveI : Mono ψ := by
    constructor
    intro Z a b h
    apply pullback.hom_ext
    · apply (cancel_mono i.left).mp
      calc (a ≫ pullback.fst Y.hom Y.hom) ≫ i.left
          = a ≫ (pullback.fst Y.hom Y.hom ≫ i.left) := Category.assoc _ _ _
        _ = a ≫ (ψ ≫ pullback.fst P.hom P.hom) := by rw [hψfst]
        _ = (a ≫ ψ) ≫ pullback.fst P.hom P.hom := (Category.assoc _ _ _).symm
        _ = (b ≫ ψ) ≫ pullback.fst P.hom P.hom := by rw [h]
        _ = b ≫ (ψ ≫ pullback.fst P.hom P.hom) := Category.assoc _ _ _
        _ = b ≫ (pullback.fst Y.hom Y.hom ≫ i.left) := by rw [hψfst]
        _ = (b ≫ pullback.fst Y.hom Y.hom) ≫ i.left := (Category.assoc _ _ _).symm
    · apply (cancel_mono i.left).mp
      calc (a ≫ pullback.snd Y.hom Y.hom) ≫ i.left
          = a ≫ (pullback.snd Y.hom Y.hom ≫ i.left) := Category.assoc _ _ _
        _ = a ≫ (ψ ≫ pullback.snd P.hom P.hom) := by rw [hψsnd]
        _ = (a ≫ ψ) ≫ pullback.snd P.hom P.hom := (Category.assoc _ _ _).symm
        _ = (b ≫ ψ) ≫ pullback.snd P.hom P.hom := by rw [h]
        _ = b ≫ (ψ ≫ pullback.snd P.hom P.hom) := Category.assoc _ _ _
        _ = b ≫ (pullback.snd Y.hom Y.hom ≫ i.left) := by rw [hψsnd]
        _ = (b ≫ pullback.snd Y.hom Y.hom) ≫ i.left := (Category.assoc _ _ _).symm
  haveI : Mono i2 := by rw [hi2eq]; infer_instance
  have hinj2 : Function.Injective i2 := Scheme.Hom.injective i2
  have hinji : Function.Injective i.left := Scheme.Hom.injective i.left
  have hπ : ∀ k : Fin 2,
      diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) k = 𝟙 Y.left := by
    intro k
    show WidePullback.lift Y.hom (fun _ => 𝟙 Y.left) _ ≫ _ = _
    rw [WidePullback.lift_π]
  have hcomp : diagX ≫ i2 = i.left ≫ pullback.diagonal P.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hi2def, pullback.lift_fst, ← Category.assoc, hπ 0,
        Category.id_comp, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, hi2def, pullback.lift_snd, ← Category.assoc, hπ 1,
        Category.id_comp, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hpt : ∀ y : Y.left, i2 (diagX y) = pullback.diagonal P.hom (i.left y) := by
    intro y
    have h := congrFun (congrArg (fun f : Y.left ⟶ pullback P.hom P.hom => (f : Y.left → _)) hcomp) y
    simpa only [Scheme.Hom.comp_apply] using h

  ext s
  show (i2 s ∈ (Set.range (pullback.diagonal P.hom))ᶜ) ↔ s ∈ (Set.range diagX)ᶜ
  constructor
  · intro hs hr
    obtain ⟨y, hy⟩ := hr
    apply hs
    rw [← hy, hpt y]
    exact ⟨i.left y, rfl⟩
  · intro hs hr
    obtain ⟨p, hp⟩ := hr
    apply hs
    have hi0 : i.left (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 s) = p := by
      have h1 : (i2 ≫ pullback.fst P.hom P.hom) s =
          (pullback.diagonal P.hom ≫ pullback.fst P.hom P.hom) p := by
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hp]
      rw [hi2def, pullback.lift_fst] at h1
      have h2 : i.left (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 s) = (𝟙 P.left) p := by
        simpa only [Scheme.Hom.comp_apply, pullback.diagonal_fst,
          CategoryTheory.Category.id_comp] using h1
      exact h2
    have hi1 : i.left (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 s) = p := by
      have h1 : (i2 ≫ pullback.snd P.hom P.hom) s =
          (pullback.diagonal P.hom ≫ pullback.snd P.hom P.hom) p := by
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hp]
      rw [hi2def, pullback.lift_snd] at h1
      have h2 : i.left (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 s) = (𝟙 P.left) p := by
        simpa only [Scheme.Hom.comp_apply, pullback.diagonal_snd,
          CategoryTheory.Category.id_comp] using h1
      exact h2
    have hy : WidePullback.π (fun _ : Fin 2 => Y.hom) 0 s =
        WidePullback.π (fun _ : Fin 2 => Y.hom) 1 s :=
      hinji (hi0.trans hi1.symm)
    refine ⟨WidePullback.π (fun _ : Fin 2 => Y.hom) 0 s, ?_⟩
    apply hinj2
    rw [hpt, hi0, ← hp]

/-- Evaluating a morphism into a scheme stack commutes with restriction, at the level of
the underlying morphisms of schemes. -/
private theorem pt_map_obj_schemeStack
    {S : Scheme.{0}} {𝓜 : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}}
    (ev : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom 𝓜 (schemeStack S)) {T' T : Scheme.{0}} (a : T' ⟶ T)
    (x : 𝓜.toSchPseudofunctor.obj ⟨op T⟩) :
    pt (yoneda.obj S) ((ev.app ⟨op T'⟩).toFunctor.obj
        ((𝓜.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
      = a ≫ pt (yoneda.obj S) ((ev.app ⟨op T⟩).toFunctor.obj x) := by
  have hobj := Discrete.eq_of_hom
    ((Cat.Hom.toNatIso (ev.naturality a.op.toLoc)).app x).hom
  have h : pt (yoneda.obj S) ((ev.app ⟨op T'⟩).toFunctor.obj
        ((𝓜.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) =
      pt (yoneda.obj S) (((schemeStack S).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
        ((ev.app ⟨op T⟩).toFunctor.obj x)) := hobj
  have h2 : pt (yoneda.obj S)
        (((schemeStack S).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
          ((ev.app ⟨op T⟩).toFunctor.obj x))
      = a ≫ pt (yoneda.obj S) ((ev.app ⟨op T⟩).toFunctor.obj x) :=
    pt_map (yoneda.obj S) a _
  exact h.trans h2

/-- An object of a stack avoids the inverse image of the closed substack cut out by a closed
immersion `D` at every field point exactly when its image in the scheme stack factors
through the open complement of `D`. -/
private theorem avoidance_iff_factorThroughOpen
    {S C0 : Scheme.{0}} {D : C0 ⟶ S} [AlgebraicGeometry.IsClosedImmersion D] {U : S.Opens}
    (hU : (U : Set S) = (Set.range D)ᶜ)
    {W : ClosedSubstack (schemeStack S)}
    (hW : ∀ (T : Scheme.{0}) (f : T ⟶ S),
      W.objects.prop ⟨op T⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T ⟶ C0, g ≫ D = f)
    {𝓜 : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}} (ev : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom 𝓜 (schemeStack S))
    (T : Scheme.{0}) (x : 𝓜.toSchPseudofunctor.obj ⟨op T⟩) :
    (ClosedSubstack.openComplementObjects 𝓜 (W.inverseImage ev)).prop ⟨op T⟩ x ↔
      ∃ y : T ⟶ U.toScheme,
        y ≫ U.ι = pt (yoneda.obj S) ((ev.app ⟨op T⟩).toFunctor.obj x) := by
  set f : T ⟶ S := pt (yoneda.obj S) ((ev.app ⟨op T⟩).toFunctor.obj x) with hfdef
  have hpt : ∀ (K : Type) [Field K] (a : Spec (CommRingCat.of K) ⟶ T),
      pt (yoneda.obj S) ((ev.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((𝓜.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) = a ≫ f :=
    fun K _ a => pt_map_obj_schemeStack ev a x
  have hobj_eq : ∀ (K : Type) [Field K] (a : Spec (CommRingCat.of K) ⟶ T),
      (ev.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((𝓜.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) = ⟨⟨a ≫ f⟩⟩ := by
    intro K _ a
    apply pt_injective
    rw [hpt K a]
    rfl
  have hι : Set.range U.ι.base = (U : Set S) := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩
  constructor
  · intro havoid
    have hpts : ∀ t : T, f t ∈ U := by
      intro t
      have htU : f t ∈ (U : Set S) := by
        rw [hU]
        show f t ∉ Set.range D
        intro ht
        obtain ⟨y0, hy0⟩ := ht
        let a : Spec (T.residueField t) ⟶ T := T.fromSpecResidueField t
        haveI : Field (T.residueField t) := inferInstance
        have ha_apply : ∀ z : Spec (T.residueField t), a z = t :=
          fun z => Scheme.fromSpecResidueField_apply t z
        have hrange : Set.range (a ≫ f).base ⊆ Set.range D.base := by
          rintro _ ⟨z, rfl⟩
          refine ⟨y0, ?_⟩
          show D y0 = (a ≫ f) z
          rw [Scheme.Hom.comp_apply, ha_apply z, hy0]
        haveI : AlgebraicGeometry.IsReduced (Spec (T.residueField t)) :=
          Stacks.AlgebraicGeometry.FormalSpace.isReduced_spec_residueField T t
        have hfact : ∃ p : Spec (T.residueField t) ⟶ C0, p ≫ D = a ≫ f :=
          ⟨Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced D (a ≫ f) hrange,
            Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac D (a ≫ f) hrange⟩
        exact havoid _ a (by
          rw [ClosedSubstack.mem_inverseImage_iff, hobj_eq _ a]
          exact (hW _ _).mpr hfact)
      exact htU
    have hrangeU : Set.range f.base ⊆ Set.range U.ι.base := by
      rw [hι]
      rintro _ ⟨t, rfl⟩
      exact hpts t
    exact ⟨IsOpenImmersion.lift U.ι f hrangeU,
      IsOpenImmersion.lift_fac U.ι f hrangeU⟩
  · rintro ⟨y, hy⟩ K _ a hZ
    rw [ClosedSubstack.mem_inverseImage_iff, hobj_eq K a] at hZ
    obtain ⟨p, hp⟩ := (hW _ _).mp hZ
    have h1 : (a ≫ f) (default : Spec (CommRingCat.of K)) ∈ Set.range D := by
      refine ⟨p default, ?_⟩
      rw [← hp]
      rfl
    have h2 : (a ≫ f) (default : Spec (CommRingCat.of K)) ∈ U := by
      have h3 : a ≫ f = (a ≫ y) ≫ U.ι := by rw [Category.assoc, hy]
      rw [h3]
      show U.ι ((a ≫ y) default) ∈ U
      have hmem : U.ι ((a ≫ y) default) ∈ (U : Set S) := by
        rw [← hι]
        exact ⟨(a ≫ y) default, rfl⟩
      exact hmem
    have h2' : (a ≫ f) (default : Spec (CommRingCat.of K)) ∈ (U : Set S) := h2
    rw [hU] at h2'
    exact h2' h1

/-- A comparison functor to a categorical pullback is an equivalence when it is
faithful, full and essentially surjective, stated elementarily. -/
private theorem isEquivalence_squareComparison_of_criteria
    {A B C D : Type 1} [Category.{0, 1} A] [Category.{0, 1} B] [Category.{0, 1} C]
    [Category.{0, 1} D] {ι : A ⥤ B} {b : A ⥤ C} {ev : B ⥤ D} {u : C ⥤ D}
    (θ : ι ⋙ ev ≅ b ⋙ u)
    (hfaith : ∀ {x y : A} {φ ψ : x ⟶ y},
      (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).map φ =
        (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).map ψ → φ = ψ)
    (hfull : ∀ {x y : A}
      (ψ : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).obj x ⟶
        (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).obj y),
      ∃ φ : x ⟶ y, (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).map φ = ψ)
    (hess : ∀ z : CategoricalPullback ev u, ∃ x : A,
      Nonempty ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).obj x ≅ z)) :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison ι b ev u θ).IsEquivalence :=
  @Functor.IsEquivalence.mk _ _ _ _ _ ⟨hfaith⟩ ⟨hfull⟩ ⟨hess⟩

/-- The open complement of the inverse image of the closed substack cut out by a closed
immersion `D` is equivalent to the 2-fibre product with the open complement of `D`. -/
private theorem equiv_openComplement_inverseImage
    {B S C0 : Scheme.{0}} {D : C0 ⟶ S} [AlgebraicGeometry.IsClosedImmersion D] {U : S.Opens}
    (hU : (U : Set S) = (Set.range D)ᶜ) (hS : S ⟶ B)
    (M : StackOver B) (ev : StackOver.Hom M ⟨schemeStack S, schemeStackMap hS⟩) :
    let SStack : StackOver B := ⟨schemeStack S, schemeStackMap hS⟩
    let UStack : StackOver B :=
      ⟨schemeStack U.toScheme, schemeStackMap (U.ι ≫ hS)⟩
    let openMap : StackOver.Hom UStack SStack :=
      StackOver.Hom.mk' (schemeStackMap U.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj U.toScheme) a) U.ι hS)
    ∃ (Z : ClosedSubstack M.X),
      let Zc := Z.openComplement M
      ∃ (eU : StackOver.Hom Zc.1 (StackOver.twoFibreProduct ev openMap)),
        (∀ T : Scheme.{0}, (eU.left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        Nonempty ((show Zc.1.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
            Pseudofunctor.StrongTrans.vcomp eU.left
              (StackOver.twoFibreProductFst ev openMap).left) ≅ Zc.2.left) ∧
        ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
          Z.objects.prop ⟨op T⟩ x ↔
            ∃ p : T ⟶ C0,
              p ≫ D = pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x) := by
  intro SStack UStack openMap
  obtain ⟨W, hW⟩ := closedSubstack_of_isClosedImmersion D
  set Z := W.inverseImage ev.left with hZdef
  set Zc := Z.openComplement M with hZcdef
  have hptmap : ∀ {S' S : Scheme.{0}} (φ : S' ⟶ S) {T : Scheme.{0}}
      (x : (schemeStack S').toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj S) (((schemeStackMap φ).app ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj S') x ≫ φ := by
    intro S' S φ T x
    show Pseudofunctor.ofPresheaf.objEquiv (op T)
        (((schemeStackMap φ).app ⟨op T⟩).toFunctor.obj x)
      = Pseudofunctor.ofPresheaf.objEquiv (op T) x ≫ φ
    rw [schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map φ) x
  have hkey : ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
      (ClosedSubstack.openComplementObjects M.X Z).prop ⟨op T⟩ x ↔
        ∃ y : T ⟶ U.toScheme,
          y ≫ U.ι = pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x) :=
    fun T x => avoidance_iff_factorThroughOpen hU hW ev.left T x
  choose yfac hyfac using fun (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩)
      (hx : (ClosedSubstack.openComplementObjects M.X Z).prop ⟨op T⟩ x) =>
    (hkey T x).mp hx
  have hunique : ∀ {T : Scheme.{0}} {x : M.X.toSchPseudofunctor.obj ⟨op T⟩}
      (hx : (ClosedSubstack.openComplementObjects M.X Z).prop ⟨op T⟩ x)
      {y1 y2 : T ⟶ U.toScheme}
      (h1 : y1 ≫ U.ι = pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x))
      (h2 : y2 ≫ U.ι = pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x)),
      y1 = y2 := by
    intro T x hx y1 y2 h1 h2
    exact (cancel_mono U.ι).mp (h1.trans h2.symm)
  let bapp : ∀ T : Scheme.{0},
      Zc.1.X.toSchPseudofunctor.obj ⟨op T⟩ ⥤
        (schemeStack U.toScheme).toSchPseudofunctor.obj ⟨op T⟩ := fun T =>
    { obj := fun x => ⟨⟨yfac T x.obj x.property⟩⟩
      map := fun {x y} φ => eqToHom (congrArg (fun z : T ⟶ U.toScheme =>
          (⟨⟨z⟩⟩ : (schemeStack U.toScheme).toSchPseudofunctor.obj ⟨op T⟩))
        (hunique x.property (hyfac T x.obj x.property) (by
          have hφ : pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x.obj) =
              pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj y.obj) :=
            Discrete.eq_of_hom ((ev.left.app ⟨op T⟩).toFunctor.map φ.hom)
          rw [hφ]
          exact hyfac T y.obj y.property)))
      map_id := by intro x; exact Discrete.hom_eq
      map_comp := by intro x y z φ ψ; exact Discrete.hom_eq }
  let bStrong : Zc.1.X.toSchPseudofunctor ⟶
      (schemeStack U.toScheme).toSchPseudofunctor := {
    app := fun X => (bapp X.as.unop).toCatHom
    naturality := fun {X Y} g => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso
      (ULift.ext (Discrete.ext (hunique
        (((Zc.1.X.toSchPseudofunctor.map g).toFunctor.obj x).property)
        (hyfac Y.as.unop (((Zc.1.X.toSchPseudofunctor.map g).toFunctor.obj x).obj)
          (((Zc.1.X.toSchPseudofunctor.map g).toFunctor.obj x).property))
        (by
          have hobj : (((Zc.1.X.toSchPseudofunctor.map g).toFunctor.obj x).obj) =
              ((M.X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.obj x.obj) :=
            rfl
          have hG : ((schemeStack U.toScheme).toSchPseudofunctor.map g).toFunctor.obj
                ((bapp X.as.unop).toCatHom.toFunctor.obj x) =
              (⟨⟨g.as.unop ≫ yfac X.as.unop x.obj x.property⟩⟩ :
                (schemeStack U.toScheme).toSchPseudofunctor.obj ⟨op Y.as.unop⟩) :=
            pt_injective (pt_map_obj_schemeStack
              (𝟙 ((schemeStack U.toScheme).toSchPseudofunctor)) g.as.unop
              (⟨⟨yfac X.as.unop x.obj x.property⟩⟩ :
                (schemeStack U.toScheme).toSchPseudofunctor.obj ⟨op X.as.unop⟩))
          have hG' : (((schemeStack U.toScheme).toSchPseudofunctor.map g).toFunctor.obj
                ((bapp X.as.unop).toCatHom.toFunctor.obj x)).down.as =
              g.as.unop ≫ yfac X.as.unop x.obj x.property :=
            congrArg (pt (yoneda.obj U.toScheme)) hG
          rw [Functor.comp_obj, hG', Category.assoc,
            hyfac X.as.unop x.obj x.property, hobj]
          exact (pt_map_obj_schemeStack ev.left g.as.unop x.obj).symm))))) (by
        intro X Y φ; exact Discrete.hom_eq))
    naturality_naturality := by
      intro X Y f g η
      obtain rfl := LocallyDiscrete.eq_of_hom η
      ext k
      exact Discrete.hom_eq
    naturality_id := by
      intro X
      ext k
      exact Discrete.hom_eq
    naturality_comp := by
      intro X Y Z f g
      ext k
      exact Discrete.hom_eq }
  let bOver : StackOver.Hom Zc.1 UStack :=
    StackOver.Hom.mk' bStrong (fun T x => by
      have hstr1 : UStack.str ((bStrong.app ⟨op T⟩).toFunctor.obj x) =
          pt (yoneda.obj U.toScheme) ((bStrong.app ⟨op T⟩).toFunctor.obj x) ≫
            (U.ι ≫ hS) := by
        show pt (yoneda.obj B)
            (((schemeStackMap (U.ι ≫ hS)).app ⟨op T⟩).toFunctor.obj _) = _
        exact hptmap (U.ι ≫ hS) _
      have hstr2 : SStack.str ((ev.left.app ⟨op T⟩).toFunctor.obj x.obj) =
          pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x.obj) ≫ hS := by
        show pt (yoneda.obj B) (((schemeStackMap hS).app ⟨op T⟩).toFunctor.obj _) = _
        exact hptmap hS _
      have hstr3 : Zc.1.str x = M.str x.obj := by
        show pt (yoneda.obj B) ((M.toBase.app ⟨op T⟩).toFunctor.obj x.obj) = M.str x.obj
        rfl
      rw [hstr1, hstr3]
      show yfac T x.obj x.property ≫ (U.ι ≫ hS) = M.str x.obj
      rw [← Category.assoc, hyfac T x.obj x.property, ← hstr2]
      exact StackOver.Hom.str_app ev T x.obj)
  let θcomp : ∀ (T : Scheme.{0}) (x : Zc.1.X.toSchPseudofunctor.obj ⟨op T⟩),
      (ev.left.app ⟨op T⟩).toFunctor.obj x.obj ≅
        ((schemeStackMap U.ι).app ⟨op T⟩).toFunctor.obj ⟨⟨yfac T x.obj x.property⟩⟩ :=
    fun T x => eqToIso (pt_injective
      (((hptmap U.ι (⟨⟨yfac T x.obj x.property⟩⟩ :
          (schemeStack U.toScheme).toSchPseudofunctor.obj ⟨op T⟩)).trans
        (hyfac T x.obj x.property)).symm))
  let θ : @Iso (Zc.1.X.toSchPseudofunctor ⟶ SStack.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (Pseudofunctor.StrongTrans.vcomp Zc.2.left ev.left)
      (Pseudofunctor.StrongTrans.vcomp bStrong (schemeStackMap U.ι)) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun X => Cat.Hom.isoMk (NatIso.ofComponents (θcomp X.as.unop)
        (by intro X Y φ; exact Discrete.hom_eq)))
      (fun {_ _} _ => by ext _; exact Discrete.hom_eq)
  have hθ' : @Iso (Zc.1.X.toSchPseudofunctor ⟶ SStack.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (Pseudofunctor.StrongTrans.vcomp Zc.2.left ev.left)
      (Pseudofunctor.StrongTrans.vcomp bOver.left openMap.left) := θ
  set eU : StackOver.Hom Zc.1 (StackOver.twoFibreProduct ev openMap) :=
    (StackOver.twoFibreProductLiftWithCells ev openMap Zc.2 bOver hθ').1 with heUdef
  refine ⟨Z, eU, ?_, ?_, ?_⟩
  · intro T
    have hleft : eU.left = twoFibreProductLift ev.left openMap.left Zc.2.left
        bOver.left hθ' :=
      StackOver.twoFibreProductLiftWithCells_left ev openMap Zc.2 bOver hθ'
    have hE : (eU.left.app ⟨op T⟩).toFunctor =
        Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (Zc.2.left.app ⟨op T⟩).toFunctor
          (bOver.left.app ⟨op T⟩).toFunctor (ev.left.app ⟨op T⟩).toFunctor
          ((schemeStackMap U.ι).app ⟨op T⟩).toFunctor
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hθ' ⟨op T⟩)) := by
      rw [hleft]
      exact twoFibreProductLift_app_eq_squareComparison hθ' ⟨op T⟩
    rw [hE]
    haveI : Category.{0, 1} (CategoricalPullback (ev.left.app ⟨op T⟩).toFunctor
        ((schemeStackMap U.ι).app ⟨op T⟩).toFunctor) :=
      Limits.CategoricalPullback.instCategory
    haveI : Category ((⟨schemeStack S, schemeStackMap hS⟩ : StackOver B).X.toSchPseudofunctor.obj
        ⟨op T⟩) :=
      inferInstanceAs (Category ((schemeStack S).toSchPseudofunctor.obj ⟨op T⟩))
    set E0 := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (Zc.2.left.app ⟨op T⟩).toFunctor
      (bOver.left.app ⟨op T⟩).toFunctor (ev.left.app ⟨op T⟩).toFunctor
      ((schemeStackMap U.ι).app ⟨op T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hθ' ⟨op T⟩)) with hE0def
    exact isEquivalence_squareComparison_of_criteria
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hθ' ⟨op T⟩) :
        (Zc.2.left.app ⟨op T⟩).toFunctor ⋙ (ev.left.app ⟨op T⟩).toFunctor ≅
          (bOver.left.app ⟨op T⟩).toFunctor ⋙
            ((schemeStackMap U.ι).app ⟨op T⟩).toFunctor)
      (fun {x y} {φ ψ} h => by
        have hfst := congrArg CategoricalPullback.Hom.fst h
        apply ObjectProperty.hom_ext
        exact hfst)
      (fun {x y} ψ => by
        refine ⟨ObjectProperty.homMk ψ.fst, ?_⟩
        apply CategoricalPullback.hom_ext
        · rfl
        · exact Discrete.hom_eq)
      (fun z => by
        have hptz : pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj z.fst)
            = pt (yoneda.obj U.toScheme) z.snd ≫ U.ι :=
          (Discrete.eq_of_hom z.iso.hom).trans (hptmap U.ι z.snd)
        refine ⟨⟨z.fst, (hkey T z.fst).mpr
          ⟨pt (yoneda.obj U.toScheme) z.snd, hptz.symm⟩⟩, ⟨?_⟩⟩
        refine CategoricalPullback.mkIso (Iso.refl _) (eqToIso ?_) Discrete.hom_eq
        apply pt_injective
        show yfac T z.fst _ = pt (yoneda.obj U.toScheme) z.snd
        exact hunique ((hkey T z.fst).mpr
          ⟨pt (yoneda.obj U.toScheme) z.snd, hptz.symm⟩)
          (hyfac T z.fst ((hkey T z.fst).mpr
            ⟨pt (yoneda.obj U.toScheme) z.snd, hptz.symm⟩)) hptz.symm)
  · exact ⟨(StackOver.twoFibreProductLiftWithCells ev openMap Zc.2 bOver hθ').2.1⟩
  · intro T x
    have h2 : (ev.left.app ⟨op T⟩).toFunctor.obj x =
        (⟨⟨pt (yoneda.obj S) ((ev.left.app ⟨op T⟩).toFunctor.obj x)⟩⟩ :
          (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩) :=
      pt_injective rfl
    constructor
    · intro hx
      have h1 := (ClosedSubstack.mem_inverseImage_iff W ev.left ⟨op T⟩ x).mp hx
      rw [h2] at h1
      exact (hW T _).mp h1
    · intro hp
      refine (ClosedSubstack.mem_inverseImage_iff W ev.left ⟨op T⟩ x).mpr ?_
      rw [h2]
      exact (hW T _).mpr hp

/-- The closed diagonal locus of an evaluation map has the expected complementary stack. -/
@[blueprint "evaluation_diagonal_complement_stack_clause"]
theorem evaluationDiagonalComplementStackClause
    {B : Scheme.{0}} {Y P : Over B} [IsSeparated P.hom]
    (i : Y ⟶ P) [AlgebraicGeometry.IsClosedImmersion i.left] :
    let ambient := P.left
    let ambientToBase := P.hom
    let Prod : Scheme.{0} := pullback ambientToBase ambientToBase
    let ambientDiagonal : ambient ⟶ Prod := pullback.diagonal ambientToBase
    let ambientOpen : Prod.Opens := ⟨(Set.range ambientDiagonal)ᶜ,
      isOpen_compl_iff.mpr ambientDiagonal.isClosedEmbedding.isClosed_range⟩
    let embedding := i.left
    let hi := Over.w i
    let X2 := schemePower Y 2
    let i2 : X2.left ⟶ Prod :=
      pullback.lift
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding)
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                    ambientToBase).symm)))))
    let diagX : Y.left ⟶ X2.left := (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left
    let UXX : X2.left.Opens := i2 ⁻¹ᵁ ambientOpen
    let X2Stack : StackOver B :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver B :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    ∀ (M : StackOver B) (ev : StackOver.Hom M X2Stack),
      let U := StackOver.twoFibreProduct ev openMapXX
      let j := StackOver.twoFibreProductFst ev openMapXX
      ∃ (Z : ClosedSubstack M.X),
        let Zc := Z.openComplement M
        ∃ (eU : StackOver.Hom Zc.1 U),
          (∀ T : Scheme.{0}, (eU.left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
          Nonempty
            ((show Zc.1.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
                Pseudofunctor.StrongTrans.vcomp eU.left j.left) ≅ Zc.2.left) ∧
          ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
            Z.objects.prop ⟨op T⟩ x →
              ∃ p : T ⟶ Y.left,
                p ≫ diagX = pt (yoneda.obj X2.left) ((ev.left.app ⟨op T⟩).toFunctor.obj x) := by
  intro ambient ambientToBase Prod ambientDiagonal ambientOpen embedding hi X2 i2 diagX UXX
    X2Stack UXXStack openMapXX M ev
  haveI : AlgebraicGeometry.IsClosedImmersion diagX := schemePowerTwo_diagonal_isClosedImmersion i
  have hUeq : (UXX : Set X2.left) = (Set.range diagX)ᶜ := schemePowerTwo_openCompl_eq i
  obtain ⟨Z, eU, h1, h2, h3⟩ := equiv_openComplement_inverseImage hUeq X2.hom M ev
  exact ⟨Z, eU, h1, h2, fun T x hx => (h3 T x).mp hx⟩

end HodgeAtoms
