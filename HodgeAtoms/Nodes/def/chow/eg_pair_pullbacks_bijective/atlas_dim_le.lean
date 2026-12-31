module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Analysis.Normed.Order.Lattice
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleFibreSupportDimension
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Composite
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Dimension
import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

private lemma spaceRep_naturality_w {X : SchPseudofunctor.{u}}
    {U V : Scheme.{u}} {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b : (schemeStack V).toSchPseudofunctor ⟶ X}
    (S : SpaceRep a b) {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (z : S.space.obj c) :
    (a.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S.toSource.app c z⟩⟩ ≫
      (X.map w.toLoc).toFunctor.map ((S.equiv c).obj ⟨⟨z⟩⟩).iso.hom ≫
      (b.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S.toBase.app c z⟩⟩ ≫
      (b.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (X := c')
          (M := ⟨⟨(yoneda.obj V).map w (S.toBase.app c z)⟩⟩)
          (N := ⟨⟨S.toBase.app c' (S.space.map w z)⟩⟩)
          (by exact (NatTrans.naturality_apply S.toBase w z).symm)) =
    (a.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U) (X := c')
          (M := ⟨⟨(yoneda.obj U).map w (S.toSource.app c z)⟩⟩)
          (N := ⟨⟨S.toSource.app c' (S.space.map w z)⟩⟩)
          (by exact (NatTrans.naturality_apply S.toSource w z).symm)) ≫
      ((S.equiv c').obj ⟨⟨S.space.map w z⟩⟩).iso.hom := by
  have hnat := ((S.naturality w).inv.app ⟨⟨z⟩⟩).w
  dsimp only [Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hnat
  have hnat0 := hnat.symm
  simp only [Category.assoc] at hnat0
  have hfst : ((S.naturality w).inv.app ⟨⟨z⟩⟩).fst =
      Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U) (X := c')
        (M := ⟨⟨(yoneda.obj U).map w (S.toSource.app c z)⟩⟩)
        (N := ⟨⟨S.toSource.app c' (S.space.map w z)⟩⟩)
        (by exact (NatTrans.naturality_apply S.toSource w z).symm) := Discrete.hom_eq
  have hsnd : ((S.naturality w).inv.app ⟨⟨z⟩⟩).snd =
      Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (X := c')
        (M := ⟨⟨(yoneda.obj V).map w (S.toBase.app c z)⟩⟩)
        (N := ⟨⟨S.toBase.app c' (S.space.map w z)⟩⟩)
        (by exact (NatTrans.naturality_apply S.toBase w z).symm) := Discrete.hom_eq
  rw [hfst, hsnd] at hnat0
  exact hnat0

private lemma spaceRep_swap_iso {X : SchPseudofunctor.{u}} (hX : IsGroupoidValued X)
    {U V : Scheme.{u}} {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b : (schemeStack V).toSchPseudofunctor ⟶ X}
    (R₁ : SpaceRep a b) (R₂ : SpaceRep b a) :
    ∃ e : R₁.space ≅ R₂.space,
      e.hom ≫ R₂.toBase = R₁.toSource ∧
      e.hom ≫ R₂.toSource = R₁.toBase := by
  classical
  have mkMap : ∀ {U' V' : Scheme.{u}} {a' : (schemeStack U').toSchPseudofunctor ⟶ X}
      {b' : (schemeStack V').toSchPseudofunctor ⟶ X}
      (S₁ : SpaceRep a' b') (S₂ : SpaceRep b' a'),
      ∃ l : S₁.space ⟶ S₂.space,
        l ≫ S₂.toBase = S₁.toSource ∧ l ≫ S₂.toSource = S₁.toBase ∧
        ∀ (c : Scheme.{u}ᵒᵖ) (z : S₁.space.obj c),
          Nonempty ((S₂.equiv c).obj ⟨⟨l.app c z⟩⟩ ≅
            ⟨⟨⟨S₁.toBase.app c z⟩⟩, ⟨⟨S₁.toSource.app c z⟩⟩,
              ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso.symm⟩) := by
    intro U' V' a' b' S₁ S₂
    let θ (c : Scheme.{u}ᵒᵖ) (z : S₁.space.obj c) :
        (b'.app ⟨c⟩).toFunctor.obj ⟨⟨S₁.toBase.app c z⟩⟩ ≅
          (a'.app ⟨c⟩).toFunctor.obj ⟨⟨S₁.toSource.app c z⟩⟩ :=
      ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso.symm
    have hθ : ∀ {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (z : S₁.space.obj c),
        ((b'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toBase.app c z⟩⟩ ≫
            (X.map w.toLoc).toFunctor.map (θ c z).hom ≫
              (a'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toSource.app c z⟩⟩) ≫
            (a'.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U') (X := c')
                (M := ⟨⟨(yoneda.obj U').map w (S₁.toSource.app c z)⟩⟩)
                (N := ⟨⟨S₁.toSource.app c' (S₁.space.map w z)⟩⟩)
                (NatTrans.naturality_apply S₁.toSource w z).symm) =
          (b'.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V') (X := c')
                (M := ⟨⟨(yoneda.obj V').map w (S₁.toBase.app c z)⟩⟩)
                (N := ⟨⟨S₁.toBase.app c' (S₁.space.map w z)⟩⟩)
                (NatTrans.naturality_apply S₁.toBase w z).symm) ≫
            (θ c' (S₁.space.map w z)).hom := by
      intro c c' w z
      have _ := hX c'.unop
      have hnat' := spaceRep_naturality_w S₁ w z
      dsimp only [θ, Iso.symm_hom]
      have hL : (X.map w.toLoc).toFunctor.map ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso.inv ≫
          (X.map w.toLoc).toFunctor.map ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso.hom =
          𝟙 ((X.map w.toLoc).toFunctor.obj ((b'.app ⟨c⟩).toFunctor.obj ⟨⟨S₁.toBase.app c z⟩⟩)) :=
        ((X.map w.toLoc).toFunctor.mapIso ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso).inv_hom_id
      have ha_inv : (a'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toSource.app c z⟩⟩ ≫
          (a'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toSource.app c z⟩⟩ = 𝟙 _ := by
        simp [Cat.Hom₂.comp_app]
      have hb_hom : (b'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toBase.app c z⟩⟩ ≫
          (b'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c z⟩⟩ = 𝟙 _ := by
        simp [Cat.Hom₂.comp_app]
      have hnat_inv := congrArg (fun k =>
        (b'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toBase.app c z⟩⟩ ≫
        (X.map w.toLoc).toFunctor.map ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso.inv ≫
        (a'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toSource.app c z⟩⟩ ≫
        k ≫ ((S₁.equiv c').obj ⟨⟨S₁.space.map w z⟩⟩).iso.inv) hnat'
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hnat_inv
      rw [← Category.assoc ((a'.naturality w.toLoc).inv.toNatTrans.app _), ha_inv, Category.id_comp,
        ← Category.assoc ((X.map w.toLoc).toFunctor.map _), hL, Category.id_comp,
        ← Category.assoc ((b'.naturality w.toLoc).hom.toNatTrans.app _), hb_hom, Category.id_comp] at hnat_inv
      simpa only [Category.assoc] using hnat_inv.symm
    obtain ⟨l, hl⟩ := SpaceRep.exists_lift (A := AlgSpace.ofScheme.obj V') S₂
      S₁.toBase S₁.toSource θ hθ
    have hbase : l ≫ S₂.toBase = S₁.toSource := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change S₂.toBase.app c (l.app c z) = S₁.toSource.app c z
      rw [SpaceRep.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    have hsrc : l ≫ S₂.toSource = S₁.toBase := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change S₂.toSource.app c (l.app c z) = S₁.toBase.app c z
      rw [SpaceRep.toSource_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
    exact ⟨l, hbase, hsrc, hl⟩
  obtain ⟨l₁, hl₁b, hl₁s, hl₁⟩ := mkMap R₁ R₂
  obtain ⟨l₂, hl₂b, hl₂s, hl₂⟩ := mkMap R₂ R₁
  have hl₁₂ : l₁ ≫ l₂ = 𝟙 R₁.space := by
    ext c z
    have _ := R₁.isEquivalence c
    obtain ⟨e₁⟩ := hl₁ c z
    obtain ⟨e₂⟩ := hl₂ c (l₁.app c z)
    have ecomp : (R₁.equiv c).obj ⟨⟨l₂.app c (l₁.app c z)⟩⟩ ≅ (R₁.equiv c).obj ⟨⟨z⟩⟩ := by
      refine e₂ ≪≫ Limits.CategoricalPullback.mkIso
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.snd))
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst)) ?_
      have _ := hX c.unop
      have hw := e₁.hom.w
      simp only [Iso.symm_hom] at hw ⊢
      have he1_inv : ((R₂.equiv c).obj ⟨⟨l₁.app c z⟩⟩).iso.inv ≫
          (b.app ⟨c⟩).toFunctor.map e₁.hom.fst =
          (a.app ⟨c⟩).toFunctor.map e₁.hom.snd ≫ ((R₁.equiv c).obj ⟨⟨z⟩⟩).iso.hom := by
        have h := congrArg (fun k => ((R₂.equiv c).obj ⟨⟨l₁.app c z⟩⟩).iso.inv ≫ k ≫
          ((R₁.equiv c).obj ⟨⟨z⟩⟩).iso.hom) hw
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
        exact h
      have hfst : (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.snd)).hom =
          e₁.hom.snd := Discrete.hom_eq
      have hsnd : (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst)).hom =
          e₁.hom.fst := Discrete.hom_eq
      rw [hfst, hsnd]
      exact he1_inv.symm
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₁.equiv c).preimageIso ecomp).hom
  have hl₂₁ : l₂ ≫ l₁ = 𝟙 R₂.space := by
    ext c z
    have _ := R₂.isEquivalence c
    obtain ⟨e₂⟩ := hl₂ c z
    obtain ⟨e₁⟩ := hl₁ c (l₂.app c z)
    have ecomp : (R₂.equiv c).obj ⟨⟨l₁.app c (l₂.app c z)⟩⟩ ≅ (R₂.equiv c).obj ⟨⟨z⟩⟩ := by
      refine e₁ ≪≫ Limits.CategoricalPullback.mkIso
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.snd))
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.fst)) ?_
      have _ := hX c.unop
      have hw := e₂.hom.w
      simp only [Iso.symm_hom] at hw ⊢
      have he2_inv : ((R₁.equiv c).obj ⟨⟨l₂.app c z⟩⟩).iso.inv ≫
          (a.app ⟨c⟩).toFunctor.map e₂.hom.fst =
          (b.app ⟨c⟩).toFunctor.map e₂.hom.snd ≫ ((R₂.equiv c).obj ⟨⟨z⟩⟩).iso.hom := by
        have h := congrArg (fun k => ((R₁.equiv c).obj ⟨⟨l₂.app c z⟩⟩).iso.inv ≫ k ≫
          ((R₂.equiv c).obj ⟨⟨z⟩⟩).iso.hom) hw
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
        exact h
      have hfst : (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.snd)).hom =
          e₂.hom.snd := Discrete.hom_eq
      have hsnd : (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.fst)).hom =
          e₂.hom.fst := Discrete.hom_eq
      rw [hfst, hsnd]
      exact he2_inv.symm
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₂.equiv c).preimageIso ecomp).hom
  exact ⟨⟨l₁, l₂, hl₁₂, hl₂₁⟩, hl₁b, hl₁s⟩

/-- The two factors of a represented two-fibre product can be interchanged. -/
theorem spaceRepSwapIso {X : SchPseudofunctor.{u}} (hX : IsGroupoidValued X)
    {U V : Scheme.{u}} {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b : (schemeStack V).toSchPseudofunctor ⟶ X}
    (R₁ : SpaceRep a b) (R₂ : SpaceRep b a) :
    ∃ e : R₁.space ≅ R₂.space,
      e.hom ≫ R₂.toBase = R₁.toSource ∧
      e.hom ≫ R₂.toSource = R₁.toBase :=
  spaceRep_swap_iso hX R₁ R₂

private lemma spaceRep_unique_iso {X : SchPseudofunctor.{u}} (_hX : IsGroupoidValued X)
    {U V : Scheme.{u}} {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b : (schemeStack V).toSchPseudofunctor ⟶ X}
    (R₁ R₂ : SpaceRep a b) :
    ∃ e : R₁.space ≅ R₂.space,
      e.hom ≫ R₂.toBase = R₁.toBase ∧
      e.hom ≫ R₂.toSource = R₁.toSource := by
  classical
  have h1 : ∀ (S₁ S₂ : SpaceRep a b),
      ∃ l : S₁.space ⟶ S₂.space,
        l ≫ S₂.toBase = S₁.toBase ∧ l ≫ S₂.toSource = S₁.toSource ∧
        ∀ (c : Scheme.{u}ᵒᵖ) (z : S₁.space.obj c),
          Nonempty ((S₂.equiv c).obj ⟨⟨l.app c z⟩⟩ ≅ (S₁.equiv c).obj ⟨⟨z⟩⟩) := by
    intro S₁ S₂
    let θ (c : Scheme.{u}ᵒᵖ) (z : S₁.space.obj c) :
        (a.app ⟨c⟩).toFunctor.obj ⟨⟨S₁.toSource.app c z⟩⟩ ≅
          (b.app ⟨c⟩).toFunctor.obj ⟨⟨S₁.toBase.app c z⟩⟩ :=
      ((S₁.equiv c).obj ⟨⟨z⟩⟩).iso
    have hθ : ∀ {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (z : S₁.space.obj c),
        ((a.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toSource.app c z⟩⟩ ≫
            (X.map w.toLoc).toFunctor.map (θ c z).hom ≫
              (b.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c z⟩⟩) ≫
            (b.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V) (X := c')
                (M := ⟨⟨(yoneda.obj V).map w (S₁.toBase.app c z)⟩⟩)
                (N := ⟨⟨S₁.toBase.app c' (S₁.space.map w z)⟩⟩)
                (NatTrans.naturality_apply S₁.toBase w z).symm) =
          (a.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U) (X := c')
                (M := ⟨⟨(yoneda.obj U).map w (S₁.toSource.app c z)⟩⟩)
                (N := ⟨⟨S₁.toSource.app c' (S₁.space.map w z)⟩⟩)
                (NatTrans.naturality_apply S₁.toSource w z).symm) ≫
            (θ c' (S₁.space.map w z)).hom := by
      intro c c' w z
      simpa only [Category.assoc] using spaceRep_naturality_w S₁ w z
    obtain ⟨l, hl⟩ := SpaceRep.exists_lift (A := AlgSpace.ofScheme.obj U) S₂
      S₁.toSource S₁.toBase θ hθ
    have hbase : l ≫ S₂.toBase = S₁.toBase := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change S₂.toBase.app c (l.app c z) = S₁.toBase.app c z
      rw [SpaceRep.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    have hsrc : l ≫ S₂.toSource = S₁.toSource := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change S₂.toSource.app c (l.app c z) = S₁.toSource.app c z
      rw [SpaceRep.toSource_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
    refine ⟨l, hbase, hsrc, fun c z => ?_⟩
    obtain ⟨e⟩ := hl c z
    exact ⟨e⟩
  obtain ⟨l₁, hl₁b, hl₁s, hl₁⟩ := h1 R₁ R₂
  obtain ⟨l₂, hl₂b, hl₂s, hl₂⟩ := h1 R₂ R₁
  have hl₁₂ : l₁ ≫ l₂ = 𝟙 R₁.space := by
    ext c z
    have _ := R₁.isEquivalence c
    obtain ⟨e₁⟩ := hl₁ c z
    obtain ⟨e₂⟩ := hl₂ c (l₁.app c z)
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₁.equiv c).preimageIso (e₂ ≪≫ e₁)).hom
  have hl₂₁ : l₂ ≫ l₁ = 𝟙 R₂.space := by
    ext c z
    have _ := R₂.isEquivalence c
    obtain ⟨e₂⟩ := hl₂ c z
    obtain ⟨e₁⟩ := hl₁ c (l₂.app c z)
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₂.equiv c).preimageIso (e₁ ≪≫ e₂)).hom
  exact ⟨⟨l₁, l₂, hl₁₂, hl₂₁⟩, hl₁b, hl₁s⟩

private lemma strongTrans_iso_pullback_nat {X : SchPseudofunctor.{u}}
    {V₁' V₂' T : Scheme.{u}}
    {b₁' : (schemeStack V₁').toSchPseudofunctor ⟶ X}
    {b₂' : (schemeStack V₂').toSchPseudofunctor ⟶ X}
    (g₁' : T ⟶ V₁') (g₂' : T ⟶ V₂')
    (ψ' : (b₁'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₁'⟩⟩ ≅ (b₂'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂'⟩⟩)
    {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (m : unop c ⟶ T) (m' : unop c' ⟶ T)
    (hm' : w.unop ≫ m = m') :
    let ψ_m (d : Scheme.{u}ᵒᵖ) (k : unop d ⟶ T) :
        (b₁'.app ⟨d⟩).toFunctor.obj ⟨⟨k ≫ g₁'⟩⟩ ≅ (b₂'.app ⟨d⟩).toFunctor.obj ⟨⟨k ≫ g₂'⟩⟩ :=
      (Cat.Hom.toNatIso (b₁'.naturality k.op.toLoc)).app ⟨⟨g₁'⟩⟩ ≪≫
        (X.map k.op.toLoc).toFunctor.mapIso ψ' ≪≫
        ((Cat.Hom.toNatIso (b₂'.naturality k.op.toLoc)).app ⟨⟨g₂'⟩⟩).symm
    (b₁'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨m ≫ g₁'⟩⟩ ≫
      (X.map w.toLoc).toFunctor.map (ψ_m c m).hom ≫
      (b₂'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨m ≫ g₂'⟩⟩ ≫
      (b₂'.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₂') (X := c')
          (M := ⟨⟨w.unop ≫ m ≫ g₂'⟩⟩) (N := ⟨⟨m' ≫ g₂'⟩⟩)
          (by rw [← Category.assoc, hm'])) =
    (b₁'.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩) (N := ⟨⟨m' ≫ g₁'⟩⟩)
          (by rw [← Category.assoc, hm'])) ≫
      (ψ_m c' m').hom := by
  intro ψ_m
  subst hm'
  have hc1 := Pseudofunctor.StrongTrans.naturality_comp'_hom_app b₁'
    m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl ⟨⟨g₁'⟩⟩
  have hc2 := Pseudofunctor.StrongTrans.naturality_comp'_inv_app b₂'
    m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl ⟨⟨g₂'⟩⟩
  have hXnat := ((X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans).naturality ψ'.hom
  dsimp only [ψ_m, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (b₁'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨m ≫ g₁'⟩⟩ ≫
      (X.map w.toLoc).toFunctor.map
        ((b₁'.naturality m.op.toLoc).hom.toNatTrans.app ⟨⟨g₁'⟩⟩ ≫
          (X.map m.op.toLoc).toFunctor.map ψ'.hom ≫
          (b₂'.naturality m.op.toLoc).inv.toNatTrans.app ⟨⟨g₂'⟩⟩) ≫
      (b₂'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨m ≫ g₂'⟩⟩ ≫ _ =
    _ ≫ (b₁'.naturality (w.unop ≫ m).op.toLoc).hom.toNatTrans.app ⟨⟨g₁'⟩⟩ ≫
      (X.map (w.unop ≫ m).op.toLoc).toFunctor.map ψ'.hom ≫
      (b₂'.naturality (w.unop ≫ m).op.toLoc).inv.toNatTrans.app ⟨⟨g₂'⟩⟩
  simp only [Functor.map_comp, Category.assoc] at hc1 hc2 hXnat ⊢
  rw [hc1, hc2]
  simp only [Category.assoc]
  have hXnat' :
      (X.map w.toLoc).toFunctor.map ((X.map m.op.toLoc).toFunctor.map ψ'.hom) ≫
        (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app _ =
      (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app _ ≫
        (X.map (w.unop ≫ m).op.toLoc).toFunctor.map ψ'.hom := hXnat
  have h1 : ((schemeStack V₁').toSchPseudofunctor.mapComp' m.op.toLoc w.toLoc
      (w.unop ≫ m).op.toLoc rfl).hom.toNatTrans.app ⟨⟨g₁'⟩⟩ =
    Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
      (M := ⟨⟨(w.unop ≫ m) ≫ g₁'⟩⟩) (N := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩)
      (Category.assoc w.unop m g₁') :=
    Discrete.hom_eq
  have h2 : ((schemeStack V₂').toSchPseudofunctor.mapComp' m.op.toLoc w.toLoc
      (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app ⟨⟨g₂'⟩⟩ =
    Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₂') (X := c')
      (M := ⟨⟨w.unop ≫ m ≫ g₂'⟩⟩) (N := ⟨⟨(w.unop ≫ m) ≫ g₂'⟩⟩)
      (Category.assoc w.unop m g₂').symm :=
    Discrete.hom_eq
  rw [h1, h2]
  have hc_id : (b₁'.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩) (N := ⟨⟨(w.unop ≫ m) ≫ g₁'⟩⟩)
          (Category.assoc w.unop m g₁').symm) ≫
      (b₁'.app ⟨c'⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨(w.unop ≫ m) ≫ g₁'⟩⟩) (N := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩)
          (Category.assoc w.unop m g₁')) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (b₁'.app ⟨c'⟩).toFunctor.map Discrete.hom_eq).trans
      ((b₁'.app ⟨c'⟩).toFunctor.map_id _)
  have h1' : ∀ z, (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).hom.toNatTrans.app z ≫
      (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app z = 𝟙 _ := by
    intro z; simp
  have h2' : ∀ z, (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app z ≫
      (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro z; simp
  have halg : ∀ {C : Type _} [Category C] {A₀ A₁ A₂ B D E F G : C}
      (u₁ : A₀ ⟶ A₁) (u₂ : A₁ ⟶ A₀) (f : A₀ ⟶ B) (g : B ⟶ D)
      (ψ₁ : D ⟶ E) (k₁ : D ⟶ F) (ψ₂ : F ⟶ G) (k₂ : G ⟶ E) (rest : E ⟶ A₂),
      u₁ ≫ u₂ = 𝟙 A₀ → ψ₁ = k₁ ≫ ψ₂ ≫ k₂ →
      f ≫ g ≫ ψ₁ ≫ rest = u₁ ≫ u₂ ≫ f ≫ g ≫ k₁ ≫ ψ₂ ≫ k₂ ≫ rest := by
    intro C _ A₀ A₁ A₂ B D E F G u₁ u₂ f g ψ₁ k₁ ψ₂ k₂ rest hu hψ
    rw [← Category.assoc u₁ u₂, hu, Category.id_comp, hψ]
    simp only [Category.assoc]
  have hmid_ψ : (X.map w.toLoc).toFunctor.map ((X.map m.op.toLoc).toFunctor.map ψ'.hom) =
      (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).inv.toNatTrans.app
          ((b₁'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₁'⟩⟩) ≫
        (X.map (w.unop ≫ m).op.toLoc).toFunctor.map ψ'.hom ≫
        (X.mapComp' m.op.toLoc w.toLoc (w.unop ≫ m).op.toLoc rfl).hom.toNatTrans.app
          ((b₂'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂'⟩⟩) :=
    (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (h2' ((b₂'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂'⟩⟩)).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hXnat').trans (Category.assoc _ _ _))))
  exact halg _ _ _ _ _ _ _ _ _ hc_id hmid_ψ

private lemma spaceRep_baseChange_nat {X : SchPseudofunctor.{u}}
    {U V₁' V₂' T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b₁' : (schemeStack V₁').toSchPseudofunctor ⟶ X}
    {b₂' : (schemeStack V₂').toSchPseudofunctor ⟶ X}
    (g₁' : T ⟶ V₁') (g₂' : T ⟶ V₂')
    (ψ' : (b₁'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₁'⟩⟩ ≅ (b₂'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂'⟩⟩)
    (S₁ : SpaceRep a b₁')
    {P₁ : SchemePresheaf.{u}} (p₁ : P₁ ⟶ S₁.space) (p₂ : P₁ ⟶ yoneda.obj T)
    (hcond_nat : p₁ ≫ S₁.toBase = p₂ ≫ yoneda.map g₁')
    {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c')
    (z : P₁.obj c) :
    let hcond (d : Scheme.{u}ᵒᵖ) (q : P₁.obj d) :
        S₁.toBase.app d (p₁.app d q) = p₂.app d q ≫ g₁' := by
      have hc := congrArg (fun f : P₁ ⟶ yoneda.obj V₁' => f.app d q) hcond_nat
      simpa using hc
    let ψ_m (d : Scheme.{u}ᵒᵖ) (m : unop d ⟶ T) :
        (b₁'.app ⟨d⟩).toFunctor.obj ⟨⟨m ≫ g₁'⟩⟩ ≅ (b₂'.app ⟨d⟩).toFunctor.obj ⟨⟨m ≫ g₂'⟩⟩ :=
      (Cat.Hom.toNatIso (b₁'.naturality m.op.toLoc)).app ⟨⟨g₁'⟩⟩ ≪≫
        (X.map m.op.toLoc).toFunctor.mapIso ψ' ≪≫
        ((Cat.Hom.toNatIso (b₂'.naturality m.op.toLoc)).app ⟨⟨g₂'⟩⟩).symm
    let θ (d : Scheme.{u}ᵒᵖ) (q : P₁.obj d) :
        (a.app ⟨d⟩).toFunctor.obj ⟨⟨(p₁ ≫ S₁.toSource).app d q⟩⟩ ≅
          (b₂'.app ⟨d⟩).toFunctor.obj ⟨⟨(p₂ ≫ yoneda.map g₂').app d q⟩⟩ :=
      ((S₁.equiv d).obj ⟨⟨p₁.app d q⟩⟩).iso ≪≫
        (b₁'.app ⟨d⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk
          ((SpaceRep.toBase_app S₁ d (p₁.app d q)).symm.trans (hcond d q))) ≪≫
        ψ_m d (p₂.app d q)
    ((a.naturality w.toLoc).hom.toNatTrans.app ⟨⟨(p₁ ≫ S₁.toSource).app c z⟩⟩ ≫
        (X.map w.toLoc).toFunctor.map (θ c z).hom ≫
          (b₂'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨(p₂ ≫ yoneda.map g₂').app c z⟩⟩) ≫
        (b₂'.app ⟨c'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₂') (X := c')
            (M := ⟨⟨(yoneda.obj V₂').map w ((p₂ ≫ yoneda.map g₂').app c z)⟩⟩)
            (N := ⟨⟨(p₂ ≫ yoneda.map g₂').app c' (P₁.map w z)⟩⟩)
            (by exact (NatTrans.naturality_apply (p₂ ≫ yoneda.map g₂') w z).symm)) =
      (a.app ⟨c'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U) (X := c')
            (M := ⟨⟨(yoneda.obj U).map w ((p₁ ≫ S₁.toSource).app c z)⟩⟩)
            (N := ⟨⟨(p₁ ≫ S₁.toSource).app c' (P₁.map w z)⟩⟩)
            (by exact (NatTrans.naturality_apply (p₁ ≫ S₁.toSource) w z).symm)) ≫
        (θ c' (P₁.map w z)).hom := by
  intro hcond ψ_m θ
  let r := p₁.app c z
  let m : unop c ⟶ T := p₂.app c z
  let m' : unop c' ⟶ T := p₂.app c' (P₁.map w z)
  have hm' : w.unop ≫ m = m' := (NatTrans.naturality_apply p₂ w z).symm
  have hψ_nat := strongTrans_iso_pullback_nat g₁' g₂' ψ' w m m' hm'
  have hS1' := spaceRep_naturality_w S₁ w r
  have hbnat := ((b₁'.naturality w.toLoc).hom.toNatTrans).naturality
    (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c)
      (M := ⟨⟨S₁.toBase.app c r⟩⟩) (N := ⟨⟨m ≫ g₁'⟩⟩) (hcond c z))
  dsimp only [θ, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  have hp1_nat : S₁.space.map w r = p₁.app c' (P₁.map w z) :=
    (NatTrans.naturality_apply p₁ w z).symm
  have hb_inv : (b₁'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩ ≫
      (b₁'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩ = 𝟙 _ := by
    have h := congrArg (fun t => t.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩)
      (b₁'.naturality w.toLoc).inv_hom_id
    simpa [Cat.Hom₂.comp_app] using h
  have hmid1 :
      (X.map w.toLoc).toFunctor.map ((b₁'.app ⟨c⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.isoMk
            ((SpaceRep.toBase_app S₁ c r).symm.trans (hcond c z))).hom) =
      (b₁'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩ ≫
        (b₁'.app ⟨c'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (by
            change w.unop ≫ S₁.toBase.app c r = w.unop ≫ m ≫ g₁'
            rw [hcond c z])) ≫
        (b₁'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨m ≫ g₁'⟩⟩ := by
    have h := congrArg (fun k => (b₁'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩ ≫ k) hbnat
    rw [← Category.assoc ((b₁'.naturality w.toLoc).inv.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩)
      ((b₁'.naturality w.toLoc).hom.toNatTrans.app ⟨⟨S₁.toBase.app c r⟩⟩), hb_inv,
      Category.id_comp] at h
    have heq1 : (Pseudofunctor.ofPresheaf.isoMk
          ((SpaceRep.toBase_app S₁ c r).symm.trans (hcond c z))).hom =
        Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c)
          (M := ⟨⟨S₁.toBase.app c r⟩⟩) (N := ⟨⟨m ≫ g₁'⟩⟩) (hcond c z) := Discrete.hom_eq
    have heq2 : ((schemeStack V₁').toSchPseudofunctor.map w.toLoc).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c)
            (M := ⟨⟨S₁.toBase.app c r⟩⟩) (N := ⟨⟨m ≫ g₁'⟩⟩) (hcond c z)) =
        Pseudofunctor.ofPresheaf.homMk (by
          change w.unop ≫ S₁.toBase.app c r = w.unop ≫ m ≫ g₁'
          rw [hcond c z]) := Discrete.hom_eq
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h
    rw [heq1, ← heq2]
    exact h.symm
  rw [hmid1]
  simp only [Category.assoc]
  dsimp only [NatTrans.comp_app, types_comp_apply, yoneda_map_app, yoneda_obj_map, ψ_m]
  dsimp only [m, m'] at hψ_nat
  erw [hψ_nat]
  have hcomb :
      (b₁'.app ⟨c'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨w.unop ≫ S₁.toBase.app c r⟩⟩) (N := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩) (by rw [hcond c z])) ≫
        (b₁'.app ⟨c'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨w.unop ≫ m ≫ g₁'⟩⟩) (N := ⟨⟨m' ≫ g₁'⟩⟩) (by rw [← Category.assoc, hm'])) =
      (b₁'.app ⟨c'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨w.unop ≫ S₁.toBase.app c r⟩⟩) (N := ⟨⟨S₁.toBase.app c' (S₁.space.map w r)⟩⟩)
          (NatTrans.naturality_apply S₁.toBase w r).symm) ≫
        (b₁'.app ⟨c'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj V₁') (X := c')
          (M := ⟨⟨S₁.toBase.app c' (S₁.space.map w r)⟩⟩) (N := ⟨⟨m' ≫ g₁'⟩⟩) (by
            rw [hp1_nat]; exact hcond c' (P₁.map w z))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ Discrete.hom_eq
  dsimp only [yoneda_obj_map, r, m, m'] at hcomb
  erw [← Category.assoc ((b₁'.app ⟨c'⟩).toFunctor.map _), hcomb]
  simp only [Category.assoc]
  have hS1_rw := congrArg (· ≫ (b₁'.app ⟨c'⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk
      (P := yoneda.obj V₁') (X := c') (M := ⟨⟨S₁.toBase.app c' (S₁.space.map w r)⟩⟩) (N := ⟨⟨m' ≫ g₁'⟩⟩)
      (by rw [hp1_nat]; exact hcond c' (P₁.map w z))) ≫ (ψ_m c' m').hom) hS1'
  simp only [Category.assoc] at hS1_rw
  dsimp only [yoneda_obj_map, r, m, m', ψ_m] at hS1_rw
  erw [hS1_rw]
  have hfin : ∀ {r₁ r₂ : S₁.space.obj c'} (_hr : r₁ = r₂)
      (u₁ : (⟨⟨w.unop ≫ S₁.toSource.app c (p₁.app c z)⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨c'⟩) ⟶
        ((S₁.equiv c').obj ⟨⟨r₁⟩⟩).fst)
      (u₂ : (⟨⟨w.unop ≫ S₁.toSource.app c (p₁.app c z)⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨c'⟩) ⟶
        ((S₁.equiv c').obj ⟨⟨r₂⟩⟩).fst)
      (v₁ : ((S₁.equiv c').obj ⟨⟨r₁⟩⟩).snd ⟶ ⟨⟨m' ≫ g₁'⟩⟩)
      (v₂ : ((S₁.equiv c').obj ⟨⟨r₂⟩⟩).snd ⟶ ⟨⟨m' ≫ g₁'⟩⟩),
      (a.app ⟨c'⟩).toFunctor.map u₁ ≫ ((S₁.equiv c').obj ⟨⟨r₁⟩⟩).iso.hom ≫
        (b₁'.app ⟨c'⟩).toFunctor.map v₁ ≫ (ψ_m c' m').hom =
      (a.app ⟨c'⟩).toFunctor.map u₂ ≫ ((S₁.equiv c').obj ⟨⟨r₂⟩⟩).iso.hom ≫
        (b₁'.app ⟨c'⟩).toFunctor.map v₂ ≫ (ψ_m c' m').hom := by
    rintro r₁ _ rfl u₁ u₂ v₁ v₂
    rw [show u₁ = u₂ from Discrete.hom_eq, show v₁ = v₂ from Discrete.hom_eq]
  exact hfin hp1_nat _ _ _ _

private lemma spaceRep_baseChange_map {X : SchPseudofunctor.{u}}
    {U V₁' V₂' T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b₁' : (schemeStack V₁').toSchPseudofunctor ⟶ X}
    {b₂' : (schemeStack V₂').toSchPseudofunctor ⟶ X}
    (g₁' : T ⟶ V₁') (g₂' : T ⟶ V₂')
    (ψ' : (b₁'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₁'⟩⟩ ≅ (b₂'.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂'⟩⟩)
    (S₁ : SpaceRep a b₁') (S₂ : SpaceRep a b₂') :
    ∃ l : Limits.pullback S₁.toBase (yoneda.map g₁') ⟶ Limits.pullback S₂.toBase (yoneda.map g₂'),
      l ≫ Limits.pullback.snd S₂.toBase (yoneda.map g₂') =
        Limits.pullback.snd S₁.toBase (yoneda.map g₁') ∧
      l ≫ Limits.pullback.fst S₂.toBase (yoneda.map g₂') ≫ S₂.toSource =
        Limits.pullback.fst S₁.toBase (yoneda.map g₁') ≫ S₁.toSource ∧
      ∀ (c : Scheme.{u}ᵒᵖ) (z : (Limits.pullback S₁.toBase (yoneda.map g₁')).obj c),
        let r₁ := (Limits.pullback.fst S₁.toBase (yoneda.map g₁')).app c z
        let r₂ := (Limits.pullback.fst S₂.toBase (yoneda.map g₂')).app c (l.app c z)
        let m : unop c ⟶ T := (Limits.pullback.snd S₁.toBase (yoneda.map g₁')).app c z
        let ψ_m : (b₁'.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₁'⟩⟩ ≅ (b₂'.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₂'⟩⟩ :=
          (Cat.Hom.toNatIso (b₁'.naturality m.op.toLoc)).app ⟨⟨g₁'⟩⟩ ≪≫
            (X.map m.op.toLoc).toFunctor.mapIso ψ' ≪≫
            ((Cat.Hom.toNatIso (b₂'.naturality m.op.toLoc)).app ⟨⟨g₂'⟩⟩).symm
        let hcond : S₁.toBase.app c r₁ = m ≫ g₁' := by
          have hc := congrArg (fun f : Limits.pullback S₁.toBase (yoneda.map g₁') ⟶
            yoneda.obj V₁' => f.app c z) (Limits.pullback.condition (f := S₁.toBase) (g := yoneda.map g₁'))
          simpa [r₁, m] using hc
        Nonempty ((S₂.equiv c).obj ⟨⟨r₂⟩⟩ ≅
          ⟨⟨⟨S₁.toSource.app c r₁⟩⟩, ⟨⟨m ≫ g₂'⟩⟩,
            ((S₁.equiv c).obj ⟨⟨r₁⟩⟩).iso ≪≫
              (b₁'.app ⟨c⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk
                ((SpaceRep.toBase_app S₁ c r₁).symm.trans hcond)) ≪≫ ψ_m⟩) := by
  classical
  let P₁ := Limits.pullback S₁.toBase (yoneda.map g₁')
  let p₁ : P₁ ⟶ S₁.space := Limits.pullback.fst S₁.toBase (yoneda.map g₁')
  let p₂ : P₁ ⟶ yoneda.obj T := Limits.pullback.snd S₁.toBase (yoneda.map g₁')
  let hcond (c : Scheme.{u}ᵒᵖ) (z : P₁.obj c) : S₁.toBase.app c (p₁.app c z) = p₂.app c z ≫ g₁' := by
    have hc := congrArg (fun f : P₁ ⟶ yoneda.obj V₁' => f.app c z)
      (Limits.pullback.condition (f := S₁.toBase) (g := yoneda.map g₁'))
    simpa [p₁, p₂] using hc
  let ψ_m (c : Scheme.{u}ᵒᵖ) (m : unop c ⟶ T) :
      (b₁'.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₁'⟩⟩ ≅ (b₂'.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₂'⟩⟩ :=
    (Cat.Hom.toNatIso (b₁'.naturality m.op.toLoc)).app ⟨⟨g₁'⟩⟩ ≪≫
      (X.map m.op.toLoc).toFunctor.mapIso ψ' ≪≫
      ((Cat.Hom.toNatIso (b₂'.naturality m.op.toLoc)).app ⟨⟨g₂'⟩⟩).symm
  let θ (c : Scheme.{u}ᵒᵖ) (z : P₁.obj c) :
      (a.app ⟨c⟩).toFunctor.obj ⟨⟨(p₁ ≫ S₁.toSource).app c z⟩⟩ ≅
        (b₂'.app ⟨c⟩).toFunctor.obj ⟨⟨(p₂ ≫ yoneda.map g₂').app c z⟩⟩ :=
    ((S₁.equiv c).obj ⟨⟨p₁.app c z⟩⟩).iso ≪≫
      (b₁'.app ⟨c⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk
        ((SpaceRep.toBase_app S₁ c (p₁.app c z)).symm.trans (hcond c z))) ≪≫
      ψ_m c (p₂.app c z)
  obtain ⟨lS, hlS⟩ := SpaceRep.exists_lift (A := AlgSpace.ofScheme.obj U) S₂
    (p₁ ≫ S₁.toSource) (p₂ ≫ yoneda.map g₂') θ
    (fun w z => spaceRep_baseChange_nat g₁' g₂' ψ' S₁ p₁ p₂ Limits.pullback.condition w z)
  have hlS_base : lS ≫ S₂.toBase = p₂ ≫ yoneda.map g₂' := by
    ext c z
    obtain ⟨e⟩ := hlS c z
    change S₂.toBase.app c (lS.app c z) = (p₂ ≫ yoneda.map g₂').app c z
    rw [SpaceRep.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
  have hlS_src : lS ≫ S₂.toSource = p₁ ≫ S₁.toSource := by
    ext c z
    obtain ⟨e⟩ := hlS c z
    change S₂.toSource.app c (lS.app c z) = (p₁ ≫ S₁.toSource).app c z
    rw [SpaceRep.toSource_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
  let l : P₁ ⟶ Limits.pullback S₂.toBase (yoneda.map g₂') :=
    Limits.pullback.lift lS p₂ hlS_base
  refine ⟨l, Limits.pullback.lift_snd _ _ _, ?_, fun c z => ?_⟩
  · rw [← Category.assoc, Limits.pullback.lift_fst, hlS_src]
  · have hl_fst : (Limits.pullback.fst S₂.toBase (yoneda.map g₂')).app c (l.app c z) = lS.app c z :=
      congrArg (fun f : P₁ ⟶ S₂.space => f.app c z) (Limits.pullback.lift_fst lS p₂ hlS_base)
    rw [hl_fst]
    exact hlS c z

private lemma spaceRep_baseChange_iso {X : SchPseudofunctor.{u}} (hX : IsGroupoidValued X)
    {U V₁ V₂ T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor ⟶ X}
    {b₁ : (schemeStack V₁).toSchPseudofunctor ⟶ X}
    {b₂ : (schemeStack V₂).toSchPseudofunctor ⟶ X}
    (g₁ : T ⟶ V₁) (g₂ : T ⟶ V₂)
    (ψ : (b₁.app ⟨op T⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ (b₂.app ⟨op T⟩).toFunctor.obj ⟨⟨g₂⟩⟩)
    (R₁ : SpaceRep a b₁) (R₂ : SpaceRep a b₂) :
    ∃ e : Limits.pullback R₁.toBase (yoneda.map g₁) ≅ Limits.pullback R₂.toBase (yoneda.map g₂),
      e.hom ≫ Limits.pullback.snd R₂.toBase (yoneda.map g₂) =
        Limits.pullback.snd R₁.toBase (yoneda.map g₁) ∧
      e.hom ≫ Limits.pullback.fst R₂.toBase (yoneda.map g₂) ≫ R₂.toSource =
        Limits.pullback.fst R₁.toBase (yoneda.map g₁) ≫ R₁.toSource ∧
      ∀ (c : Scheme.{u}ᵒᵖ) (z : (Limits.pullback R₁.toBase (yoneda.map g₁)).obj c),
        let r₁ := (Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z
        let r₂ := (Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c (e.hom.app c z)
        let m : unop c ⟶ T := (Limits.pullback.snd R₁.toBase (yoneda.map g₁)).app c z
        let ψ_m : (b₁.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₁⟩⟩ ≅ (b₂.app ⟨c⟩).toFunctor.obj ⟨⟨m ≫ g₂⟩⟩ :=
          (Cat.Hom.toNatIso (b₁.naturality m.op.toLoc)).app ⟨⟨g₁⟩⟩ ≪≫
            (X.map m.op.toLoc).toFunctor.mapIso ψ ≪≫
            ((Cat.Hom.toNatIso (b₂.naturality m.op.toLoc)).app ⟨⟨g₂⟩⟩).symm
        let hcond : R₁.toBase.app c r₁ = m ≫ g₁ := by
          have hc := congrArg (fun f : Limits.pullback R₁.toBase (yoneda.map g₁) ⟶
            yoneda.obj V₁ => f.app c z) (Limits.pullback.condition (f := R₁.toBase) (g := yoneda.map g₁))
          simpa [r₁, m] using hc
        Nonempty ((R₂.equiv c).obj ⟨⟨r₂⟩⟩ ≅
          ⟨⟨⟨R₁.toSource.app c r₁⟩⟩, ⟨⟨m ≫ g₂⟩⟩,
            ((R₁.equiv c).obj ⟨⟨r₁⟩⟩).iso ≪≫
              (b₁.app ⟨c⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk
                ((SpaceRep.toBase_app R₁ c r₁).symm.trans hcond)) ≪≫ ψ_m⟩) := by
  classical
  obtain ⟨l₁, hl₁_snd, hl₁_src, hl₁⟩ := spaceRep_baseChange_map g₁ g₂ ψ R₁ R₂
  obtain ⟨l₂, hl₂_snd, hl₂_src, hl₂⟩ := spaceRep_baseChange_map g₂ g₁ ψ.symm R₂ R₁
  have hl₁₂ : l₁ ≫ l₂ = 𝟙 _ := by
    apply Limits.pullback.hom_ext
    · ext c z
      have _ := R₁.isEquivalence c
      obtain ⟨e₁⟩ := hl₁ c z
      obtain ⟨e₂⟩ := hl₂ c (l₁.app c z)
      have hsnd_eq : (Limits.pullback.snd R₂.toBase (yoneda.map g₂)).app c (l₁.app c z) =
          (Limits.pullback.snd R₁.toBase (yoneda.map g₁)).app c z := by
        have h := congrArg (fun f : Limits.pullback R₁.toBase (yoneda.map g₁) ⟶
          yoneda.obj T => f.app c z) hl₁_snd
        simpa using h
      let m := (Limits.pullback.snd R₁.toBase (yoneda.map g₁)).app c z
      have ecomp : (R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c
          ((l₁ ≫ l₂).app c z)⟩⟩ ≅
          (R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z⟩⟩ := by
        refine e₂ ≪≫ Limits.CategoricalPullback.mkIso
          (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst))
          (Pseudofunctor.ofPresheaf.isoMk (by
            have h1 : (Limits.pullback.snd R₂.toBase (yoneda.map g₂)).app c (l₁.app c z) ≫ g₁ =
                R₁.toBase.app c ((Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z) := by
              rw [hsnd_eq]
              have hc := congrArg (fun f : Limits.pullback R₁.toBase (yoneda.map g₁) ⟶
                yoneda.obj V₁ => f.app c z) (Limits.pullback.condition (f := R₁.toBase) (g := yoneda.map g₁))
              simpa using hc.symm
            exact h1.trans (SpaceRep.toBase_app R₁ c _))) ?_
        have _ := hX c.unop
        have hw1 := e₁.hom.w
        have hcancel : ∀ {k : unop c ⟶ T},
            ((Cat.Hom.toNatIso (b₁.naturality k.op.toLoc)).app ⟨⟨g₁⟩⟩ ≪≫
              (X.map k.op.toLoc).toFunctor.mapIso ψ ≪≫
              ((Cat.Hom.toNatIso (b₂.naturality k.op.toLoc)).app ⟨⟨g₂⟩⟩).symm).hom ≫
            ((Cat.Hom.toNatIso (b₂.naturality k.op.toLoc)).app ⟨⟨g₂⟩⟩ ≪≫
              (X.map k.op.toLoc).toFunctor.mapIso ψ.symm ≪≫
              ((Cat.Hom.toNatIso (b₁.naturality k.op.toLoc)).app ⟨⟨g₁⟩⟩).symm).hom = 𝟙 _ := by
          intro k
          simp
        dsimp only [Iso.trans_hom, Functor.mapIso_hom]
        simp only [Category.assoc]
        have he₁_w : ((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c (l₁.app c z)⟩⟩).iso.hom =
            (a.app ⟨c⟩).toFunctor.map e₁.hom.fst ≫
              (((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z⟩⟩).iso.hom ≫
                (b₁.app ⟨c⟩).toFunctor.map (Pseudofunctor.ofPresheaf.isoMk (by
                  have hc := congrArg (fun f : Limits.pullback R₁.toBase (yoneda.map g₁) ⟶
                    yoneda.obj V₁ => f.app c z) (Limits.pullback.condition (f := R₁.toBase) (g := yoneda.map g₁))
                  exact (SpaceRep.toBase_app R₁ c _).symm.trans hc)).hom ≫
                ((Cat.Hom.toNatIso (b₁.naturality m.op.toLoc)).app ⟨⟨g₁⟩⟩ ≪≫
                  (X.map m.op.toLoc).toFunctor.mapIso ψ ≪≫
                  ((Cat.Hom.toNatIso (b₂.naturality m.op.toLoc)).app ⟨⟨g₂⟩⟩).symm).hom) ≫
              (b₂.app ⟨c⟩).toFunctor.map e₁.inv.snd := by
          have h := congrArg (· ≫ (b₂.app ⟨c⟩).toFunctor.map e₁.inv.snd) hw1
          have hsnd : e₁.hom.snd ≫ e₁.inv.snd = 𝟙 _ :=
            congrArg Limits.CategoricalPullback.Hom.snd e₁.hom_inv_id
          simp only [Category.assoc, ← Functor.map_comp, hsnd] at h
          rw [(b₂.app ⟨c⟩).toFunctor.map_id, Category.comp_id] at h
          exact h.symm
        rw [he₁_w]
        simp only [Category.assoc]
        have hstep : ∀ {k₂ : unop c ⟶ T} (hk : k₂ = m)
            (u₂ : (⟨⟨m ≫ g₂⟩⟩ : (schemeStack V₂).toSchPseudofunctor.obj ⟨c⟩) ⟶
              ((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c (l₁.app c z)⟩⟩).snd)
            (v₂ : ((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c (l₁.app c z)⟩⟩).snd ⟶
              ⟨⟨k₂ ≫ g₂⟩⟩)
            (u₁ : ((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z⟩⟩).snd ⟶
              ⟨⟨m ≫ g₁⟩⟩)
            (v₁ : ⟨⟨k₂ ≫ g₁⟩⟩ ⟶
              ((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c z⟩⟩).snd),
            (b₁.app ⟨c⟩).toFunctor.map u₁ ≫
              ((Cat.Hom.toNatIso (b₁.naturality m.op.toLoc)).app ⟨⟨g₁⟩⟩).hom ≫
              ((X.map m.op.toLoc).toFunctor.mapIso ψ).hom ≫
              (((Cat.Hom.toNatIso (b₂.naturality m.op.toLoc)).app ⟨⟨g₂⟩⟩).symm).hom ≫
              (b₂.app ⟨c⟩).toFunctor.map u₂ ≫
              (b₂.app ⟨c⟩).toFunctor.map v₂ ≫
              ((Cat.Hom.toNatIso (b₂.naturality k₂.op.toLoc)).app ⟨⟨g₂⟩⟩).hom ≫
              ((X.map k₂.op.toLoc).toFunctor.mapIso ψ.symm).hom ≫
              (((Cat.Hom.toNatIso (b₁.naturality k₂.op.toLoc)).app ⟨⟨g₁⟩⟩).symm).hom ≫
              (b₁.app ⟨c⟩).toFunctor.map v₁ = 𝟙 _ := by
          rintro _ rfl u₂ v₂ u₁ v₁
          have h2 : (b₂.app ⟨c⟩).toFunctor.map u₂ ≫ (b₂.app ⟨c⟩).toFunctor.map v₂ = 𝟙 _ := by
            rw [← Functor.map_comp, show u₂ ≫ v₂ = 𝟙 _ from Discrete.hom_eq,
              CategoryTheory.Functor.map_id]
          rw [← Category.assoc ((b₂.app ⟨c⟩).toFunctor.map u₂), h2, Category.id_comp]
          simp only [Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Functor.mapIso_symm,
            Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
            ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← Functor.map_comp, show u₁ ≫ v₁ = 𝟙 _ from Discrete.hom_eq,
            CategoryTheory.Functor.map_id]
        have hst := hstep hsnd_eq e₁.inv.snd
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at hst ⊢
        rw [hst, Category.comp_id]
        exact congrArg (· ≫ _) (congrArg _ Discrete.hom_eq)
      exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₁.equiv c).preimageIso ecomp).hom
    · rw [Category.assoc, hl₂_snd, hl₁_snd, Category.id_comp]
  have hl₂₁ : l₂ ≫ l₁ = 𝟙 _ := by
    apply Limits.pullback.hom_ext
    · ext c z
      have _ := R₂.isEquivalence c
      obtain ⟨e₂⟩ := hl₂ c z
      obtain ⟨e₁⟩ := hl₁ c (l₂.app c z)
      have hsnd_eq : (Limits.pullback.snd R₁.toBase (yoneda.map g₁)).app c (l₂.app c z) =
          (Limits.pullback.snd R₂.toBase (yoneda.map g₂)).app c z := by
        have h := congrArg (fun f : Limits.pullback R₂.toBase (yoneda.map g₂) ⟶
          yoneda.obj T => f.app c z) hl₂_snd
        simpa using h
      let m := (Limits.pullback.snd R₂.toBase (yoneda.map g₂)).app c z
      have ecomp : (R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c
          ((l₂ ≫ l₁).app c z)⟩⟩ ≅
          (R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c z⟩⟩ := by
        refine e₁ ≪≫ Limits.CategoricalPullback.mkIso
          (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₂.hom.fst))
          (Pseudofunctor.ofPresheaf.isoMk (by
            have h1 : (Limits.pullback.snd R₁.toBase (yoneda.map g₁)).app c (l₂.app c z) ≫ g₂ =
                R₂.toBase.app c ((Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c z) := by
              rw [hsnd_eq]
              have hc := congrArg (fun f : Limits.pullback R₂.toBase (yoneda.map g₂) ⟶
                yoneda.obj V₂ => f.app c z) (Limits.pullback.condition (f := R₂.toBase) (g := yoneda.map g₂))
              simpa using hc.symm
            exact h1.trans (SpaceRep.toBase_app R₂ c _))) ?_
        have _ := hX c.unop
        have hw2 := e₂.hom.w
        have hcancel : ∀ {k : unop c ⟶ T},
            ((Cat.Hom.toNatIso (b₂.naturality k.op.toLoc)).app ⟨⟨g₂⟩⟩ ≪≫
              (X.map k.op.toLoc).toFunctor.mapIso ψ.symm ≪≫
              ((Cat.Hom.toNatIso (b₁.naturality k.op.toLoc)).app ⟨⟨g₁⟩⟩).symm).hom ≫
            ((Cat.Hom.toNatIso (b₁.naturality k.op.toLoc)).app ⟨⟨g₁⟩⟩ ≪≫
              (X.map k.op.toLoc).toFunctor.mapIso ψ ≪≫
              ((Cat.Hom.toNatIso (b₂.naturality k.op.toLoc)).app ⟨⟨g₂⟩⟩).symm).hom = 𝟙 _ := by
          intro k
          simp
        dsimp only [Iso.trans_hom, Functor.mapIso_hom]
        simp only [Category.assoc]
        have he₂_w : ((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c (l₂.app c z)⟩⟩).iso.hom =
            (a.app ⟨c⟩).toFunctor.map e₂.hom.fst ≫
              (((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c z⟩⟩).iso.hom ≫
                (b₂.app ⟨c⟩).toFunctor.map (Pseudofunctor.ofPresheaf.isoMk (by
                  have hc := congrArg (fun f : Limits.pullback R₂.toBase (yoneda.map g₂) ⟶
                    yoneda.obj V₂ => f.app c z) (Limits.pullback.condition (f := R₂.toBase) (g := yoneda.map g₂))
                  exact (SpaceRep.toBase_app R₂ c _).symm.trans hc)).hom ≫
                ((Cat.Hom.toNatIso (b₂.naturality m.op.toLoc)).app ⟨⟨g₂⟩⟩ ≪≫
                  (X.map m.op.toLoc).toFunctor.mapIso ψ.symm ≪≫
                  ((Cat.Hom.toNatIso (b₁.naturality m.op.toLoc)).app ⟨⟨g₁⟩⟩).symm).hom) ≫
              (b₁.app ⟨c⟩).toFunctor.map e₂.inv.snd := by
          have h := congrArg (· ≫ (b₁.app ⟨c⟩).toFunctor.map e₂.inv.snd) hw2
          have hsnd : e₂.hom.snd ≫ e₂.inv.snd = 𝟙 _ :=
            congrArg Limits.CategoricalPullback.Hom.snd e₂.hom_inv_id
          simp only [Category.assoc, ← Functor.map_comp, hsnd] at h
          rw [(b₁.app ⟨c⟩).toFunctor.map_id, Category.comp_id] at h
          exact h.symm
        rw [he₂_w]
        simp only [Category.assoc]
        have hstep : ∀ {k₁ : unop c ⟶ T} (hk : k₁ = m)
            (u₁ : (⟨⟨m ≫ g₁⟩⟩ : (schemeStack V₁).toSchPseudofunctor.obj ⟨c⟩) ⟶
              ((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c (l₂.app c z)⟩⟩).snd)
            (v₁ : ((R₁.equiv c).obj ⟨⟨(Limits.pullback.fst R₁.toBase (yoneda.map g₁)).app c (l₂.app c z)⟩⟩).snd ⟶
              ⟨⟨k₁ ≫ g₁⟩⟩)
            (u₂ : ((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c z⟩⟩).snd ⟶
              ⟨⟨m ≫ g₂⟩⟩)
            (v₂ : ⟨⟨k₁ ≫ g₂⟩⟩ ⟶
              ((R₂.equiv c).obj ⟨⟨(Limits.pullback.fst R₂.toBase (yoneda.map g₂)).app c z⟩⟩).snd),
            (b₂.app ⟨c⟩).toFunctor.map u₂ ≫
              ((Cat.Hom.toNatIso (b₂.naturality m.op.toLoc)).app ⟨⟨g₂⟩⟩).hom ≫
              ((X.map m.op.toLoc).toFunctor.mapIso ψ.symm).hom ≫
              (((Cat.Hom.toNatIso (b₁.naturality m.op.toLoc)).app ⟨⟨g₁⟩⟩).symm).hom ≫
              (b₁.app ⟨c⟩).toFunctor.map u₁ ≫
              (b₁.app ⟨c⟩).toFunctor.map v₁ ≫
              ((Cat.Hom.toNatIso (b₁.naturality k₁.op.toLoc)).app ⟨⟨g₁⟩⟩).hom ≫
              ((X.map k₁.op.toLoc).toFunctor.mapIso ψ).hom ≫
              (((Cat.Hom.toNatIso (b₂.naturality k₁.op.toLoc)).app ⟨⟨g₂⟩⟩).symm).hom ≫
              (b₂.app ⟨c⟩).toFunctor.map v₂ = 𝟙 _ := by
          rintro _ rfl u₁ v₁ u₂ v₂
          have h2 : (b₁.app ⟨c⟩).toFunctor.map u₁ ≫ (b₁.app ⟨c⟩).toFunctor.map v₁ = 𝟙 _ := by
            rw [← Functor.map_comp, show u₁ ≫ v₁ = 𝟙 _ from Discrete.hom_eq,
              CategoryTheory.Functor.map_id]
          rw [← Category.assoc ((b₁.app ⟨c⟩).toFunctor.map u₁), h2, Category.id_comp]
          simp only [Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Functor.mapIso_symm,
            Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
            ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← Functor.map_comp, show u₂ ≫ v₂ = 𝟙 _ from Discrete.hom_eq,
            CategoryTheory.Functor.map_id]
        have hst := hstep hsnd_eq e₂.inv.snd
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at hst ⊢
        rw [hst, Category.comp_id]
        exact congrArg (· ≫ _) (congrArg _ Discrete.hom_eq)
      exact Pseudofunctor.ofPresheaf.eq_of_hom ((R₂.equiv c).preimageIso ecomp).hom
    · rw [Category.assoc, hl₁_snd, hl₂_snd, Category.id_comp]
  exact ⟨⟨l₁, l₂, hl₁₂, hl₂₁⟩, hl₁_snd, hl₁_src, hl₁⟩

private lemma hasDimensionAt_le_of_affine_etale_atlas
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X₀)
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀)
    (hU_lft : LocallyOfFiniteType U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (N : ℕ) (hN : topologicalKrullDim U.left ≤ WithBot.some (N : ℕ∞))
    (x : GeometricPoint X₀.X) (m : ℤ) (hm : HasDimensionAt X₀ x m) :
    m ≤ (N : ℤ) := by
  classical
  rw [hasDimensionAt_def] at hm
  obtain ⟨A, hA_lft, u, φ, R, ξ, ⟨hξ⟩, a, b, ha, hb, hsub⟩ := hm
  obtain ⟨π_R, v, hv_pt, hv_dim⟩ := hb
  -- Step 1: Lift `x` to `U.left` over a field extension `Spec L ⟶ Spec x.K`.
  obtain ⟨Rx, πx, hSurjx⟩ := hp_surj.2.2 (Spec (CommRingCat.of x.K)) x.point
  let qx : πx.U ⟶ Spec (CommRingCat.of x.K) := yoneda.preimage (πx.a ≫ Rx.toBase)
  have hqx_surj : Surjective qx := hSurjx
  obtain ⟨y₀, hy₀⟩ := hqx_surj.surj (IsLocalRing.closedPoint x.K)
  let L : Type u := πx.U.residueField y₀
  let _ : Field L := inferInstance
  let y_map : Spec (CommRingCat.of L) ⟶ πx.U := πx.U.fromSpecResidueField y₀
  let fL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of x.K) := y_map ≫ qx
  let uU : Spec (CommRingCat.of L) ⟶ U.left :=
    yoneda.preimage (yoneda.map y_map ≫ πx.a ≫ Rx.toSource)
  have huU_map : yoneda.map uU = yoneda.map y_map ≫ πx.a ≫ Rx.toSource := yoneda.map_preimage _
  have hfL_map : yoneda.map fL = yoneda.map y_map ≫ πx.a ≫ Rx.toBase := by
    rw [Functor.map_comp, yoneda.map_preimage]
  let ξ_y : Rx.space.obj (op (Spec (CommRingCat.of L))) :=
    (yoneda.map y_map ≫ πx.a).app (op (Spec (CommRingCat.of L))) (𝟙 _)
  have hξ_y_src : Rx.toSource.app (op (Spec (CommRingCat.of L))) ξ_y = uU := by
    have h := congrArg (fun f : yoneda.obj (Spec (CommRingCat.of L)) ⟶ yoneda.obj U.left =>
      f.app (op (Spec (CommRingCat.of L))) (𝟙 _)) huU_map
    simpa [ξ_y] using h.symm
  have hξ_y_base : Rx.toBase.app (op (Spec (CommRingCat.of L))) ξ_y = fL := by
    have h := congrArg (fun f : yoneda.obj (Spec (CommRingCat.of L)) ⟶
      yoneda.obj (Spec (CommRingCat.of x.K)) => f.app (op (Spec (CommRingCat.of L))) (𝟙 _)) hfL_map
    simpa [ξ_y] using h.symm
  let ψ : (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨uU⟩⟩ ≅
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨fL⟩⟩ :=
    (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso
      (Pseudofunctor.ofPresheaf.isoMk (hξ_y_src.symm.trans (SpaceRep.toSource_app Rx _ ξ_y))) ≪≫
      ((Rx.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨ξ_y⟩⟩).iso ≪≫
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso
        (Pseudofunctor.ofPresheaf.isoMk ((SpaceRep.toBase_app Rx _ ξ_y).symm.trans hξ_y_base))
  -- Step 2: Build the common étale-smooth scheme `W` over `A.U ×_{X₀} U.left`.
  obtain ⟨R_p, π_p, hEt_p⟩ := hp_et.2.2 A.U A.map
  obtain ⟨R_A, π_A, hSm_A⟩ := A.isSmooth.2.2 U.left p.left
  obtain ⟨eSwap, heSwap_base, heSwap_src⟩ := spaceRep_swap_iso X₀.X.isGroupoid R_A R_p
  let gA : yoneda.obj π_A.U ⟶ R_p.space := π_A.a ≫ eSwap.hom
  let W : Scheme.{u} := π_p.isEtaleAtlas.relativelyRepresentable.pullback gA
  let fWp : W ⟶ π_p.U := yoneda.preimage (π_p.isEtaleAtlas.relativelyRepresentable.fst gA)
  let fWA : W ⟶ π_A.U := π_p.isEtaleAtlas.relativelyRepresentable.snd gA
  have hEt_fWA : Etale fWA := π_p.isEtaleAtlas.etale_snd gA
  have hSurj_fWA : Surjective fWA := π_p.isEtaleAtlas.surjective_snd gA
  have hsqW : IsPullback (yoneda.map fWp) (yoneda.map fWA) π_p.a gA := by
    rw [yoneda.map_preimage]
    exact π_p.isEtaleAtlas.relativelyRepresentable.isPullback gA
  have hEt_fWp : Etale fWp := by
    have hgA_et : EtaleAtlas gA := π_A.isEtaleAtlas.comp_iso eSwap
    let W' := hgA_et.relativelyRepresentable.pullback π_p.a
    let f' : W' ⟶ π_p.U := hgA_et.relativelyRepresentable.snd π_p.a
    have hf'_et : Etale f' := hgA_et.etale_snd π_p.a
    have hsqW' := hgA_et.relativelyRepresentable.isPullback π_p.a
    let isoW : yoneda.obj W ≅ yoneda.obj W' :=
      hsqW.isoPullback ≪≫ (Limits.pullbackSymmetry π_p.a gA) ≪≫ hsqW'.isoPullback.symm
    let isoW_sch : W ≅ W' := yoneda.preimageIso isoW
    have hcomp : isoW_sch.hom ≫ f' = fWp := by
      apply yoneda.map_injective
      dsimp only [isoW_sch]
      rw [Functor.map_comp, yoneda.preimageIso_hom, yoneda.map_preimage]
      dsimp only [isoW, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd,
        Limits.pullbackSymmetry_hom_comp_snd, IsPullback.isoPullback_hom_fst]
    rw [← hcomp]
    infer_instance
  let q_p : π_p.U ⟶ A.U := yoneda.preimage (π_p.a ≫ R_p.toBase)
  let q_A : π_A.U ⟶ U.left := yoneda.preimage (π_A.a ≫ R_A.toBase)
  have hEt_qp : Etale q_p := hEt_p
  have hSm_qA : Smooth q_A := hSm_A
  let w₁ : W ⟶ A.U := fWp ≫ q_p
  let w₂ : W ⟶ U.left := fWA ≫ q_A
  have hEt_w₁ : Etale w₁ := inferInstance
  have hSm_w₂ : Smooth w₂ := inferInstance
  have hLFT_w₂ : LocallyOfFiniteType w₂ := inferInstance
  have hFlat_w₂ : Flat w₂ := inferInstance
  let toRA : yoneda.obj W ⟶ R_A.space := yoneda.map fWA ≫ π_A.a
  have htoRA_eq : toRA ≫ eSwap.hom = yoneda.map fWp ≫ π_p.a := by
    simpa [toRA, gA, Category.assoc] using hsqW.w.symm
  have hw₁_eq : yoneda.map w₁ = toRA ≫ R_A.toSource := by
    have hqp : yoneda.map q_p = π_p.a ≫ R_p.toBase := yoneda.map_preimage _
    dsimp only [w₁]
    rw [Functor.map_comp, hqp, ← Category.assoc, ← htoRA_eq, Category.assoc, heSwap_base]
  have hw₂_eq : yoneda.map w₂ = toRA ≫ R_A.toBase := by
    have hqA : yoneda.map q_A = π_A.a ≫ R_A.toBase := yoneda.map_preimage _
    dsimp only [w₂]
    rw [Functor.map_comp, hqA, ← Category.assoc]
  -- Step 3: Base change `R_A` along `uU` and identify it with `R ×_{Spec x.K} Spec L`!
  obtain ⟨eL, heL_snd, heL_src, heL_spec⟩ := spaceRep_baseChange_iso X₀.X.isGroupoid uU fL ψ R_A R
  let R_AL := Limits.pullback R_A.toBase (yoneda.map uU)
  let R_L := Limits.pullback R.toBase (yoneda.map fL)
  -- `W_fib := pullback w₂ uU` maps to `R_AL` and hence to `R_L`!
  let W_fib : Scheme.{u} := Limits.pullback w₂ uU
  let wf_W : W_fib ⟶ W := Limits.pullback.fst w₂ uU
  let wf_L : W_fib ⟶ Spec (CommRingCat.of L) := Limits.pullback.snd w₂ uU
  have hWf_cond : (yoneda.map wf_W ≫ toRA) ≫ R_A.toBase = yoneda.map wf_L ≫ yoneda.map uU := by
    rw [Category.assoc, ← hw₂_eq, ← Functor.map_comp, ← Functor.map_comp, Limits.pullback.condition]
  let toRAL : yoneda.obj W_fib ⟶ R_AL :=
    Limits.pullback.lift (yoneda.map wf_W ≫ toRA) (yoneda.map wf_L) hWf_cond
  let toRL : yoneda.obj W_fib ⟶ R_L := toRAL ≫ eL.hom
  -- Note `toRAL` is a pullback of `toRA : yoneda.obj W ⟶ R_A.space` along `pullback.fst : R_AL ⟶ R_A.space`!
  have hsq_Wf_RA : IsPullback toRAL (yoneda.map wf_W)
      (Limits.pullback.fst R_A.toBase (yoneda.map uU)) toRA := by
    refine IsPullback.of_right ?_ (by simp [toRAL])
      (IsPullback.of_hasPullback R_A.toBase (yoneda.map uU)).flip
    have hcomp : toRAL ≫ Limits.pullback.snd R_A.toBase (yoneda.map uU) = yoneda.map wf_L :=
      Limits.pullback.lift_snd _ _ _
    rw [hcomp, ← hw₂_eq]
    exact ((IsPullback.of_hasPullback w₂ uU).flip).map yoneda
  -- Step 4: Replace `π_R.U` by `V' := π_R.U ×_R π_sm.U` so `V' ⟶ Spec x.K` is `LocallyOfFiniteType`!
  obtain ⟨R_sm, π_sm, hSm_R⟩ := A.isSmooth.2.2 (Spec (CommRingCat.of x.K)) x.point
  obtain ⟨eSm, heSm_base, _⟩ := spaceRep_unique_iso X₀.X.isGroupoid R R_sm
  let gR : yoneda.obj π_R.U ⟶ R_sm.space := π_R.a ≫ eSm.hom
  let V' : Scheme.{u} := π_sm.isEtaleAtlas.relativelyRepresentable.pullback gR
  let fV'_sm : V' ⟶ π_sm.U := yoneda.preimage (π_sm.isEtaleAtlas.relativelyRepresentable.fst gR)
  let fV'_R : V' ⟶ π_R.U := π_sm.isEtaleAtlas.relativelyRepresentable.snd gR
  have hEt_fV'_R : Etale fV'_R := π_sm.isEtaleAtlas.etale_snd gR
  have hSurj_fV'_R : Surjective fV'_R := π_sm.isEtaleAtlas.surjective_snd gR
  have hsq_V' : IsPullback (yoneda.map fV'_sm) (yoneda.map fV'_R) π_sm.a gR := by
    rw [yoneda.map_preimage]
    exact π_sm.isEtaleAtlas.relativelyRepresentable.isPullback gR
  have hEt_fV'_sm : Etale fV'_sm := by
    have hgR_et : EtaleAtlas gR := π_R.isEtaleAtlas.comp_iso eSm
    let V'' := hgR_et.relativelyRepresentable.pullback π_sm.a
    let f'' : V'' ⟶ π_sm.U := hgR_et.relativelyRepresentable.snd π_sm.a
    have hf''_et : Etale f'' := hgR_et.etale_snd π_sm.a
    have hsqV'' := hgR_et.relativelyRepresentable.isPullback π_sm.a
    let isoV : yoneda.obj V' ≅ yoneda.obj V'' :=
      hsq_V'.isoPullback ≪≫ (Limits.pullbackSymmetry π_sm.a gR) ≪≫ hsqV''.isoPullback.symm
    let isoV_sch : V' ≅ V'' := yoneda.preimageIso isoV
    have hcomp : isoV_sch.hom ≫ f'' = fV'_sm := by
      apply yoneda.map_injective
      dsimp only [isoV_sch]
      rw [Functor.map_comp, yoneda.preimageIso_hom, yoneda.map_preimage]
      dsimp only [isoV, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd,
        Limits.pullbackSymmetry_hom_comp_snd, IsPullback.isoPullback_hom_fst]
    rw [← hcomp]
    infer_instance
  let q_sm : π_sm.U ⟶ Spec (CommRingCat.of x.K) := yoneda.preimage (π_sm.a ≫ R_sm.toBase)
  have hSm_qsm : Smooth q_sm := hSm_R
  let q_V' : V' ⟶ Spec (CommRingCat.of x.K) := fV'_sm ≫ q_sm
  have hLFT_qV' : LocallyOfFiniteType q_V' := inferInstance
  let toR_V' : yoneda.obj V' ⟶ R.space := yoneda.map fV'_R ≫ π_R.a
  have hqV'_eq : yoneda.map q_V' = toR_V' ≫ R.toBase := by
    have hqsm : yoneda.map q_sm = π_sm.a ≫ R_sm.toBase := yoneda.map_preimage _
    dsimp only [q_V']
    rw [Functor.map_comp, hqsm]
    calc yoneda.map fV'_sm ≫ π_sm.a ≫ R_sm.toBase
        = (yoneda.map fV'_sm ≫ π_sm.a) ≫ R_sm.toBase := by simp only [Category.assoc]
      _ = (yoneda.map fV'_R ≫ gR) ≫ R_sm.toBase := by rw [hsq_V'.w]
      _ = yoneda.map fV'_R ≫ π_R.a ≫ (eSm.hom ≫ R_sm.toBase) := by simp only [gR, Category.assoc]
      _ = toR_V' ≫ R.toBase := by rw [heSm_base]; simp only [toR_V', Category.assoc]
  -- Pick `v' ∈ V'` over `v ∈ π_R.U`.
  obtain ⟨v', hv'⟩ := hSurj_fV'_R.surj v
  have hv'_dim : Stacks.topologicalKrullDimAt V' v' = ((b : ℕ∞) : WithBot ℕ∞) := by
    rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale fV'_R v', hv']
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at hv_dim
    rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt _]
    exact hv_dim
  -- Pull `V'` back along `fL : Spec L ⟶ Spec x.K`: `V'_L := pullback q_V' fL`.
  let V'_L : Scheme.{u} := Limits.pullback q_V' fL
  let vl_V' : V'_L ⟶ V' := Limits.pullback.fst q_V' fL
  let vl_L : V'_L ⟶ Spec (CommRingCat.of L) := Limits.pullback.snd q_V' fL
  have hVL_cond : (yoneda.map vl_V' ≫ toR_V') ≫ R.toBase = yoneda.map vl_L ≫ yoneda.map fL := by
    rw [Category.assoc, ← hqV'_eq, ← Functor.map_comp, ← Functor.map_comp, Limits.pullback.condition]
  let toRL_V' : yoneda.obj V'_L ⟶ R_L :=
    Limits.pullback.lift (yoneda.map vl_V' ≫ toR_V') (yoneda.map vl_L) hVL_cond
  -- Step 5: Pull back `toR_V'` along `toR_Wf` in two steps (no `EtaleAtlas.comp_left` needed)!
  let toR_Wf : yoneda.obj W_fib ⟶ R.space := toRL ≫ Limits.pullback.fst R.toBase (yoneda.map fL)
  let Z₁ : Scheme.{u} := π_R.isEtaleAtlas.relativelyRepresentable.pullback toR_Wf
  let z₁_πR : Z₁ ⟶ π_R.U := yoneda.preimage (π_R.isEtaleAtlas.relativelyRepresentable.fst toR_Wf)
  let z₁_Wf : Z₁ ⟶ W_fib := π_R.isEtaleAtlas.relativelyRepresentable.snd toR_Wf
  have hEt_z₁Wf : Etale z₁_Wf := π_R.isEtaleAtlas.etale_snd toR_Wf
  have hsq_Z₁ : IsPullback (yoneda.map z₁_πR) (yoneda.map z₁_Wf) π_R.a toR_Wf := by
    rw [yoneda.map_preimage]
    exact π_R.isEtaleAtlas.relativelyRepresentable.isPullback toR_Wf
  let Z : Scheme.{u} := Limits.pullback fV'_R z₁_πR
  let z_V' : Z ⟶ V' := Limits.pullback.fst fV'_R z₁_πR
  let z_Z₁ : Z ⟶ Z₁ := Limits.pullback.snd fV'_R z₁_πR
  have hEt_zZ₁ : Etale z_Z₁ := inferInstance
  let z_Wf : Z ⟶ W_fib := z_Z₁ ≫ z₁_Wf
  have hEt_zWf : Etale z_Wf := inferInstance
  have hsq_Z_R : IsPullback (yoneda.map z_V') (yoneda.map z_Wf) toR_V' toR_Wf := by
    have h1 : IsPullback (yoneda.map z_V') (yoneda.map z_Z₁) (yoneda.map fV'_R) (yoneda.map z₁_πR) :=
      (IsPullback.of_hasPullback fV'_R z₁_πR).map yoneda
    simpa only [toR_V', z_Wf, Functor.map_comp] using h1.paste_vert hsq_Z₁
  -- Lift `Z ⟶ V'_L` using `z_V'` and `z_Wf ≫ wf_L`!
  have hz_VL_cond : z_V' ≫ q_V' = (z_Wf ≫ wf_L) ≫ fL := by
    apply yoneda.map_injective
    calc yoneda.map (z_V' ≫ q_V')
        = (yoneda.map z_V' ≫ toR_V') ≫ R.toBase := by
          rw [Functor.map_comp, hqV'_eq, ← Category.assoc]
      _ = (yoneda.map z_Wf ≫ toR_Wf) ≫ R.toBase := by rw [hsq_Z_R.w]
      _ = yoneda.map z_Wf ≫ toRL ≫ Limits.pullback.snd R.toBase (yoneda.map fL) ≫ yoneda.map fL := by
          simp only [toR_Wf, Category.assoc, Limits.pullback.condition]
      _ = yoneda.map z_Wf ≫ (toRAL ≫ Limits.pullback.snd R_A.toBase (yoneda.map uU)) ≫ yoneda.map fL := by
          dsimp only [toRL]
          rw [Category.assoc, Category.assoc, ← Category.assoc eL.hom, heL_snd, ← Category.assoc]
      _ = yoneda.map ((z_Wf ≫ wf_L) ≫ fL) := by
          simp only [toRAL, Limits.pullback.lift_snd, Functor.map_comp, Category.assoc]
  let z_VL : Z ⟶ V'_L := Limits.pullback.lift z_V' (z_Wf ≫ wf_L) hz_VL_cond
  have hz_VL_et : Etale z_VL := by
    -- Show `IsPullback (yoneda.map (z_Wf ≫ wf_W)) (yoneda.map z_VL) toRA k`!
    have hsq_VL_R : IsPullback toRL_V' (yoneda.map vl_V')
        (Limits.pullback.fst R.toBase (yoneda.map fL)) toR_V' := by
      refine IsPullback.of_right ?_ (by simp [toRL_V'])
        (IsPullback.of_hasPullback R.toBase (yoneda.map fL)).flip
      have hcomp : toRL_V' ≫ Limits.pullback.snd R.toBase (yoneda.map fL) = yoneda.map vl_L :=
        Limits.pullback.lift_snd _ _ _
      rw [hcomp, ← hqV'_eq]
      exact ((IsPullback.of_hasPullback q_V' fL).flip).map yoneda
    have hsq_Z_RL : IsPullback (yoneda.map z_VL) (yoneda.map z_Wf) toRL_V' toRL := by
      refine IsPullback.of_right ?_ ?_ hsq_VL_R.flip
      · have h1 : yoneda.map z_VL ≫ yoneda.map vl_V' = yoneda.map z_V' := by
          rw [← Functor.map_comp, Limits.pullback.lift_fst]
        simpa only [h1, toR_Wf] using hsq_Z_R
      · apply Limits.pullback.hom_ext
        · simp only [Category.assoc, toRL_V', Limits.pullback.lift_fst, ← Functor.map_comp_assoc,
            z_VL, vl_V', Limits.pullback.lift_fst]; exact hsq_Z_R.w
        · simp only [Category.assoc, toRL_V', Limits.pullback.lift_snd, z_VL, vl_L,
            toRL, heL_snd, toRAL]
          rw [← Functor.map_comp, Limits.pullback.lift_snd, Functor.map_comp]
    have hsq_Z_RAL : IsPullback (yoneda.map z_VL) (yoneda.map z_Wf) (toRL_V' ≫ eL.inv) toRAL := by
      refine IsPullback.of_iso hsq_Z_RL (Iso.refl _) (Iso.refl _) (Iso.refl _) eL.symm
        (by simp) (by simp) (by simp) (by simp [toRL])
    have hsq_Z_RA : IsPullback (yoneda.map z_VL) (yoneda.map (z_Wf ≫ wf_W))
        (toRL_V' ≫ eL.inv ≫ Limits.pullback.fst R_A.toBase (yoneda.map uU)) toRA := by
      simpa only [Functor.map_comp, Category.assoc] using hsq_Z_RAL.paste_vert hsq_Wf_RA
    -- Compare `Z ⟶ V'_L` with the 2-step pullback of `toRA = yoneda.map fWA ≫ π_A.a` along `k`!
    let k : yoneda.obj V'_L ⟶ R_A.space :=
      toRL_V' ≫ eL.inv ≫ Limits.pullback.fst R_A.toBase (yoneda.map uU)
    let M₁ : Scheme.{u} := π_A.isEtaleAtlas.relativelyRepresentable.pullback k
    let m₁_πA : M₁ ⟶ π_A.U := yoneda.preimage (π_A.isEtaleAtlas.relativelyRepresentable.fst k)
    let m₁_VL : M₁ ⟶ V'_L := π_A.isEtaleAtlas.relativelyRepresentable.snd k
    have hEt_m₁ : Etale m₁_VL := π_A.isEtaleAtlas.etale_snd k
    have hsq_M₁ : IsPullback (yoneda.map m₁_πA) (yoneda.map m₁_VL) π_A.a k := by
      rw [yoneda.map_preimage]
      exact π_A.isEtaleAtlas.relativelyRepresentable.isPullback k
    let M₂ : Scheme.{u} := Limits.pullback fWA m₁_πA
    let m₂_W : M₂ ⟶ W := Limits.pullback.fst fWA m₁_πA
    let m₂_M₁ : M₂ ⟶ M₁ := Limits.pullback.snd fWA m₁_πA
    have hEt_m₂ : Etale m₂_M₁ := inferInstance
    have hsq_M₂ : IsPullback (yoneda.map m₂_W) (yoneda.map (m₂_M₁ ≫ m₁_VL)) toRA k := by
      have h1 : IsPullback (yoneda.map m₂_W) (yoneda.map m₂_M₁) (yoneda.map fWA) (yoneda.map m₁_πA) :=
        (IsPullback.of_hasPullback fWA m₁_πA).map yoneda
      simpa only [toRA, Functor.map_comp] using h1.paste_vert hsq_M₁
    let isoZM : yoneda.obj Z ≅ yoneda.obj M₂ :=
      hsq_Z_RA.flip.isoPullback ≪≫ hsq_M₂.isoPullback.symm
    let isoZM_sch : Z ≅ M₂ := yoneda.preimageIso isoZM
    have hcomp : isoZM_sch.hom ≫ (m₂_M₁ ≫ m₁_VL) = z_VL := by
      apply yoneda.map_injective
      dsimp only [isoZM_sch]
      rw [Functor.map_comp, yoneda.preimageIso_hom, yoneda.map_preimage]
      dsimp only [isoZM, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]
    rw [← hcomp]
    infer_instance
  -- Step 6: Build a point `wf₀ ∈ W_fib` over `w` and a point `z ∈ Z` over `(wf₀, v')`!
  let uL : Spec (CommRingCat.of L) ⟶ A.U := fL ≫ u
  have _ := X₀.X.isGroupoid (Spec (CommRingCat.of L))
  let φL : (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨uL⟩⟩ ≅
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨fL⟩⟩ := by
    have huL : ((schemeStack A.U).toSchPseudofunctor.map fL.op.toLoc).toFunctor.obj ⟨⟨u⟩⟩ = ⟨⟨uL⟩⟩ := rfl
    have hfL' : ((schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor.map fL.op.toLoc).toFunctor.obj
        ⟨⟨𝟙 _⟩⟩ = ⟨⟨fL⟩⟩ := by
      apply ULift.ext; apply Discrete.ext; exact Category.comp_id fL
    exact (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso (eqToIso huL.symm) ≪≫
      (Cat.Hom.toNatIso (A.map.naturality fL.op.toLoc)).app ⟨⟨u⟩⟩ ≪≫
      (X₀.X.toSchPseudofunctor.map fL.op.toLoc).toFunctor.mapIso φ ≪≫
      ((Cat.Hom.toNatIso (x.point.naturality fL.op.toLoc)).app ⟨⟨𝟙 _⟩⟩).symm ≪≫
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso (eqToIso hfL')
  have _ := R_A.isEquivalence (op (Spec (CommRingCat.of L)))
  let cL : Limits.CategoricalPullback (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor
      (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor :=
    ⟨⟨⟨uL⟩⟩, ⟨⟨uU⟩⟩, φL ≪≫ ψ.symm⟩
  let ζ₀ := (R_A.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.inverse.obj cL
  let ζ : R_A.space.obj (op (Spec (CommRingCat.of L))) :=
    Pseudofunctor.ofPresheaf.objEquiv _ ζ₀
  let ζ_hom : yoneda.obj (Spec (CommRingCat.of L)) ⟶ R_A.space := yonedaEquiv.symm ζ
  have hζ_counit := (R_A.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.counitIso.app cL
  have hζ_base : ζ_hom ≫ R_A.toBase = yoneda.map uU := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change R_A.toBase.app _ ζ = yonedaEquiv (yoneda.map uU)
    rw [SpaceRep.toBase_app]
    exact (Pseudofunctor.ofPresheaf.eq_of_hom hζ_counit.hom.snd).trans (Category.id_comp _).symm
  have hζ_src : ζ_hom ≫ R_A.toSource = yoneda.map uL := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change R_A.toSource.app _ ζ = yonedaEquiv (yoneda.map uL)
    rw [SpaceRep.toSource_app]
    exact (Pseudofunctor.ofPresheaf.eq_of_hom hζ_counit.hom.fst).trans (Category.id_comp _).symm
  -- Lift `ζ_hom` to `W`: pull back `π_A.a` along `ζ_hom`, then `fWA`!
  let P_L := π_A.isEtaleAtlas.relativelyRepresentable.pullback ζ_hom
  let fPL_A : P_L ⟶ π_A.U := yoneda.preimage (π_A.isEtaleAtlas.relativelyRepresentable.fst ζ_hom)
  let fPL_L : P_L ⟶ Spec (CommRingCat.of L) := π_A.isEtaleAtlas.relativelyRepresentable.snd ζ_hom
  have hSurj_PL : Surjective fPL_L := π_A.isEtaleAtlas.surjective_snd ζ_hom
  have hsq_PL : yoneda.map fPL_A ≫ π_A.a = yoneda.map fPL_L ≫ ζ_hom := by
    rw [yoneda.map_preimage]
    exact (π_A.isEtaleAtlas.relativelyRepresentable.isPullback ζ_hom).w
  let Q_L : Scheme.{u} := Limits.pullback fWA fPL_A
  let fQL_W : Q_L ⟶ W := Limits.pullback.fst fWA fPL_A
  let fQL_PL : Q_L ⟶ P_L := Limits.pullback.snd fWA fPL_A
  have hSurj_QL : Surjective fQL_PL := inferInstance
  have hQL_toRA : yoneda.map fQL_W ≫ toRA = yoneda.map (fQL_PL ≫ fPL_L) ≫ ζ_hom := by
    calc yoneda.map fQL_W ≫ yoneda.map fWA ≫ π_A.a
        = yoneda.map (fQL_W ≫ fWA) ≫ π_A.a := by rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map (fQL_PL ≫ fPL_A) ≫ π_A.a := by rw [Limits.pullback.condition]
      _ = yoneda.map fQL_PL ≫ (yoneda.map fPL_A ≫ π_A.a) := by rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map (fQL_PL ≫ fPL_L) ≫ ζ_hom := by rw [hsq_PL, Functor.map_comp, Category.assoc]
  have hQL_w₁ : fQL_W ≫ w₁ = (fQL_PL ≫ fPL_L) ≫ uL := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hw₁_eq, ← Category.assoc, hQL_toRA, Category.assoc, hζ_src,
      ← Functor.map_comp]
  have hQL_w₂ : fQL_W ≫ w₂ = (fQL_PL ≫ fPL_L) ≫ uU := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hw₂_eq, ← Category.assoc, hQL_toRA, Category.assoc, hζ_base,
      ← Functor.map_comp]
  let toWf : Q_L ⟶ W_fib := Limits.pullback.lift fQL_W (fQL_PL ≫ fPL_L) hQL_w₂
  -- Check that `yoneda.map toWf ≫ toR_Wf = yoneda.map (fQL_PL ≫ fPL_L ≫ fL) ≫ yonedaEquiv.symm ξ`!
  let ξ_hom : yoneda.obj (Spec (CommRingCat.of x.K)) ⟶ R.space := yonedaEquiv.symm ξ
  have htoWf_toR : yoneda.map toWf ≫ toR_Wf = yoneda.map (fQL_PL ≫ fPL_L ≫ fL) ≫ ξ_hom := by
    let ζ_AL : yoneda.obj (Spec (CommRingCat.of L)) ⟶ R_AL :=
      Limits.pullback.lift ζ_hom (𝟙 _) (by rw [hζ_base, Category.id_comp])
    have htoWf_AL : yoneda.map toWf ≫ toRAL = yoneda.map (fQL_PL ≫ fPL_L) ≫ ζ_AL := by
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, toRAL, Limits.pullback.lift_fst, ← Functor.map_comp_assoc,
          toWf, wf_W, Limits.pullback.lift_fst, hQL_toRA, ζ_AL]
      · simp only [Category.assoc, toRAL, Limits.pullback.lift_snd, ← Functor.map_comp,
          toWf, wf_L, Limits.pullback.lift_snd, ζ_AL, Category.comp_id]
    have hζ_toR : ζ_AL ≫ eL.hom ≫ Limits.pullback.fst R.toBase (yoneda.map fL) =
        yoneda.map fL ≫ ξ_hom := by
      apply yonedaEquiv.injective
      have _ := R.isEquivalence (op (Spec (CommRingCat.of L)))
      -- Compare both sides under `R.equiv (op (Spec L))`!
      let lhs := yonedaEquiv (ζ_AL ≫ eL.hom ≫ Limits.pullback.fst R.toBase (yoneda.map fL))
      let rhs := yonedaEquiv (yoneda.map fL ≫ ξ_hom)
      have hlhs : lhs = (Limits.pullback.fst R.toBase (yoneda.map fL)).app (op (Spec (CommRingCat.of L)))
          (eL.hom.app (op (Spec (CommRingCat.of L))) (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _))) := rfl
      have hrhs : rhs = R.space.map fL.op ξ := by
        change (yoneda.map fL ≫ ξ_hom).app (op (Spec (CommRingCat.of L))) (𝟙 _) = _
        rw [NatTrans.comp_app, types_comp_apply]
        have h1 : (yoneda.map fL).app (op (Spec (CommRingCat.of L))) (𝟙 _) = fL := Category.id_comp fL
        rw [h1]
        change ξ_hom.app (op (Spec (CommRingCat.of L))) fL = _
        have h2 := NatTrans.naturality_apply ξ_hom fL.op (𝟙 (Spec (CommRingCat.of x.K)))
        simpa [ξ_hom, yonedaEquiv] using h2.symm
      obtain ⟨e_lhs⟩ := heL_spec (op (Spec (CommRingCat.of L)))
        (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _))
      have h_fst_ζ : (Limits.pullback.fst R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L)))
          (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _)) = ζ := by
        change (ζ_AL ≫ Limits.pullback.fst R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L))) (𝟙 _) = ζ
        rw [Limits.pullback.lift_fst]
        exact yonedaEquiv.apply_symm_apply ζ
      have h_snd_ζ : (Limits.pullback.snd R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L)))
          (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _)) = 𝟙 (Spec (CommRingCat.of L)) := by
        change (ζ_AL ≫ Limits.pullback.snd R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L))) (𝟙 _) = _
        rw [Limits.pullback.lift_snd]
        rfl
      -- Build iso `(R.equiv _).obj ⟨⟨lhs⟩⟩ ≅ (R.equiv _).obj ⟨⟨rhs⟩⟩`!
      have e_rhs : (R.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨rhs⟩⟩ ≅
          ⟨⟨⟨uL⟩⟩, ⟨⟨fL⟩⟩, φL⟩ := by
        rw [hrhs]
        refine (R.naturality fL.op).app ⟨⟨ξ⟩⟩ ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map x.point fL.op).mapIso hξ ≪≫ ?_
        refine Limits.CategoricalPullback.mkIso
          (Pseudofunctor.ofPresheaf.isoMk rfl)
          (Pseudofunctor.ofPresheaf.isoMk (Category.comp_id fL)) ?_
        dsimp only [TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso, φL, Iso.trans_hom,
          Iso.symm_hom, Functor.mapIso_hom]
        have hA_id : (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.isoMk (M := (⟨⟨uL⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj
              ⟨op (Spec (CommRingCat.of L))⟩)) (N := ⟨⟨uL⟩⟩) rfl).hom = 𝟙 _ := by
          rw [show (Pseudofunctor.ofPresheaf.isoMk (M := (⟨⟨uL⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj
              ⟨op (Spec (CommRingCat.of L))⟩)) (N := ⟨⟨uL⟩⟩) rfl).hom = 𝟙 _ from Discrete.hom_eq,
            CategoryTheory.Functor.map_id]
        have hx_eq : (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.isoMk (Category.comp_id fL)).hom =
            (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map (eqToIso
              (congrArg (fun k : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of x.K) =>
                (⟨⟨k⟩⟩ : (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor.obj
                  ⟨op (Spec (CommRingCat.of L))⟩)) (Category.comp_id fL))).hom :=
          congrArg _ Discrete.hom_eq
        erw [hA_id, Category.id_comp]
        refine (Category.id_comp _).trans ?_
        refine (congrArg (_ ≫ _ ≫ _ ≫ ·) hx_eq.symm).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      have e_lhs' : (R.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨lhs⟩⟩ ≅
          ⟨⟨⟨uL⟩⟩, ⟨⟨fL⟩⟩, φL⟩ := by
        rw [hlhs]
        refine e_lhs ≪≫ Limits.CategoricalPullback.mkIso
          (Pseudofunctor.ofPresheaf.isoMk (by
            change R_A.toSource.app (op (Spec (CommRingCat.of L)))
              ((Limits.pullback.fst R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L)))
                (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _))) = uL
            rw [h_fst_ζ]
            have h := congrArg (fun f : yoneda.obj (Spec (CommRingCat.of L)) ⟶ yoneda.obj A.U =>
              f.app (op (Spec (CommRingCat.of L))) (𝟙 _)) hζ_src
            simpa [ζ_hom, yonedaEquiv] using h))
          (Pseudofunctor.ofPresheaf.isoMk (by
            change ((Limits.pullback.snd R_A.toBase (yoneda.map uU)).app (op (Spec (CommRingCat.of L)))
              (ζ_AL.app (op (Spec (CommRingCat.of L))) (𝟙 _))) ≫ fL = fL
            rw [h_snd_ζ, Category.id_comp])) ?_
        -- Simplify using `h_fst_ζ`, `h_snd_ζ`, `hζ_counit`, and `ψ ≪≫ ψ.symm = id`!
        have _ := X₀.X.isGroupoid (Spec (CommRingCat.of L))
        have hstepL : ∀ {r₁ : R_A.space.obj (op (Spec (CommRingCat.of L)))}
            {m₁ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L)}
            (hr₁ : r₁ = ζ) (hm₁ : m₁ = 𝟙 (Spec (CommRingCat.of L)))
            (ua : ((R_A.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨r₁⟩⟩).fst ⟶ ⟨⟨uL⟩⟩)
            (up : ((R_A.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨r₁⟩⟩).snd ⟶ ⟨⟨m₁ ≫ uU⟩⟩)
            (ux : (⟨⟨m₁ ≫ fL⟩⟩ : (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor.obj
              ⟨op (Spec (CommRingCat.of L))⟩) ⟶ ⟨⟨fL⟩⟩),
            (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map ua ≫ φL.hom =
              (((R_A.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨r₁⟩⟩).iso ≪≫
                (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso (asIso up) ≪≫
                (Cat.Hom.toNatIso (p.left.naturality m₁.op.toLoc)).app ⟨⟨uU⟩⟩ ≪≫
                (X₀.X.toSchPseudofunctor.map m₁.op.toLoc).toFunctor.mapIso ψ ≪≫
                ((Cat.Hom.toNatIso (x.point.naturality m₁.op.toLoc)).app ⟨⟨fL⟩⟩).symm).hom ≫
              (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map ux := by
          rintro _ _ rfl rfl ua up ux
          have hψ_id : ((Cat.Hom.toNatIso (p.left.naturality (𝟙 (Spec (CommRingCat.of L))).op.toLoc)).app ⟨⟨uU⟩⟩).hom ≫
              (X₀.X.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of L))).op.toLoc).toFunctor.map ψ.hom ≫
              ((Cat.Hom.toNatIso (x.point.naturality (𝟙 (Spec (CommRingCat.of L))).op.toLoc)).app ⟨⟨fL⟩⟩).inv =
              (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
                (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp uU)).hom ≫
              ψ.hom ≫
              (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
                (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp fL).symm).hom := by
            have h1 := Pseudofunctor.StrongTrans.naturality_id_hom_app p.left ⟨op (Spec (CommRingCat.of L))⟩ ⟨⟨uU⟩⟩
            have h2 := Pseudofunctor.StrongTrans.naturality_id_inv_app x.point ⟨op (Spec (CommRingCat.of L))⟩ ⟨⟨fL⟩⟩
            have h3 := ((X₀.X.toSchPseudofunctor.mapId ⟨op (Spec (CommRingCat.of L))⟩).hom.toNatTrans).naturality ψ.hom
            change (p.left.naturality (𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of L)))))).hom.toNatTrans.app ⟨⟨uU⟩⟩ ≫
                (X₀.X.toSchPseudofunctor.map (𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of L)))))).toFunctor.map ψ.hom ≫
                (x.point.naturality (𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of L)))))).inv.toNatTrans.app ⟨⟨fL⟩⟩ = _
            rw [h1, h2]
            simp only [Category.assoc]
            have h4 : ∀ {Z} (r : (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨fL⟩⟩ ⟶ Z),
                (X₀.X.toSchPseudofunctor.mapId ⟨op (Spec (CommRingCat.of L))⟩).inv.toNatTrans.app _ ≫
                (X₀.X.toSchPseudofunctor.map (𝟙 _)).toFunctor.map ψ.hom ≫
                (X₀.X.toSchPseudofunctor.mapId ⟨op (Spec (CommRingCat.of L))⟩).hom.toNatTrans.app _ ≫ r =
                ψ.hom ≫ r := by
              intro Z r
              rw [← Category.assoc ((X₀.X.toSchPseudofunctor.map (𝟙 _)).toFunctor.map ψ.hom), h3]
              simp [Category.assoc]
            refine (congrArg ((p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map _ ≫ ·) (h4 _)).trans ?_
            exact congrArg₂ (· ≫ ·) (congrArg _ Discrete.hom_eq)
              (congrArg (ψ.hom ≫ ·) (congrArg _ Discrete.hom_eq))
          dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [hψ_id]
          have hw := hζ_counit.hom.w
          dsimp only [cL, Iso.trans_hom, Iso.symm_hom, Functor.id_obj] at hw
          have hw' : ((R_A.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨ζ⟩⟩).iso.hom =
              (A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map hζ_counit.hom.fst ≫
                φL.hom ≫ ψ.inv ≫
                (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map hζ_counit.inv.snd := by
            have h := congrArg (· ≫ (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map hζ_counit.inv.snd) hw
            have hsnd : hζ_counit.hom.snd ≫ hζ_counit.inv.snd = 𝟙 _ :=
              congrArg Limits.CategoricalPullback.Hom.snd hζ_counit.hom_inv_id
            simp only [Category.assoc, ← Functor.map_comp, hsnd] at h
            rw [(p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map_id, Category.comp_id] at h
            exact h.symm
          rw [hw']
          simp only [Category.assoc, asIso_hom, Functor.id_obj]
          have hp_id : ((Over.Hom.left p).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
              (𝟙 ((𝟭 _).obj cL).snd) = 𝟙 _ :=
            ((Over.Hom.left p).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map_id _
          rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
            show (hζ_counit.inv.snd ≫ up) ≫ (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp uU)).hom = 𝟙 _ from
              Discrete.hom_eq,
            hp_id]
          have hmid : φL.hom ≫ ψ.inv ≫
              𝟙 (((Over.Hom.left p).app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ((𝟭 _).obj cL).snd) ≫
              ψ.hom ≫
              (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
                (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp fL).symm).hom ≫
              (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map ux = φL.hom := by
            have hx1 : (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map
                (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp fL).symm).hom ≫
                (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map ux = 𝟙 _ := by
              rw [← Functor.map_comp,
                show (Pseudofunctor.ofPresheaf.isoMk (Category.id_comp fL).symm).hom ≫ ux = 𝟙 _ from
                  Discrete.hom_eq,
                (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map_id]
            exact (congrArg (φL.hom ≫ ·) ((congrArg (ψ.inv ≫ ·)
              ((Category.id_comp _).trans ((congrArg (ψ.hom ≫ ·) hx1).trans (Category.comp_id _)))).trans
                ψ.inv_hom_id)).trans (Category.comp_id _)
          exact (congrArg (· ≫ φL.hom) (congrArg _ Discrete.hom_eq)).trans
            (congrArg ((A.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.map hζ_counit.hom.fst ≫ ·)
              hmid.symm)
        exact hstepL h_fst_ζ h_snd_ζ _ _ _
      exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv (op (Spec (CommRingCat.of L)))).preimageIso
        (e_lhs' ≪≫ e_rhs.symm)).hom
    calc yoneda.map toWf ≫ toRL ≫ Limits.pullback.fst R.toBase (yoneda.map fL)
        = (yoneda.map toWf ≫ toRAL) ≫ eL.hom ≫ Limits.pullback.fst R.toBase (yoneda.map fL) := by
          simp only [toRL, Category.assoc]
      _ = yoneda.map (fQL_PL ≫ fPL_L) ≫ (ζ_AL ≫ eL.hom ≫ Limits.pullback.fst R.toBase (yoneda.map fL)) := by
          rw [htoWf_AL, Category.assoc]
      _ = yoneda.map (fQL_PL ≫ fPL_L ≫ fL) ≫ ξ_hom := by
          rw [hζ_toR]; simp only [Functor.map_comp, Category.assoc]
  -- Pick `q₀ ∈ Q_L` over the unique point of `Spec L`, set `w := fQL_W q₀` and `wf₀ := toWf q₀`.
  have ⟨hSubL, ⟨l₀⟩⟩ := isSpecOfField_subsingleton
    (IsSpecOfField.ofSpec (πx.U.residueField y₀) (Field.toIsField (πx.U.residueField y₀)))
  have _ : Subsingleton (Spec (CommRingCat.of L)) := hSubL
  obtain ⟨pl₀, hpl₀⟩ := hSurj_PL.surj l₀
  obtain ⟨q₀, hq₀⟩ := hSurj_QL.surj pl₀
  let w : W := fQL_W q₀
  let wf₀ : W_fib := toWf q₀
  have hwf₀_W : wf_W wf₀ = w := by
    change (toWf ≫ wf_W) q₀ = fQL_W q₀
    rw [Limits.pullback.lift_fst]
  have hw₁_pt : w₁ w = u (IsLocalRing.closedPoint x.K) := by
    change (fQL_W ≫ w₁) q₀ = u (IsLocalRing.closedPoint x.K)
    rw [hQL_w₁]
    change u (fL ((fQL_PL ≫ fPL_L) q₀)) = u (IsLocalRing.closedPoint x.K)
    congr 1; exact Subsingleton.elim _ _
  -- Build a common field point mapping into `Z` hitting `(v', wf₀)`!
  have hv'_pt : Points.map toR_V' (schemePoint V' v') =
      Points.mk ⟨Spec (CommRingCat.of x.K),
        IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩ := by
    have h1 : Points.map (yoneda.map fV'_R) (schemePoint V' v') = schemePoint π_R.U v := by
      rw [← hv']
      exact schemePoint_map fV'_R v'
    rw [show toR_V' = yoneda.map fV'_R ≫ π_R.a from rfl, pointsMap_comp, h1, hv_pt]
  rw [schemePoint_eq, Points.map_mk] at hv'_pt
  obtain ⟨M, hM, iM, jM, hMJ⟩ := points_mk_eq_iff.mp hv'_pt
  let mV' : M ⟶ V' := iM ≫ V'.fromSpecResidueField v'
  have hmV'_eq : yoneda.map mV' ≫ toR_V' = yoneda.map jM ≫ ξ_hom := by
    apply yonedaEquiv.injective
    have h1 : yonedaEquiv (yoneda.map mV' ≫ toR_V') =
        R.space.map iM.op (toR_V'.app (op (Spec (V'.residueField v'))) (V'.fromSpecResidueField v')) := by
      change toR_V'.app (op M) (𝟙 M ≫ iM ≫ V'.fromSpecResidueField v') = _
      rw [Category.id_comp]
      have hn := NatTrans.naturality_apply toR_V' iM.op (V'.fromSpecResidueField v')
      simpa using hn
    have h2 : yonedaEquiv (yoneda.map jM ≫ ξ_hom) = R.space.map jM.op ξ := by
      change ξ_hom.app (op M) (𝟙 M ≫ jM) = _
      rw [Category.id_comp]
      have hn := NatTrans.naturality_apply ξ_hom jM.op (𝟙 (Spec (CommRingCat.of x.K)))
      simpa [ξ_hom, yonedaEquiv] using hn.symm
    rw [h1, h2]
    exact hMJ
  let qK : Spec (Q_L.residueField q₀) ⟶ Spec (CommRingCat.of x.K) :=
    Q_L.fromSpecResidueField q₀ ≫ fQL_PL ≫ fPL_L ≫ fL
  let S_pt : Scheme.{u} := Limits.pullback qK jM
  have ⟨_, ⟨m₀⟩⟩ := isSpecOfField_subsingleton hM
  obtain ⟨s₀, hs₀_1, hs₀_2⟩ := Scheme.Pullback.exists_preimage_pullback (f := qK) (g := jM)
    (IsLocalRing.closedPoint (Q_L.residueField q₀)) m₀ (Subsingleton.elim _ _)
  let s_Wf : S_pt ⟶ W_fib := Limits.pullback.fst qK jM ≫ Q_L.fromSpecResidueField q₀ ≫ toWf
  let s_V' : S_pt ⟶ V' := Limits.pullback.snd qK jM ≫ mV'
  have hs_eq : yoneda.map s_V' ≫ toR_V' = yoneda.map s_Wf ≫ toR_Wf := by
    calc yoneda.map s_V' ≫ toR_V'
        = yoneda.map (Limits.pullback.snd qK jM) ≫ (yoneda.map mV' ≫ toR_V') := by
          simp only [s_V', Functor.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.snd qK jM ≫ jM) ≫ ξ_hom := by
          rw [hmV'_eq, Functor.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.fst qK jM ≫ qK) ≫ ξ_hom := by
          rw [Limits.pullback.condition]
      _ = yoneda.map (Limits.pullback.fst qK jM ≫ Q_L.fromSpecResidueField q₀) ≫
            (yoneda.map (fQL_PL ≫ fPL_L ≫ fL) ≫ ξ_hom) := by
          simp only [qK, Functor.map_comp, Category.assoc]
      _ = yoneda.map s_Wf ≫ toR_Wf := by
          rw [← htoWf_toR]; simp only [s_Wf, Functor.map_comp, Category.assoc]
  let s_Z : S_pt ⟶ Z := yoneda.preimage (hsq_Z_R.lift (yoneda.map s_V') (yoneda.map s_Wf) hs_eq)
  have hs_Z_V' : s_Z ≫ z_V' = s_V' := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage]
    exact hsq_Z_R.lift_fst _ _ _
  have hs_Z_Wf : s_Z ≫ z_Wf = s_Wf := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage]
    exact hsq_Z_R.lift_snd _ _ _
  let z : Z := s_Z s₀
  have hz_Wf_pt : z_Wf z = wf₀ := by
    change (s_Z ≫ z_Wf) s₀ = toWf q₀
    rw [hs_Z_Wf]
    change toWf (Q_L.fromSpecResidueField q₀ (Limits.pullback.fst qK jM s₀)) = toWf q₀
    rw [hs₀_1, Scheme.fromSpecResidueField_apply]
  have hz_V'_pt : z_V' z = v' := by
    change (s_Z ≫ z_V') s₀ = v'
    rw [hs_Z_V']
    change V'.fromSpecResidueField v' (iM (Limits.pullback.snd qK jM s₀)) = v'
    have hcl : iM (Limits.pullback.snd qK jM s₀) = IsLocalRing.closedPoint (V'.residueField v') :=
      Subsingleton.elim _ _
    rw [hcl, Scheme.fromSpecResidueField_apply]
  -- Step 7: Combine the local dimension equations!
  have hW_dim : Stacks.topologicalKrullDimAt W w = ((a : ℕ∞) : WithBot ℕ∞) := by
    rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale w₁ w, hw₁_pt]
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at ha
    rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt _]
    exact ha
  have hW_split : Stacks.topologicalKrullDimAt W w =
      Stacks.topologicalKrullDimAt (w₂.fiber (w₂ w)) (w₂.asFiber w) +
        Stacks.topologicalKrullDimAt U.left (w₂ w) := by
    have h1 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt
      w₂ U.hom w (Flat.stalkMap w₂ w)
    rw [← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_fiber_of_subsingleton (w₂ ≫ U.hom) w,
      ← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_fiber_of_subsingleton U.hom (w₂ w)] at h1
    exact h1
  have hfib_eq_Wf : Stacks.topologicalKrullDimAt (w₂.fiber (w₂ w)) (w₂.asFiber w) =
      Stacks.topologicalKrullDimAt W_fib wf₀ := by
    have h1 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_isPullback
      (IsPullback.of_hasPullback w₂ uU) wf₀
    rw [← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_fiber_of_subsingleton wf_L wf₀] at h1
    rw [h1, hwf₀_W]
  have hWf_eq_b : Stacks.topologicalKrullDimAt W_fib wf₀ = ((b : ℕ∞) : WithBot ℕ∞) := by
    calc Stacks.topologicalKrullDimAt W_fib wf₀
        = Stacks.topologicalKrullDimAt Z z := by
          rw [← hz_Wf_pt, Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale z_Wf z]
      _ = Stacks.topologicalKrullDimAt V'_L (z_VL z) :=
          Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale z_VL z
      _ = Stacks.topologicalKrullDimAt V' (vl_V' (z_VL z)) :=
          (Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPullback_of_subsingleton
            (IsPullback.of_hasPullback q_V' fL) (z_VL z)).symm
      _ = Stacks.topologicalKrullDimAt V' v' := by
          have h1 : vl_V' (z_VL z) = z_V' z := by
            change (z_VL ≫ vl_V') z = z_V' z
            rw [Limits.pullback.lift_fst]
          rw [h1, hz_V'_pt]
      _ = ((b : ℕ∞) : WithBot ℕ∞) := hv'_dim
  have hU_le : Stacks.topologicalKrullDimAt U.left (w₂ w) ≤ WithBot.some (N : ℕ∞) := by
    calc Stacks.topologicalKrullDimAt U.left (w₂ w)
        ≤ topologicalKrullDim U.left := by
          rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
          exact le_iSup (fun y : U.left => Stacks.topologicalKrullDimAt U.left y) (w₂ w)
      _ ≤ WithBot.some (N : ℕ∞) := hN
  have ha_le : ((a : ℕ∞) : WithBot ℕ∞) ≤ ((b : ℕ∞) : WithBot ℕ∞) + ((N : ℕ∞) : WithBot ℕ∞) := by
    rw [← hW_dim, hW_split, hfib_eq_Wf, hWf_eq_b]
    exact add_le_add le_rfl hU_le
  have habN : a ≤ b + N := by
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at ha_le
    exact_mod_cast ha_le
  omega

private lemma points_map_schemePoint_of_square
    {F : SchemePresheaf.{u}} {U Z : Scheme.{u}} {K : Type u} [Field K]
    (a : yoneda.obj U ⟶ F) (ξ : F.obj (op (Spec (CommRingCat.of K))))
    (fU : Z ⟶ U) (fK : Z ⟶ Spec (CommRingCat.of K))
    (hsq : yoneda.map fU ≫ a = yoneda.map fK ≫ yonedaEquiv.symm ξ)
    (z₀ : Z) :
    Points.map a (schemePoint U (fU z₀)) =
      Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩ := by
  rw [schemePoint_eq, Points.map_mk]
  apply Points.sound
  refine ⟨Spec (Z.residueField z₀),
    IsSpecOfField.ofSpec (Z.residueField z₀) (Field.toIsField _),
    Spec.map (fU.residueFieldMap z₀),
    Z.fromSpecResidueField z₀ ≫ fK, ?_⟩
  have h1 : Spec.map (fU.residueFieldMap z₀) ≫ U.fromSpecResidueField (fU z₀) =
      Z.fromSpecResidueField z₀ ≫ fU :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField fU z₀
  have h2 := congrArg (fun f : yoneda.obj (Spec (Z.residueField z₀)) ⟶ F =>
    f.app (op (Spec (Z.residueField z₀))) (𝟙 _))
    (show yoneda.map (Z.fromSpecResidueField z₀ ≫ fU) ≫ a =
        yoneda.map (Z.fromSpecResidueField z₀ ≫ fK) ≫ yonedaEquiv.symm ξ by
      rw [Functor.map_comp, Category.assoc, hsq, ← Category.assoc, ← Functor.map_comp])
  have hL : F.map (Spec.map (fU.residueFieldMap z₀)).op
      (a.app (op (Spec (U.residueField (fU z₀)))) (U.fromSpecResidueField (fU z₀))) =
      (yoneda.map (Z.fromSpecResidueField z₀ ≫ fU) ≫ a).app (op (Spec (Z.residueField z₀))) (𝟙 _) := by
    rw [NatTrans.comp_app, types_comp_apply, ← h1]
    have hn := NatTrans.naturality_apply a (Spec.map (fU.residueFieldMap z₀)).op
      (U.fromSpecResidueField (fU z₀))
    simpa [Category.id_comp] using hn.symm
  have hR : F.map (Z.fromSpecResidueField z₀ ≫ fK).op ξ =
      (yoneda.map (Z.fromSpecResidueField z₀ ≫ fK) ≫ yonedaEquiv.symm ξ).app
        (op (Spec (Z.residueField z₀))) (𝟙 _) := by
    rw [NatTrans.comp_app, types_comp_apply]
    simp [yonedaEquiv, Category.id_comp]
  exact hL.trans (h2.trans hR.symm)

private lemma hasDimensionAt_of_etale_atlas_geom_point
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀)
    (hU_lft : LocallyOfFiniteType U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (u₀ : U.left) (n : ℕ)
    (hn : Stacks.topologicalKrullDimAt U.left u₀ = ((n : ℕ∞) : WithBot ℕ∞))
    (L : Type u) [Field L] [IsAlgClosed L]
    (ι : Spec (CommRingCat.of L) ⟶ U.left)
    (hι_pt : ι.base (IsLocalRing.closedPoint L) = u₀) :
    ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x (n : ℤ) := by
  classical
  let x : GeometricPoint X₀.X :=
    { K := L
      instField := inferInstance
      instIsAlgClosed := inferInstance
      point := (schemeStackMap ι).vcomp p.left }
  refine ⟨x, ?_⟩
  rw [hasDimensionAt_def]
  have hp_sm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨hp_et.1, hp_et.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hp_et.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A_U : SmoothAtlas X₀.X.toSchPseudofunctor := ⟨U.left, p.left, hp_sm, hp_surj⟩
  have hstr : X₀.atlasStr A_U = U.hom := by
    have h := p.str_app U.left ⟨⟨𝟙 U.left⟩⟩
    change X₀.atlasStr A_U = 𝟙 U.left ≫ U.hom at h
    simpa using h
  have hA_lft : LocallyOfFiniteType (X₀.atlasStr A_U) := by rw [hstr]; exact hU_lft
  have hφ_eq : (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨ι⟩⟩ =
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ := by
    change (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨ι⟩⟩ =
      (p.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨𝟙 _ ≫ ι⟩⟩
    rw [Category.id_comp]
  let φ : (A_U.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨ι⟩⟩ ≅
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ := eqToIso hφ_eq
  obtain ⟨R, π, hEt_R⟩ := hp_et.2.2 (Spec (CommRingCat.of L)) x.point
  have _ := R.isEquivalence (op (Spec (CommRingCat.of L)))
  let c₀ : Limits.CategoricalPullback (A_U.map.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor
      (x.point.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor :=
    ⟨⟨⟨ι⟩⟩, ⟨⟨𝟙 _⟩⟩, φ⟩
  let ξ₀ := (R.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.inverse.obj c₀
  let ξ : R.space.obj (op (Spec (CommRingCat.of L))) := Pseudofunctor.ofPresheaf.objEquiv _ ξ₀
  have hξ_iso : Nonempty ((R.equiv (op (Spec (CommRingCat.of L)))).obj ⟨⟨ξ⟩⟩ ≅ c₀) :=
    ⟨(R.equiv (op (Spec (CommRingCat.of L)))).asEquivalence.counitIso.app c₀⟩
  let q_R : π.U ⟶ Spec (CommRingCat.of L) := yoneda.preimage (π.a ≫ R.toBase)
  have hEt_qR : Etale q_R := hEt_R
  let ξ_hom : yoneda.obj (Spec (CommRingCat.of L)) ⟶ R.space := yonedaEquiv.symm ξ
  let Z_ξ := π.isEtaleAtlas.relativelyRepresentable.pullback ξ_hom
  let fZ_π : Z_ξ ⟶ π.U := yoneda.preimage (π.isEtaleAtlas.relativelyRepresentable.fst ξ_hom)
  let fZ_L : Z_ξ ⟶ Spec (CommRingCat.of L) := π.isEtaleAtlas.relativelyRepresentable.snd ξ_hom
  have hSurj_Z : Surjective fZ_L := π.isEtaleAtlas.surjective_snd ξ_hom
  have hsq_Z : yoneda.map fZ_π ≫ π.a = yoneda.map fZ_L ≫ ξ_hom := by
    rw [yoneda.map_preimage]
    exact (π.isEtaleAtlas.relativelyRepresentable.isPullback ξ_hom).w
  have ⟨_, ⟨l₀⟩⟩ := isSpecOfField_subsingleton
    (IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L))
  obtain ⟨z₀, _⟩ := hSurj_Z.surj l₀
  let v : π.U := fZ_π z₀
  have hv_pt : Points.map π.a (schemePoint π.U v) =
      Points.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L), ξ⟩ :=
    points_map_schemePoint_of_square π.a ξ fZ_π fZ_L hsq_Z z₀
  have hv_dim : TauCeti.topologicalKrullDimAt π.U v = ((0 : ℕ∞) : WithBot ℕ∞) := by
    rw [TauCeti.topologicalKrullDimAt_eq_iInf]
    have hgoal : Stacks.krullDimAt v = ((0 : ℕ∞) : WithBot ℕ∞) := by
      rw [Stacks.krullDimAt_eq_topologicalKrullDimAt,
        Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale q_R v]
      have h0 : topologicalKrullDim (Spec (CommRingCat.of L)) = ((0 : ℕ∞) : WithBot ℕ∞) := by
        rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
        exact ringKrullDim_eq_zero_of_isField (Field.toIsField L)
      apply le_antisymm
      · calc Stacks.topologicalKrullDimAt (Spec (CommRingCat.of L)) (q_R v)
            ≤ topologicalKrullDim (Spec (CommRingCat.of L)) := by
              rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
              exact le_iSup _ (q_R v)
          _ = 0 := h0
      · exact Stacks.topologicalKrullDimAt_nonneg (q_R v)
    exact hgoal
  refine ⟨A_U, hA_lft, ι, φ, R, ξ, hξ_iso, n, 0, ?_, ⟨π, v, hv_pt, hv_dim⟩, by omega⟩
  rw [hι_pt, TauCeti.topologicalKrullDimAt_eq_iInf]
  rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt _] at hn
  exact hn

private lemma hasDimensionAt_of_etale_atlas_point
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀)
    (hU_lft : LocallyOfFiniteType U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (u₀ : U.left) (n : ℕ)
    (hn : Stacks.topologicalKrullDimAt U.left u₀ = ((n : ℕ∞) : WithBot ℕ∞)) :
    ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x (n : ℤ) := by
  let ι : Spec (CommRingCat.of (AlgebraicClosure (U.left.residueField u₀))) ⟶ U.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u₀) (AlgebraicClosure (U.left.residueField u₀)))) ≫
      U.left.fromSpecResidueField u₀
  have hι_pt : ι.base (IsLocalRing.closedPoint (AlgebraicClosure (U.left.residueField u₀))) = u₀ := by
    change U.left.fromSpecResidueField u₀
      ((Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u₀)
          (AlgebraicClosure (U.left.residueField u₀))))).base
        (IsLocalRing.closedPoint (AlgebraicClosure (U.left.residueField u₀)))) = u₀
    have hcl : (Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u₀)
          (AlgebraicClosure (U.left.residueField u₀))))).base
        (IsLocalRing.closedPoint (AlgebraicClosure (U.left.residueField u₀))) =
        IsLocalRing.closedPoint (U.left.residueField u₀) :=
      Subsingleton.elim _ _
    rw [hcl, Scheme.fromSpecResidueField_apply]
  exact hasDimensionAt_of_etale_atlas_geom_point X₀ U p hU_lft hp_et hp_surj u₀ n hn
    (AlgebraicClosure (U.left.residueField u₀)) ι hι_pt

/-- Every separated Deligne–Mumford stack of finite type over a field `K` with a geometric point
admits an affine étale surjective atlas of finite type whose topological Krull dimension is bounded
above by the supremum `d` of local dimensions at geometric points (and `0 ≤ d`). -/
@[blueprint "eg_pair_atlas_dim_le"]
theorem exists_affine_etale_atlas_krullDim_le
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X₀)
    (hx : Nonempty (GeometricPoint X₀.X)) :
    let S := Spec (CommRingCat.of K)
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    ∃ (U : Over S) (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀),
      IsAffine U.left ∧ LocallyOfFiniteType U.hom ∧
        IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
        0 ≤ d ∧
        topologicalKrullDim U.left ≤ WithBot.some (Int.toNat d : ℕ∞) := by
  classical
  dsimp only
  obtain ⟨U, p, hU_aff, hU_lft, hp_et, hp_surj⟩ := exists_affine_etale_atlas X₀ hX.1 hX.2.2
  -- Show `U.left` is nonempty (using `hx` and `hp_surj`).
  obtain ⟨x₀⟩ := hx
  obtain ⟨Rx₀, πx₀, hSurjx₀⟩ := hp_surj.2.2 (Spec (CommRingCat.of x₀.K)) x₀.point
  let qx₀ : πx₀.U ⟶ Spec (CommRingCat.of x₀.K) := yoneda.preimage (πx₀.a ≫ Rx₀.toBase)
  have hqx₀_surj : Surjective qx₀ := hSurjx₀
  obtain ⟨y₀, _⟩ := hqx₀_surj.surj (IsLocalRing.closedPoint x₀.K)
  let toU₀ : πx₀.U ⟶ U.left := yoneda.preimage (πx₀.a ≫ Rx₀.toSource)
  let u₀ : U.left := toU₀ y₀
  have hU_ne_top : topologicalKrullDim U.left ≠ ⊤ :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType U.hom
  have hU_ne_bot : topologicalKrullDim U.left ≠ ⊥ := by
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim U.left := by
      rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
      exact le_trans (Stacks.topologicalKrullDimAt_nonneg u₀)
        (le_iSup _ u₀)
    intro hbot
    rw [hbot] at h0
    exact not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) h0
  obtain ⟨N_enat, hN_enat⟩ := WithBot.ne_bot_iff_exists.mp hU_ne_bot
  have hN_ne_top : N_enat ≠ ⊤ := by
    intro htop; apply hU_ne_top; rw [← hN_enat, htop]; rfl
  obtain ⟨N, rfl⟩ := ENat.ne_top_iff_exists.mp hN_ne_top
  have hN : topologicalKrullDim U.left ≤ WithBot.some (N : ℕ∞) := le_of_eq hN_enat.symm
  let S_dim : Set ℤ := {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
  have hBdd : BddAbove S_dim :=
    ⟨(N : ℤ), fun m ⟨x, hm⟩ =>
      hasDimensionAt_le_of_affine_etale_atlas X₀ hX U p hU_lft hp_et hp_surj N hN x m hm⟩
  have hpt_le : ∀ u : U.left,
      ∃ n : ℕ, Stacks.topologicalKrullDimAt U.left u = ((n : ℕ∞) : WithBot ℕ∞) ∧
        (n : ℤ) ≤ sSup S_dim := by
    intro u
    have hu_le : Stacks.topologicalKrullDimAt U.left u ≤ WithBot.some (N : ℕ∞) := by
      calc Stacks.topologicalKrullDimAt U.left u
          ≤ topologicalKrullDim U.left := by
            rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
            exact le_iSup _ u
        _ ≤ WithBot.some (N : ℕ∞) := hN
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (Stacks.topologicalKrullDimAt_ne_bot u)
    have he_le : e ≤ (N : ℕ∞) := by
      rw [← he] at hu_le
      exact WithBot.coe_le_coe.mp hu_le
    have he_ne_top : e ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) he_le
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp he_ne_top
    obtain ⟨x_u, hx_u⟩ := hasDimensionAt_of_etale_atlas_point X₀ U p hU_lft hp_et hp_surj u n he.symm
    exact ⟨n, he.symm, le_csSup hBdd ⟨x_u, hx_u⟩⟩
  obtain ⟨n₀, _, hn₀_le⟩ := hpt_le u₀
  have hd_nonneg : (0 : ℤ) ≤ sSup S_dim := le_trans (Nat.cast_nonneg n₀) hn₀_le
  refine ⟨U, p, hU_aff, hU_lft, hp_et, hp_surj, hd_nonneg, ?_⟩
  rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
  refine iSup_le fun u => ?_
  obtain ⟨n, hn_eq, hn_le⟩ := hpt_le u
  rw [hn_eq]
  have hn_nat : n ≤ Int.toNat (sSup S_dim) := by omega
  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hn_nat)

end HodgeAtoms.Stack
