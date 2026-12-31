module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.data
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.fibre_axioms
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.restriction_axioms

/-!
# Pulling back a linear structure along a given equivalence of Picard stacks

A Picard stack `P` with its own tensor product, a fibrewise equivalence of Picard stacks from `P`
to a linear Picard stack `Q`, and scalar functors on `P` with comparisons for products, sums, one,
zero and restrictions matching those of `Q`, give a linear structure on `P` with exactly these
data.
-/

public section

open CategoryTheory Opposite MonoidalCategory

universe v u v' u' v'' u'' w

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- Scalar functors on a Picard stack `P`, compared along fibrewise equivalences commuting with
restriction with the scalars of a linear Picard stack. -/
structure LinearPicardPullbackData (M : StructureSheafLinearPicardStack J O Q)
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v'', u''}) where
  /-- The fibres are groupoids. -/
  groupoid (c : C) : IsGroupoid (P.obj ⟨op c⟩)
  /-- The pseudofunctor is a stack. -/
  isStack : P.IsStack J
  /-- The tensor product of the fibres. -/
  monoidal (c : C) : MonoidalCategory (P.obj ⟨op c⟩)
  /-- The symmetry of the fibres. -/
  symmetric (c : C) : letI := monoidal c; SymmetricCategory (P.obj ⟨op c⟩)
  /-- The monoidal structure of the restriction functors. -/
  restrictionMonoidal {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    letI := monoidal X.as.unop
    letI := monoidal Y.as.unop
    (P.map f).toFunctor.Monoidal
  /-- The comparison functors to the fibres of the linear Picard stack. -/
  functor (c : C) : P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩
  /-- The comparison functors are braided monoidal. -/
  functorBraided (c : C) :
    letI := monoidal c
    letI := symmetric c
    letI := M.monoidal c
    letI := M.symmetric c
    (functor c).Braided
  isEquivalence (c : C) : (functor c).IsEquivalence
  /-- The comparison functors commute with restriction. -/
  naturality {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (P.map f).toFunctor ⋙ functor Y.as.unop ≅ functor X.as.unop ⋙ (Q.map f).toFunctor
  naturalityMonoidal {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    letI := monoidal X.as.unop
    letI := monoidal Y.as.unop
    letI := symmetric X.as.unop
    letI := symmetric Y.as.unop
    letI := M.monoidal X.as.unop
    letI := M.monoidal Y.as.unop
    letI := M.symmetric X.as.unop
    letI := M.symmetric Y.as.unop
    letI := restrictionMonoidal f
    letI := M.restrictionMonoidal f
    letI := (functorBraided X.as.unop).toMonoidal
    letI := (functorBraided Y.as.unop).toMonoidal
    NatTrans.IsMonoidal (naturality f).hom
  naturality_id (c : C) (x : P.obj ⟨op c⟩) :
    (naturality (𝟙 (LocallyDiscrete.mk (op c)))).hom.app x =
      (functor c).map ((P.mapId ⟨op c⟩).hom.toNatTrans.app x) ≫
        (Q.mapId ⟨op c⟩).inv.toNatTrans.app ((functor c).obj x)
  naturality_comp {c d e : C} (f : d ⟶ c) (g : e ⟶ d) (x : P.obj ⟨op c⟩) :
    (naturality (f.op.toLoc ≫ g.op.toLoc)).hom.app x =
      (functor e).map ((P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
        (naturality g.op.toLoc).hom.app ((P.map f.op.toLoc).toFunctor.obj x) ≫
        (Q.map g.op.toLoc).toFunctor.map ((naturality f.op.toLoc).hom.app x) ≫
        (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((functor c).obj x)
  /-- The scalar functors. -/
  scalar (c : C) : O.obj.obj (op c) → (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩)
  /-- The scalar functors are braided monoidal. -/
  scalarBraided (c : C) (s : O.obj.obj (op c)) :
    letI := monoidal c
    letI := symmetric c
    (scalar c s).Braided
  /-- The comparison of the scalar functors. -/
  scalarIso (c : C) (s : O.obj.obj (op c)) :
    scalar c s ⋙ (functor c) ≅
      (functor c) ⋙ M.scalar c s
  scalarIso_isMonoidal (c : C) (s : O.obj.obj (op c)) :
    letI := monoidal c
    letI := symmetric c
    letI := M.monoidal c
    letI := M.symmetric c
    letI := (functorBraided c).toMonoidal
    letI := (scalarBraided c s).toMonoidal
    letI := M.scalarMonoidal c s
    NatTrans.IsMonoidal (scalarIso c s).hom
  scalarIso_isMonoidal_braided (c : C) (s : O.obj.obj (op c)) :
    letI := monoidal c
    letI := symmetric c
    letI := M.monoidal c
    letI := M.symmetric c
    letI := (functorBraided c).toMonoidal
    letI := (scalarBraided c s).toMonoidal
    letI := (M.scalarBraided c s).toMonoidal
    NatTrans.IsMonoidal (scalarIso c s).hom
  /-- The product comparison. -/
  scalarMul (c : C) (s t : O.obj.obj (op c)) : scalar c (s * t) ≅ scalar c t ⋙ scalar c s
  scalarMul_map (c : C) (s t : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (functor c).map ((scalarMul c s t).hom.app x) =
      (scalarIso c (s * t)).hom.app x ≫
        (M.scalarMul c s t).hom.app ((functor c).obj x) ≫
        (M.scalar c s).map ((scalarIso c t).inv.app x) ≫
        (scalarIso c s).inv.app ((scalar c t).obj x)
  /-- The unit comparison. -/
  scalarOne (c : C) : scalar c 1 ≅ 𝟭 (P.obj ⟨op c⟩)
  scalarOne_map (c : C) (x : P.obj ⟨op c⟩) :
    (functor c).map ((scalarOne c).hom.app x) =
      (scalarIso c 1).hom.app x ≫
        (M.scalarOne c).hom.app ((functor c).obj x)
  /-- The sum comparison. -/
  scalarAdd (c : C) (s t : O.obj.obj (op c)) :
    letI := monoidal c
    scalar c (s + t) ≅ scalar c s ⊗ scalar c t
  scalarAdd_map (c : C) (s t : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    letI := monoidal c
    letI := symmetric c
    letI := M.monoidal c
    letI := M.symmetric c
    letI := (functorBraided c).toMonoidal
    (functor c).map ((scalarAdd c s t).hom.app x) =
      (scalarIso c (s + t)).hom.app x ≫
        (M.scalarAdd c s t).hom.app ((functor c).obj x) ≫
        ((scalarIso c s).inv.app x ⊗ₘ (scalarIso c t).inv.app x) ≫
        Functor.LaxMonoidal.μ (functor c)
          ((scalar c s).obj x) ((scalar c t).obj x)
  /-- The zero comparison. -/
  scalarZero (c : C) :
    letI := monoidal c
    scalar c 0 ≅ 𝟙_ (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩)
  scalarZero_map (c : C) (x : P.obj ⟨op c⟩) :
    letI := monoidal c
    letI := symmetric c
    letI := M.monoidal c
    letI := M.symmetric c
    letI := (functorBraided c).toMonoidal
    (functor c).map ((scalarZero c).hom.app x) =
      (scalarIso c 0).hom.app x ≫
        (M.scalarZero c).hom.app ((functor c).obj x) ≫
        Functor.LaxMonoidal.ε (functor c)
  /-- The restriction comparison. -/
  scalarRestriction {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) :
    scalar c s ⋙ (P.map f.op.toLoc).toFunctor ≅
      (P.map f.op.toLoc).toFunctor ⋙ scalar d (O.obj.map f.op s)
  scalarRestriction_map {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (functor d).map ((scalarRestriction f s).hom.app x) =
      (naturality f.op.toLoc).hom.app ((scalar c s).obj x) ≫
        (Q.map f.op.toLoc).toFunctor.map ((scalarIso c s).hom.app x) ≫
        (M.scalarRestriction f s).hom.app
          ((functor c).obj x) ≫
        (M.scalar d (O.obj.map f.op s)).map
          ((naturality f.op.toLoc).inv.app x) ≫
        (scalarIso d (O.obj.map f.op s)).inv.app ((P.map f.op.toLoc).toFunctor.obj x)

namespace LinearPicardPullbackData

variable {M : StructureSheafLinearPicardStack J O Q}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v'', u''}} (D : LinearPicardPullbackData M P)

/-- The comparison of the identity restrictions is monoidal. -/
theorem restrictionId_isMonoidal (c : C) :
    letI := D.monoidal
    letI := D.restrictionMonoidal (𝟙 (LocallyDiscrete.mk (op c)))
    NatTrans.IsMonoidal
      (show (P.map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶ 𝟭 (P.obj ⟨op c⟩)
        from (P.mapId ⟨op c⟩).hom.toNatTrans) := by
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  letI MresM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (Q.map f).toFunctor.Monoidal :=
    fun f => M.restrictionMonoidal f
  let θ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (P.map f).toFunctor ⋙ Gc Y.as.unop ≅ Gc X.as.unop ⋙ (Q.map f).toFunctor :=
    fun f => D.naturality f
  letI resM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (P.map f).toFunctor.Monoidal :=
    fun f => D.restrictionMonoidal f
  have hθ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), NatTrans.IsMonoidal (θ f).hom :=
    fun f => D.naturalityMonoidal f
  haveI := M.restrictionIdMonoidal c
  haveI := hθ (𝟙 (LocallyDiscrete.mk (op c)))
  let p : (P.map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶ 𝟭 (P.obj ⟨op c⟩) :=
    (P.mapId ⟨op c⟩).hom.toNatTrans
  let q : (Q.map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶ 𝟭 (Q.obj ⟨op c⟩) :=
    (Q.mapId ⟨op c⟩).hom.toNatTrans
  haveI : NatTrans.IsMonoidal q := M.restrictionIdMonoidal c
  change NatTrans.IsMonoidal p
  have h : Functor.whiskerRight p (Gc c) =
      (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom ≫ Functor.whiskerLeft (Gc c) q ≫
        (Gc c).rightUnitor.hom ≫ (Gc c).leftUnitor.inv := by
    ext x
    have h0 : (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom.app x =
        (Gc c).map (p.app x) ≫ (Q.mapId ⟨op c⟩).inv.toNatTrans.app ((Gc c).obj x) :=
      D.naturality_id c x
    change (Gc c).map (p.app x) =
      (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom.app x ≫ q.app ((Gc c).obj x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [h0, Category.comp_id, Category.comp_id, Category.assoc]
    simp [q, Cat.Hom.inv_hom_id_toNatTrans_app]
  have : NatTrans.IsMonoidal (Functor.whiskerRight p (Gc c)) := by
    rw [h]
    infer_instance
  exact isMonoidal_of_whiskerRight p (Gc c) this

/-- The comparison of composite restrictions is monoidal. -/
theorem restrictionComp_isMonoidal {c d e : C} (f : d ⟶ c) (g : e ⟶ d) :
    letI := D.monoidal
    letI := D.restrictionMonoidal (f.op.toLoc ≫ g.op.toLoc)
    letI := D.restrictionMonoidal f.op.toLoc
    letI := D.restrictionMonoidal g.op.toLoc
    NatTrans.IsMonoidal
      (show (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor
        from (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans) := by
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  letI MresM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (Q.map f).toFunctor.Monoidal :=
    fun f => M.restrictionMonoidal f
  let θ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (P.map f).toFunctor ⋙ Gc Y.as.unop ≅ Gc X.as.unop ⋙ (Q.map f).toFunctor :=
    fun f => D.naturality f
  letI resM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (P.map f).toFunctor.Monoidal :=
    fun f => D.restrictionMonoidal f
  have hθ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), NatTrans.IsMonoidal (θ f).hom :=
    fun f => D.naturalityMonoidal f
  haveI := hθ (f.op.toLoc ≫ g.op.toLoc)
  haveI := hθ f.op.toLoc
  haveI := hθ g.op.toLoc
  let p : (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
      (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor :=
    (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans
  let q : (Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
      (Q.map f.op.toLoc).toFunctor ⋙ (Q.map g.op.toLoc).toFunctor :=
    (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans
  haveI : NatTrans.IsMonoidal q := M.restrictionCompMonoidal f g
  change NatTrans.IsMonoidal p
  have h : Functor.whiskerRight p (Gc e) =
      (θ (f.op.toLoc ≫ g.op.toLoc)).hom ≫ Functor.whiskerLeft (Gc c) q ≫
        (Functor.associator (Gc c) (Q.map f.op.toLoc).toFunctor
          (Q.map g.op.toLoc).toFunctor).inv ≫
        Functor.whiskerRight (θ f.op.toLoc).inv (Q.map g.op.toLoc).toFunctor ≫
        (Functor.associator (P.map f.op.toLoc).toFunctor (Gc d)
          (Q.map g.op.toLoc).toFunctor).hom ≫
        Functor.whiskerLeft (P.map f.op.toLoc).toFunctor (θ g.op.toLoc).inv ≫
        (Functor.associator (P.map f.op.toLoc).toFunctor (P.map g.op.toLoc).toFunctor
          (Gc e)).inv := by
    ext x
    have h0 : (θ (f.op.toLoc ≫ g.op.toLoc)).hom.app x =
        (Gc e).map (p.app x) ≫
          (θ g.op.toLoc).hom.app ((P.map f.op.toLoc).toFunctor.obj x) ≫
          (Q.map g.op.toLoc).toFunctor.map ((θ f.op.toLoc).hom.app x) ≫
          (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((Gc c).obj x) :=
      D.naturality_comp f g x
    change (Gc e).map (p.app x) =
      (θ (f.op.toLoc ≫ g.op.toLoc)).hom.app x ≫ q.app ((Gc c).obj x) ≫ 𝟙 _ ≫
        (Q.map g.op.toLoc).toFunctor.map ((θ f.op.toLoc).inv.app x) ≫ 𝟙 _ ≫
        (θ g.op.toLoc).inv.app ((P.map f.op.toLoc).toFunctor.obj x) ≫ 𝟙 _
    have hq : (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((Gc c).obj x) ≫
        q.app ((Gc c).obj x) = 𝟙 _ := Cat.Hom.inv_hom_id_toNatTrans_app _ _
    rw [h0]
    simp only [Category.assoc, Category.id_comp, Category.comp_id]
    erw [reassoc_of% hq, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, (Q.map g.op.toLoc).toFunctor.map_id,
      Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]
  have : NatTrans.IsMonoidal (Functor.whiskerRight p (Gc e)) := by
    rw [h]
    have h1 : NatTrans.IsMonoidal (θ f.op.toLoc).inv := inferInstance
    have h2 : NatTrans.IsMonoidal (θ g.op.toLoc).inv := inferInstance
    have h3 : NatTrans.IsMonoidal (Functor.whiskerRight (θ f.op.toLoc).inv
        (Q.map g.op.toLoc).toFunctor) := inferInstance
    have h4 : NatTrans.IsMonoidal (Functor.whiskerLeft (P.map f.op.toLoc).toFunctor
        (θ g.op.toLoc).inv) := inferInstance
    infer_instance
  exact isMonoidal_of_whiskerRight p (Gc e) this

/-- The product comparison is monoidal. -/
theorem scalarMul_isMonoidal (c : C) (s t : O.obj.obj (op c)) :
    letI := D.monoidal
    letI := D.symmetric
    letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
    NatTrans.IsMonoidal (D.scalarMul c s t).hom := by
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  let α : ∀ (c : C) (s : O.obj.obj (op c)), D.scalar c s ⋙ Gc c ≅ Gc c ⋙ M.scalar c s :=
    D.scalarIso
  letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
  letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
  haveI hα : ∀ s, NatTrans.IsMonoidal (α c s).hom := D.scalarIso_isMonoidal_braided c
  haveI := M.scalarMulMonoidal c s t
  have h : D.scalarMul c s t =
      transportMul (Gc c) (α c s) (α c t) (α c (s * t)) (M.scalarMul c s t) := by
    ext x
    exact (Gc c).map_injective ((D.scalarMul_map c s t x).trans
      (transportMul_map (Gc c) (α c s) (α c t) (α c (s * t)) (M.scalarMul c s t) x).symm)
  rw [h]
  exact transportMul_isMonoidal (Gc c) (α c s) (α c t) (α c (s * t)) (M.scalarMul c s t)

/-- The unit comparison is monoidal. -/
theorem scalarOne_isMonoidal (c : C) :
    letI := D.monoidal
    letI := D.symmetric
    letI := (D.scalarBraided c 1).toMonoidal
    NatTrans.IsMonoidal (D.scalarOne c).hom := by
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  let α : ∀ (c : C) (s : O.obj.obj (op c)), D.scalar c s ⋙ Gc c ≅ Gc c ⋙ M.scalar c s :=
    D.scalarIso
  letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
  letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
  haveI hα : ∀ s, NatTrans.IsMonoidal (α c s).hom := D.scalarIso_isMonoidal_braided c
  haveI := M.scalarOneMonoidal c
  have h : D.scalarOne c = transportOne (Gc c) (α c 1) (M.scalarOne c) := by
    ext x
    exact (Gc c).map_injective ((D.scalarOne_map c x).trans
      (transportOne_map (Gc c) (α c 1) (M.scalarOne c) x).symm)
  rw [h]
  exact transportOne_isMonoidal (Gc c) (α c 1) (M.scalarOne c)

/-- The restriction comparison is monoidal. -/
theorem scalarRestriction_isMonoidal {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) :
    letI := D.monoidal
    letI := D.symmetric
    letI := D.restrictionMonoidal f.op.toLoc
    letI := (D.scalarBraided c s).toMonoidal
    letI := (D.scalarBraided d (O.obj.map f.op s)).toMonoidal
    NatTrans.IsMonoidal (D.scalarRestriction f s).hom := by
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  letI MresM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (Q.map f).toFunctor.Monoidal :=
    fun f => M.restrictionMonoidal f
  let θ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (P.map f).toFunctor ⋙ Gc Y.as.unop ≅ Gc X.as.unop ⋙ (Q.map f).toFunctor :=
    fun f => D.naturality f
  letI resM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (P.map f).toFunctor.Monoidal :=
    fun f => D.restrictionMonoidal f
  have hθ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), NatTrans.IsMonoidal (θ f).hom :=
    fun f => D.naturalityMonoidal f
  have hθ' : ∀ {c d : C} (f : d ⟶ c), NatTrans.IsMonoidal
      (show (P.map f.op.toLoc).toFunctor ⋙ Gc d ⟶ Gc c ⋙ (Q.map f.op.toLoc).toFunctor
        from (θ f.op.toLoc).hom) :=
    fun f => hθ f.op.toLoc
  let α : ∀ (c : C) (s : O.obj.obj (op c)), D.scalar c s ⋙ Gc c ≅ Gc c ⋙ M.scalar c s :=
    D.scalarIso
  letI := (M.scalarBraided c s).toMonoidal
  letI := (D.scalarBraided c s).toMonoidal
  letI := (M.scalarBraided d (O.obj.map f.op s)).toMonoidal
  letI := (D.scalarBraided d (O.obj.map f.op s)).toMonoidal
  haveI := hθ' f
  haveI : NatTrans.IsMonoidal (α c s).hom := D.scalarIso_isMonoidal_braided c s
  haveI : NatTrans.IsMonoidal (α d (O.obj.map f.op s)).hom :=
    D.scalarIso_isMonoidal_braided d (O.obj.map f.op s)
  haveI := M.scalarRestrictionMonoidal f s
  have h : D.scalarRestriction f s = transportRestriction (Gc c) (Gc d) (θ f.op.toLoc) (α c s)
      (α d (O.obj.map f.op s)) (M.scalarRestriction f s) := by
    ext x
    exact (Gc d).map_injective ((D.scalarRestriction_map f s x).trans
      (transportRestriction_map (Gc c) (Gc d) (θ f.op.toLoc) (α c s)
        (α d (O.obj.map f.op s)) (M.scalarRestriction f s) x).symm)
  rw [h]
  exact transportRestriction_isMonoidal (Gc c) (Gc d) (θ f.op.toLoc) (α c s)
    (α d (O.obj.map f.op s)) (M.scalarRestriction f s)

/-- The linear structure on a Picard stack with scalar functors compared with those of a linear
Picard stack along a fibrewise equivalence. -/
noncomputable def linearPicardPullback : StructureSheafLinearPicardStack J O P :=
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := D.monoidal
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := D.symmetric
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := D.functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := D.isEquivalence
  let GcB : ∀ c : C, (Gc c).Braided := D.functorBraided
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  letI MresM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (Q.map f).toFunctor.Monoidal :=
    fun f => M.restrictionMonoidal f
  let θ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (P.map f).toFunctor ⋙ Gc Y.as.unop ≅ Gc X.as.unop ⋙ (Q.map f).toFunctor :=
    fun f => D.naturality f
  letI resM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (P.map f).toFunctor.Monoidal :=
    fun f => D.restrictionMonoidal f
  have hθ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), NatTrans.IsMonoidal (θ f).hom :=
    fun f => D.naturalityMonoidal f
  have hθ' : ∀ {c d : C} (f : d ⟶ c), NatTrans.IsMonoidal
      (show (P.map f.op.toLoc).toFunctor ⋙ Gc d ⟶ Gc c ⋙ (Q.map f.op.toLoc).toFunctor
        from (θ f.op.toLoc).hom) :=
    fun f => hθ f.op.toLoc
  let α : ∀ (c : C) (s : O.obj.obj (op c)), D.scalar c s ⋙ Gc c ≅ Gc c ⋙ M.scalar c s :=
    D.scalarIso
  have hαA : ∀ (c : C) (s : O.obj.obj (op c)),
      letI := M.scalarMonoidal c s
      letI := (D.scalarBraided c s).toMonoidal
      NatTrans.IsMonoidal (α c s).hom := D.scalarIso_isMonoidal
  have hαB : ∀ (c : C) (s : O.obj.obj (op c)),
      letI := (M.scalarBraided c s).toMonoidal
      letI := (D.scalarBraided c s).toMonoidal
      NatTrans.IsMonoidal (α c s).hom := D.scalarIso_isMonoidal_braided
  have hbraid : ∀ (c : C) (X Y : P.obj ⟨op c⟩),
      Functor.LaxMonoidal.μ (Gc c) X Y ≫ (Gc c).map (β_ X Y).hom =
        (β_ ((Gc c).obj X) ((Gc c).obj Y)).hom ≫ Functor.LaxMonoidal.μ (Gc c) Y X :=
    fun c X Y => (GcB c).braided X Y
  let mulS := D.scalarMul
  let oneS := D.scalarOne
  let addS := D.scalarAdd
  let zeroS := D.scalarZero
  let resS : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)),
      D.scalar c s ⋙ (P.map f.op.toLoc).toFunctor ≅
        (P.map f.op.toLoc).toFunctor ⋙ D.scalar d (O.obj.map f.op s) := fun f s =>
    D.scalarRestriction f s
  have hmul := D.scalarMul_map
  have hone := D.scalarOne_map
  have hadd := D.scalarAdd_map
  have hzero := D.scalarZero_map
  have hres : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩),
      (Gc d).map ((resS f s).hom.app x) =
        (θ f.op.toLoc).hom.app ((D.scalar c s).obj x) ≫
          (Q.map f.op.toLoc).toFunctor.map ((α c s).hom.app x) ≫
          (M.scalarRestriction f s).hom.app ((Gc c).obj x) ≫
          (M.scalar d (O.obj.map f.op s)).map ((θ f.op.toLoc).inv.app x) ≫
          (α d (O.obj.map f.op s)).inv.app ((P.map f.op.toLoc).toFunctor.obj x) :=
    fun f s x => D.scalarRestriction_map f s x
  { groupoid := D.groupoid
    isStack := D.isStack
    monoidal := D.monoidal
    symmetric := D.symmetric
    tensorInvertible := fun c x => by
      obtain ⟨a, ⟨i⟩⟩ := M.tensorInvertible c ((Gc c).obj x)
      exact ⟨(Gc c).objPreimage a, ⟨(Gc c).preimageIso
        ((Functor.Monoidal.μIso (Gc c) x ((Gc c).objPreimage a)).symm ≪≫
          tensorIso (Iso.refl ((Gc c).obj x)) ((Gc c).objObjPreimageIso a) ≪≫ i ≪≫
          Functor.Monoidal.εIso (Gc c))⟩⟩
    restrictionMonoidal := fun f => D.restrictionMonoidal f
    restrictionIdMonoidal := D.restrictionId_isMonoidal
    restrictionCompMonoidal := fun f g => D.restrictionComp_isMonoidal f g
    scalar := D.scalar
    scalarMonoidal := fun c s => (D.scalarBraided c s).toMonoidal
    scalarBraided := D.scalarBraided
    scalarMul := mulS
    scalarAdd := addS
    scalarOne := oneS
    scalarZero := zeroS
    scalarMulMonoidal := D.scalarMul_isMonoidal
    scalarOneMonoidal := D.scalarOne_isMonoidal
    scalarRestrictionMonoidal := fun f s => D.scalarRestriction_isMonoidal f s
    scalarAdd_unit := fun c s t => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαB c
      exact transport_scalarAdd_unit (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c)
        (M.scalarAdd_unit c) s t
    scalarAdd_tensor := fun c s t x y => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαB c
      exact transport_scalarAdd_tensor (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c)
        (hbraid c) (M.scalarAdd_tensor c) s t x y
    scalarZero_unit := fun c => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαB c
      exact transport_scalarZero_unit (Gc c) (α c) (zeroS c) (M.scalarZero c) (hzero c)
        (M.scalarZero_unit c)
    scalarZero_tensor := fun c x y => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαB c
      exact transport_scalarZero_tensor (Gc c) (α c) (zeroS c) (M.scalarZero c) (hzero c)
        (M.scalarZero_tensor c) x y
    mul_assoc := fun c s t r x =>
      transport_scalarMul_assoc (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c)
        (M.mul_assoc c) s t r x
    one_mul := fun c s x =>
      transport_scalarOne_mul (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (oneS c)
        (M.scalarOne c) (hone c) (M.one_mul c) s x
    mul_one := fun c s x =>
      transport_scalarMul_one (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (oneS c)
        (M.scalarOne c) (hone c) (M.mul_one c) s x
    add_assoc := fun c s t r x =>
      transport_scalarAdd_assoc (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c)
        (M.add_assoc c) s t r x
    zero_add := fun c s x =>
      transport_scalarZero_add (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c) (zeroS c)
        (M.scalarZero c) (hzero c) (M.zero_add c) s x
    add_zero := fun c s x =>
      transport_scalarAdd_zero (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c) (zeroS c)
        (M.scalarZero c) (hzero c) (M.add_zero c) s x
    add_comm := fun c s t x =>
      transport_scalarAdd_comm (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c) (hbraid c)
        (M.add_comm c) s t x
    mul_add := fun c s t r x => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => M.scalarMonoidal c s
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαA c
      exact transport_scalarMul_add (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (addS c)
        (M.scalarAdd c) (hadd c) (M.mul_add c) s t r x
    add_mul := fun c s t r x =>
      transport_scalarAdd_mul (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (addS c)
        (M.scalarAdd c) (hadd c) (M.add_mul c) s t r x
    mul_zero := fun c s x => by
      letI : ∀ s, (M.scalar c s).Monoidal := fun s => M.scalarMonoidal c s
      letI : ∀ s, (D.scalar c s).Monoidal := fun s => (D.scalarBraided c s).toMonoidal
      haveI := hαA c
      exact transport_scalarMul_zero (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (zeroS c)
        (M.scalarZero c) (hzero c) (M.mul_zero c) s x
    zero_mul := fun c s x =>
      transport_scalarZero_mul (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (zeroS c)
        (M.scalarZero c) (hzero c) (M.zero_mul c) s x
    scalarRestriction := fun f s => resS f s
    restriction_mul := fun {c d} f s t x =>
      transport_restriction_mul (Gc c) (Gc d) (P.map f.op.toLoc).toFunctor
        (Q.map f.op.toLoc).toFunctor (θ f.op.toLoc) (α c) (α d) (O.obj.map f.op).hom
        (resS f) (M.scalarRestriction f) (hres f) (mulS c) (M.scalarMul c) (hmul c)
        (mulS d) (M.scalarMul d) (hmul d) (M.restriction_mul f) s t x
    restriction_add := fun {c d} f s t x => by
      haveI := hθ' f
      exact transport_restriction_add (Gc c) (Gc d) (P.map f.op.toLoc).toFunctor
        (Q.map f.op.toLoc).toFunctor (θ f.op.toLoc) (α c) (α d) (O.obj.map f.op).hom
        (resS f) (M.scalarRestriction f) (hres f) (addS c) (M.scalarAdd c) (hadd c)
        (addS d) (M.scalarAdd d) (hadd d) (M.restriction_add f) s t x
    restriction_one := fun {c d} f x =>
      transport_restriction_one (Gc c) (Gc d) (P.map f.op.toLoc).toFunctor
        (Q.map f.op.toLoc).toFunctor (θ f.op.toLoc) (α c) (α d) (O.obj.map f.op).hom
        (resS f) (M.scalarRestriction f) (hres f) (oneS c) (M.scalarOne c) (hone c)
        (oneS d) (M.scalarOne d) (hone d) (M.restriction_one f) x
    restriction_zero := fun {c d} f x => by
      haveI := hθ' f
      exact transport_restriction_zero (Gc c) (Gc d) (P.map f.op.toLoc).toFunctor
        (Q.map f.op.toLoc).toFunctor (θ f.op.toLoc) (α c) (α d) (O.obj.map f.op).hom
        (resS f) (M.scalarRestriction f) (hres f) (zeroS c) (M.scalarZero c) (hzero c)
        (zeroS d) (M.scalarZero d) (hzero d) (M.restriction_zero f) x
    restriction_id := fun c s x => by
      refine transport_restriction_id (Gc c) (P.map (𝟙 c).op.toLoc).toFunctor
        (Q.map (𝟙 c).op.toLoc).toFunctor (θ (𝟙 c).op.toLoc) (α c)
        (fun s => O.obj.map (𝟙 c).op s) (resS (𝟙 c)) (M.scalarRestriction (𝟙 c))
        (hres (𝟙 c)) (P.mapId ⟨op c⟩).hom.toNatTrans (Q.mapId ⟨op c⟩).hom.toNatTrans
        (fun y => ?_) s (O.obj.map_id_apply (op c) s) (M.restriction_id c s) x
      have h0 : (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom.app y =
          (Gc c).map ((P.mapId ⟨op c⟩).hom.toNatTrans.app y) ≫
            (Q.mapId ⟨op c⟩).inv.toNatTrans.app ((Gc c).obj y) :=
        D.naturality_id c y
      have hq : (Q.mapId ⟨op c⟩).inv.toNatTrans.app ((Gc c).obj y) ≫
          (Q.mapId ⟨op c⟩).hom.toNatTrans.app ((Gc c).obj y) = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app _ _
      change _ = (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom.app y ≫
        (Q.mapId ⟨op c⟩).hom.toNatTrans.app ((Gc c).obj y)
      rw [h0, Category.assoc]
      erw [hq, Category.comp_id]
      rfl
    restriction_comp := fun {c d e} f g s x => by
      refine transport_restriction_comp (Gc c) (Gc d) (Gc e)
        (P.map f.op.toLoc).toFunctor (Q.map f.op.toLoc).toFunctor (θ f.op.toLoc)
        (P.map g.op.toLoc).toFunctor (Q.map g.op.toLoc).toFunctor (θ g.op.toLoc)
        (P.map (g ≫ f).op.toLoc).toFunctor (Q.map (g ≫ f).op.toLoc).toFunctor
        (θ (g ≫ f).op.toLoc) (α c) (α d) (α e)
        (fun s => O.obj.map f.op s) (fun s => O.obj.map g.op s)
        (fun s => O.obj.map (g ≫ f).op s)
        (resS f) (M.scalarRestriction f) (hres f) (resS g) (M.scalarRestriction g) (hres g)
        (resS (g ≫ f)) (M.scalarRestriction (g ≫ f)) (hres (g ≫ f))
        (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans
        (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans
        (fun y => ?_) s (O.obj.map_comp_apply f.op g.op s) (M.restriction_comp f g s) x
      have h0 : (θ (f.op.toLoc ≫ g.op.toLoc)).hom.app y =
          (Gc e).map ((P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app y) ≫
            (θ g.op.toLoc).hom.app ((P.map f.op.toLoc).toFunctor.obj y) ≫
            (Q.map g.op.toLoc).toFunctor.map ((θ f.op.toLoc).hom.app y) ≫
            (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((Gc c).obj y) :=
        D.naturality_comp f g y
      have hq : (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((Gc c).obj y) ≫
          (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((Gc c).obj y) = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app _ _
      change _ = (θ (f.op.toLoc ≫ g.op.toLoc)).hom.app y ≫
        (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((Gc c).obj y)
      rw [h0]
      simp only [Category.assoc]
      erw [hq, Category.comp_id]
      rfl }

end LinearPicardPullbackData

end HodgeAtoms.Stack

end
