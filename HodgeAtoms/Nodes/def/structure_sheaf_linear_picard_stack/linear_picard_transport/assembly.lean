module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.data
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.fibre_axioms
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.restriction_axioms

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe v u v' u' w

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (M : StructureSheafLinearPicardStack J O Q)
  (G : Pseudofunctor.StrongTrans P Q)
  (hG : ∀ c : C, ((G.app ⟨op c⟩).toFunctor).IsEquivalence)
  (hPgroup : ∀ c : C, IsGroupoid (P.obj ⟨op c⟩))
  (hPstack : P.IsStack J)

include M G hG hPgroup hPstack in
/-- Transport of a structure-sheaf-linear Picard stack along a fibrewise
equivalence of pseudofunctors. -/
theorem linearPicardTransport :
    ∃ L : StructureSheafLinearPicardStack J O P,
      ∃ picardModel : PicardStackMorphism P Q
          (fun z => L.monoidal z.as.unop)
          (fun z => M.monoidal z.as.unop)
          (fun z => L.symmetric z.as.unop)
          (fun z => M.symmetric z.as.unop)
          (fun f => L.restrictionMonoidal f)
          (fun f => M.restrictionMonoidal f),
        picardModel.toStrongTrans = G ∧
        (∀ c : C, (picardModel.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
        ∃ scalarModel : PicardStackScalarCompatibility L M picardModel,
          (∀ (c : C) (s : O.obj.obj (op c)),
            letI := L.monoidal c
            letI := M.monoidal c
            letI := L.symmetric c
            letI := M.symmetric c
            letI := picardModel.braided ⟨op c⟩
            letI := L.scalarMonoidal c s
            letI := M.scalarMonoidal c s
            CategoryTheory.NatTrans.IsMonoidal ((scalarModel.scalarIso c s).hom)) ∧
          ∀ (c : C) (s t : O.obj.obj (op c)) (x : P.obj ⟨op c⟩),
            letI := L.monoidal c
            letI : CategoryTheory.MonoidalCategory _ := M.monoidal c
            letI := L.symmetric c
            letI := M.symmetric c
            let Gc := (picardModel.toStrongTrans.app ⟨op c⟩).toFunctor
            letI := picardModel.braided ⟨op c⟩
            (scalarModel.scalarIso c (s + t)).hom.app x ≫
                (M.scalarAdd c s t).hom.app (Gc.obj x) =
              Gc.map ((L.scalarAdd c s t).hom.app x) ≫
                CategoryTheory.Functor.OplaxMonoidal.δ Gc _ _ ≫
                CategoryTheory.MonoidalCategory.tensorHom
                  ((scalarModel.scalarIso c s).hom.app x)
                  ((scalarModel.scalarIso c t).hom.app x)  := by
  classical
  haveI hGc : ∀ c : C, ((G.app ⟨op c⟩).toFunctor).IsEquivalence := hG
  -- the fibres of `P` carry the structure transported along inverses of `G`
  let qc : ∀ c : C, Q.obj ⟨op c⟩ ≌ P.obj ⟨op c⟩ := fun c =>
    ((G.app ⟨op c⟩).toFunctor).asEquivalence.symm
  letI monM : ∀ c : C, MonoidalCategory (Q.obj ⟨op c⟩) := M.monoidal
  letI symM : ∀ c : C, SymmetricCategory (Q.obj ⟨op c⟩) := M.symmetric
  letI monP : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩) := fun c => Monoidal.transport (qc c)
  letI symP : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩) := fun c =>
    Monoidal.Transported.instSymmetricCategory (qc c)
  let Gc : ∀ c : C, P.obj ⟨op c⟩ ⥤ Q.obj ⟨op c⟩ := fun c => (G.app ⟨op c⟩).toFunctor
  let Hc : ∀ c : C, Q.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩ := fun c => (qc c).functor
  haveI hGcE : ∀ c : C, (Gc c).IsEquivalence := hG
  let GcB : ∀ c : C, (Gc c).Braided := fun c =>
    (inferInstance : (Monoidal.equivalenceTransported (qc c)).inverse.Braided)
  letI GcM : ∀ c : C, (Gc c).Monoidal := fun c => (GcB c).toMonoidal
  letI HcM : ∀ c : C, (Hc c).Monoidal := fun c =>
    (inferInstance : (Monoidal.equivalenceTransported (qc c)).functor.Monoidal)
  obtain ⟨u, hu⟩ : ∃ u : ∀ c : C, Hc c ⋙ Gc c ≅ 𝟭 (Q.obj ⟨op c⟩),
      ∀ c, NatTrans.IsMonoidal (u c).hom := by
    refine ⟨fun c => (qc c).unitIso.symm, fun c => ?_⟩
    haveI : NatTrans.IsMonoidal (Monoidal.equivalenceTransported (qc c)).unitIso.hom :=
      (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported (qc c)).unit)
    exact (inferInstance : NatTrans.IsMonoidal
      (Monoidal.equivalenceTransported (qc c)).unitIso.inv)
  -- the scalar functors; `M` has two monoidal structures on each, one bundled in `scalarBraided`
  let scalarP : ∀ c : C, O.obj.obj (op c) → (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩) := fun c s =>
    (Gc c ⋙ M.scalar c s) ⋙ Hc c
  let scA : ∀ (c : C) (s : O.obj.obj (op c)), (scalarP c s).Monoidal := fun c s =>
    letI := M.scalarMonoidal c s
    (inferInstance : ((Gc c ⋙ M.scalar c s) ⋙ Hc c).Monoidal)
  let scB : ∀ (c : C) (s : O.obj.obj (op c)), (scalarP c s).Braided := fun c s =>
    letI := GcB c
    letI : (Hc c).Braided :=
      (inferInstance : (Monoidal.equivalenceTransported (qc c)).functor.Braided)
    letI := M.scalarBraided c s
    (inferInstance : ((Gc c ⋙ M.scalar c s) ⋙ Hc c).Braided)
  obtain ⟨α, hαA, hαB⟩ : ∃ α : ∀ (c : C) (s : O.obj.obj (op c)),
      scalarP c s ⋙ Gc c ≅ Gc c ⋙ M.scalar c s,
      (∀ (c : C) (s : O.obj.obj (op c)),
        letI := M.scalarMonoidal c s
        letI := scA c s
        NatTrans.IsMonoidal (α c s).hom) ∧
      (∀ (c : C) (s : O.obj.obj (op c)),
        letI := (M.scalarBraided c s).toMonoidal
        letI := (scB c s).toMonoidal
        NatTrans.IsMonoidal (α c s).hom) := by
    refine ⟨fun c s => Functor.associator (Gc c ⋙ M.scalar c s) (Hc c) (Gc c) ≪≫
      Functor.isoWhiskerLeft (Gc c ⋙ M.scalar c s) (u c) ≪≫
      Functor.rightUnitor (Gc c ⋙ M.scalar c s), fun c s => ?_, fun c s => ?_⟩
    · letI := M.scalarMonoidal c s
      haveI := hu c
      exact isMonoidal_scalarComparison (Gc c) (M.scalar c s) (Hc c) (u c)
    · letI := (M.scalarBraided c s).toMonoidal
      haveI := hu c
      exact isMonoidal_scalarComparison (Gc c) (M.scalar c s) (Hc c) (u c)
  -- the four scalar comparisons
  obtain ⟨mulS, hmul, hmulm⟩ : ∃ mulS : ∀ (c : C) (s t : O.obj.obj (op c)),
      scalarP c (s * t) ≅ scalarP c t ⋙ scalarP c s,
      (∀ c s t x, (Gc c).map ((mulS c s t).hom.app x) =
        (α c (s * t)).hom.app x ≫ (M.scalarMul c s t).hom.app ((Gc c).obj x) ≫
          (M.scalar c s).map ((α c t).inv.app x) ≫ (α c s).inv.app ((scalarP c t).obj x)) ∧
      ∀ (c : C) (s t : O.obj.obj (op c)),
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
        letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
        NatTrans.IsMonoidal (mulS c s t).hom := by
    refine ⟨fun c s t => transportMul (Gc c) (α c s) (α c t) (α c (s * t)) (M.scalarMul c s t),
      fun c s t x => transportMul_map _ _ _ _ _ x, fun c s t => ?_⟩
    letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
    letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
    haveI := hαB c s
    haveI := hαB c t
    haveI := hαB c (s * t)
    haveI := M.scalarMulMonoidal c s t
    exact transportMul_isMonoidal (Gc c) (α c s) (α c t) (α c (s * t)) (M.scalarMul c s t)
  obtain ⟨addS, hadd⟩ : ∃ addS : ∀ (c : C) (s t : O.obj.obj (op c)),
      scalarP c (s + t) ≅ scalarP c s ⊗ scalarP c t,
      ∀ c s t x, (Gc c).map ((addS c s t).hom.app x) =
        (α c (s + t)).hom.app x ≫ (M.scalarAdd c s t).hom.app ((Gc c).obj x) ≫
          ((α c s).inv.app x ⊗ₘ (α c t).inv.app x) ≫
          Functor.LaxMonoidal.μ (Gc c) ((scalarP c s).obj x) ((scalarP c t).obj x) :=
    ⟨fun c s t => transportAdd (Gc c) (α c (s + t)) (α c s) (α c t) (M.scalarAdd c s t),
      fun _ _ _ x => transportAdd_map _ _ _ _ _ x⟩
  obtain ⟨oneS, hone, honem⟩ : ∃ oneS : ∀ c : C, scalarP c 1 ≅ 𝟭 (P.obj ⟨op c⟩),
      (∀ c x, (Gc c).map ((oneS c).hom.app x) =
        (α c 1).hom.app x ≫ (M.scalarOne c).hom.app ((Gc c).obj x)) ∧
      ∀ c : C,
        letI := (M.scalarBraided c 1).toMonoidal
        letI := (scB c 1).toMonoidal
        NatTrans.IsMonoidal (oneS c).hom := by
    refine ⟨fun c => transportOne (Gc c) (α c 1) (M.scalarOne c),
      fun c x => transportOne_map _ _ _ x, fun c => ?_⟩
    letI := (M.scalarBraided c 1).toMonoidal
    letI := (scB c 1).toMonoidal
    haveI := hαB c 1
    haveI := M.scalarOneMonoidal c
    exact transportOne_isMonoidal (Gc c) (α c 1) (M.scalarOne c)
  obtain ⟨zeroS, hzero⟩ : ∃ zeroS : ∀ c : C,
      scalarP c 0 ≅ 𝟙_ (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩),
      ∀ c x, (Gc c).map ((zeroS c).hom.app x) =
        (α c 0).hom.app x ≫ (M.scalarZero c).hom.app ((Gc c).obj x) ≫
          Functor.LaxMonoidal.ε (Gc c) :=
    ⟨fun c => transportZero (Gc c) (α c 0) (M.scalarZero c),
      fun _ x => transportZero_map _ _ _ x⟩
  -- the restriction functors
  letI MresM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (Q.map f).toFunctor.Monoidal :=
    fun f => M.restrictionMonoidal f
  let θ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
      (P.map f).toFunctor ⋙ Gc Y.as.unop ≅ Gc X.as.unop ⋙ (Q.map f).toFunctor :=
    fun f => Cat.Hom.toNatIso (G.naturality f)
  letI resM : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (P.map f).toFunctor.Monoidal :=
    fun {X Y} f =>
      monoidalOfSquare (Monoidal.equivalenceTransported (qc Y.as.unop)).symm
        (P.map f).toFunctor (θ f)
  have hθ : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), NatTrans.IsMonoidal (θ f).hom :=
    fun {X Y} f =>
      monoidalOfSquare_isMonoidal (Monoidal.equivalenceTransported (qc Y.as.unop)).symm
        (P.map f).toFunctor (θ f)
  have hθ' : ∀ {c d : C} (f : d ⟶ c), NatTrans.IsMonoidal
      (show (P.map f.op.toLoc).toFunctor ⋙ Gc d ⟶ Gc c ⋙ (Q.map f.op.toLoc).toFunctor
        from (θ f.op.toLoc).hom) :=
    fun f => hθ f.op.toLoc
  have hresId : ∀ c : C, NatTrans.IsMonoidal
      (show (P.map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶ 𝟭 (P.obj ⟨op c⟩)
        from (P.mapId ⟨op c⟩).hom.toNatTrans) := by
    intro c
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
        Pseudofunctor.StrongTrans.naturality_id_hom_app G ⟨op c⟩ x
      change (Gc c).map (p.app x) =
        (θ (𝟙 (LocallyDiscrete.mk (op c)))).hom.app x ≫ q.app ((Gc c).obj x) ≫ 𝟙 _ ≫ 𝟙 _
      rw [h0, Category.comp_id, Category.comp_id, Category.assoc]
      simp [q, Cat.Hom.inv_hom_id_toNatTrans_app]
    have : NatTrans.IsMonoidal (Functor.whiskerRight p (Gc c)) := by
      rw [h]
      infer_instance
    exact isMonoidal_of_whiskerRight p (Gc c) this
  have hresComp : ∀ {c d e : C} (f : d ⟶ c) (g : e ⟶ d), NatTrans.IsMonoidal
      (show (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor
        from (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans) := by
    intro c d e f g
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
        Pseudofunctor.StrongTrans.naturality_comp_hom_app G f.op.toLoc g.op.toLoc x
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
  -- the restriction comparisons of the scalars
  obtain ⟨resS, hres, hresm⟩ : ∃ resS : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)),
      scalarP c s ⋙ (P.map f.op.toLoc).toFunctor ≅
        (P.map f.op.toLoc).toFunctor ⋙ scalarP d (O.obj.map f.op s),
      (∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩),
        (Gc d).map ((resS f s).hom.app x) =
          (θ f.op.toLoc).hom.app ((scalarP c s).obj x) ≫
            (Q.map f.op.toLoc).toFunctor.map ((α c s).hom.app x) ≫
            (M.scalarRestriction f s).hom.app ((Gc c).obj x) ≫
            (M.scalar d (O.obj.map f.op s)).map ((θ f.op.toLoc).inv.app x) ≫
            (α d (O.obj.map f.op s)).inv.app ((P.map f.op.toLoc).toFunctor.obj x)) ∧
      ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)),
        letI := (M.scalarBraided c s).toMonoidal
        letI := (scB c s).toMonoidal
        letI := (M.scalarBraided d (O.obj.map f.op s)).toMonoidal
        letI := (scB d (O.obj.map f.op s)).toMonoidal
        NatTrans.IsMonoidal (resS f s).hom := by
    refine ⟨fun {c d} f s => transportRestriction (Gc c) (Gc d) (θ f.op.toLoc) (α c s)
        (α d (O.obj.map f.op s)) (M.scalarRestriction f s),
      fun {c d} f s x => transportRestriction_map _ _ _ _ _ _ x, fun {c d} f s => ?_⟩
    letI := (M.scalarBraided c s).toMonoidal
    letI := (scB c s).toMonoidal
    letI := (M.scalarBraided d (O.obj.map f.op s)).toMonoidal
    letI := (scB d (O.obj.map f.op s)).toMonoidal
    haveI := hθ' f
    haveI := hαB c s
    haveI := hαB d (O.obj.map f.op s)
    haveI := M.scalarRestrictionMonoidal f s
    exact transportRestriction_isMonoidal (Gc c) (Gc d) (θ f.op.toLoc) (α c s)
      (α d (O.obj.map f.op s)) (M.scalarRestriction f s)
  have hbraid : ∀ (c : C) (X Y : P.obj ⟨op c⟩),
      Functor.LaxMonoidal.μ (Gc c) X Y ≫ (Gc c).map (β_ X Y).hom =
        (β_ ((Gc c).obj X) ((Gc c).obj Y)).hom ≫ Functor.LaxMonoidal.μ (Gc c) Y X :=
    fun c X Y => (GcB c).braided X Y
  let L : StructureSheafLinearPicardStack J O P :=
    { groupoid := hPgroup
      isStack := hPstack
      monoidal := monP
      symmetric := symP
      tensorInvertible := fun c x => by
        obtain ⟨a, ⟨i⟩⟩ := M.tensorInvertible c ((Gc c).obj x)
        exact ⟨(Hc c).obj a, ⟨(Gc c).preimageIso
          ((Functor.Monoidal.μIso (Gc c) x ((Hc c).obj a)).symm ≪≫
            tensorIso (Iso.refl ((Gc c).obj x)) ((qc c).unitIso.symm.app a) ≪≫ i ≪≫
            Functor.Monoidal.εIso (Gc c))⟩⟩
      restrictionMonoidal := fun f => resM f
      restrictionIdMonoidal := hresId
      restrictionCompMonoidal := fun f g => hresComp f g
      scalar := scalarP
      scalarMonoidal := scA
      scalarBraided := scB
      scalarMul := mulS
      scalarAdd := addS
      scalarOne := oneS
      scalarZero := zeroS
      scalarMulMonoidal := hmulm
      scalarOneMonoidal := honem
      scalarAdd_unit := fun c s t => by
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
        letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
        haveI := hαB c
        exact transport_scalarAdd_unit (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c)
          (M.scalarAdd_unit c) s t
      scalarAdd_tensor := fun c s t x y => by
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
        letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
        haveI := hαB c
        exact transport_scalarAdd_tensor (Gc c) (α c) (addS c) (M.scalarAdd c) (hadd c)
          (hbraid c) (M.scalarAdd_tensor c) s t x y
      scalarZero_unit := fun c => by
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
        letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
        haveI := hαB c
        exact transport_scalarZero_unit (Gc c) (α c) (zeroS c) (M.scalarZero c) (hzero c)
          (M.scalarZero_unit c)
      scalarZero_tensor := fun c x y => by
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => (M.scalarBraided c s).toMonoidal
        letI : ∀ s, (scalarP c s).Monoidal := fun s => (scB c s).toMonoidal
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
        letI : ∀ s, (scalarP c s).Monoidal := fun s => scA c s
        haveI := hαA c
        exact transport_scalarMul_add (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (addS c)
          (M.scalarAdd c) (hadd c) (M.mul_add c) s t r x
      add_mul := fun c s t r x =>
        transport_scalarAdd_mul (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (addS c)
          (M.scalarAdd c) (hadd c) (M.add_mul c) s t r x
      mul_zero := fun c s x => by
        letI : ∀ s, (M.scalar c s).Monoidal := fun s => M.scalarMonoidal c s
        letI : ∀ s, (scalarP c s).Monoidal := fun s => scA c s
        haveI := hαA c
        exact transport_scalarMul_zero (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (zeroS c)
          (M.scalarZero c) (hzero c) (M.mul_zero c) s x
      zero_mul := fun c s x =>
        transport_scalarZero_mul (Gc c) (α c) (mulS c) (M.scalarMul c) (hmul c) (zeroS c)
          (M.scalarZero c) (hzero c) (M.zero_mul c) s x
      scalarRestriction := fun f s => resS f s
      scalarRestrictionMonoidal := fun f s => hresm f s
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
          Pseudofunctor.StrongTrans.naturality_id_hom_app G ⟨op c⟩ y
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
          Pseudofunctor.StrongTrans.naturality_comp_hom_app G f.op.toLoc g.op.toLoc y
        have hq : (Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((Gc c).obj y) ≫
            (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((Gc c).obj y) = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        change _ = (θ (f.op.toLoc ≫ g.op.toLoc)).hom.app y ≫
          (Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((Gc c).obj y)
        rw [h0]
        simp only [Category.assoc]
        erw [hq, Category.comp_id]
        rfl }
  let picardModel : PicardStackMorphism P Q
      (fun z => L.monoidal z.as.unop) (fun z => M.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => M.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => M.restrictionMonoidal f) :=
    { toStrongTrans := G
      braided := fun X => GcB X.as.unop
      naturalityMonoidal := fun f => hθ f }
  let scalarModel : PicardStackScalarCompatibility L M picardModel :=
    { scalarIso := α
      restriction := fun {c d} f s p => by
        change (Gc d).map ((resS f s).hom.app p) ≫
            (α d (O.obj.map f.op s)).hom.app ((P.map f.op.toLoc).toFunctor.obj p) ≫
            (M.scalar d (O.obj.map f.op s)).map ((θ f.op.toLoc).hom.app p) =
          (θ f.op.toLoc).hom.app ((scalarP c s).obj p) ≫
            (Q.map f.op.toLoc).toFunctor.map ((α c s).hom.app p) ≫
            (M.scalarRestriction f s).hom.app ((Gc c).obj p)
        rw [hres]
        simp [← Functor.map_comp]
      one := fun c p => (hone c p).symm
      zero := fun c p => by
        change (α c 0).hom.app p ≫ (M.scalarZero c).hom.app ((Gc c).obj p) =
          (Gc c).map ((zeroS c).hom.app p) ≫ Functor.OplaxMonoidal.η (Gc c)
        rw [hzero]
        simp only [Category.assoc]
        erw [Functor.Monoidal.ε_η, Category.comp_id]
      mul := fun c s t p => by
        change (α c (s * t)).hom.app p ≫ (M.scalarMul c s t).hom.app ((Gc c).obj p) =
          (Gc c).map ((mulS c s t).hom.app p) ≫
            (α c s).hom.app ((scalarP c t).obj p) ≫ (M.scalar c s).map ((α c t).hom.app p)
        rw [hmul]
        simp [← Functor.map_comp]
      scalarOnUnit := fun c s => by
        letI := M.scalarMonoidal c s
        letI := scA c s
        haveI := hαA c s
        exact unit_comparison (Gc c) (α c s) }
  refine ⟨L, picardModel, rfl, hG, scalarModel, fun c s => hαA c s, fun c s t x => ?_⟩
  change (α c (s + t)).hom.app x ≫ (M.scalarAdd c s t).hom.app ((Gc c).obj x) =
    (Gc c).map ((addS c s t).hom.app x) ≫
      Functor.OplaxMonoidal.δ (Gc c) ((scalarP c s).obj x) ((scalarP c t).obj x) ≫
      ((α c s).hom.app x ⊗ₘ (α c t).hom.app x)
  rw [hadd]
  simp

end HodgeAtoms.Stack

end
