module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_assoc
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_unit

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

section Abstract

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w})
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}) (D : ScalarAction O P)

/-- The diagram on the Grothendieck construction of the section monoids given by a scalar
action: restrict along the base of a morphism, then scale by its fibre. -/
def scalarActionDiagram : Pseudofunctor (LocallyDiscrete (scalarActionGroth O)) Cat.{v₁, u₁} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => P.obj ⟨op X.base.unop⟩)
    (fun F => (scalarActionT O P D F).toCatHom)
    (fun X => Cat.Hom.isoMk (scalarActionTid O P D X))
    (fun F G => Cat.Hom.isoMk (scalarActionTcomp O P D F G))
    (fun f g h => scalarActionDiagram_assoc O P D f g h)
    (fun f => scalarActionDiagram_left O P D f)
    (fun f => scalarActionDiagram_right O P D f)

/-- A pseudofunctor from a locally discrete bicategory sends an invertible 2-cell to a
morphism given by an equality of objects. -/
private theorem scalarEta_map₂Iso_app {B₀ : Type*} [Category B₀]
    (Φ : Pseudofunctor (LocallyDiscrete B₀) Cat.{v₁, u₁}) {a b : LocallyDiscrete B₀}
    {f g : a ⟶ b} (e : f ≅ g) (z : Φ.obj a) :
    (Φ.map₂Iso e).hom.toNatTrans.app z =
      eqToHom (congrArg (fun h => (Φ.map h).toFunctor.obj z)
        (LocallyDiscrete.eq_of_hom e.hom)) := by
  rw [PrelaxFunctor.map₂Iso_hom, scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app]

/-- The identity law of the unit comparison, over a free morphism. -/
private theorem scalarEta_id_core {c : C} {A B : P.obj ⟨op c⟩} (q : A ⟶ B)
    (m : (D.scal c 1).obj A ⟶ (D.scal c 1).obj A) (hm : m = 𝟙 _)
    (t : (D.scal c 1).obj A ⟶ B)
    (ht : t = (D.scal c 1).map q ≫ 𝟙 _ ≫ (D.one c).hom.app B) :
    (𝟙 _ ≫ (D.one c).hom.app A ≫ 𝟙 _ ≫ 𝟙 _) ≫ q = (m ≫ t) ≫ 𝟙 _ ≫ 𝟙 _ := by
  subst hm ht
  have h := (D.one c).hom.naturality q
  simp only [Functor.id_map] at h
  simp only [Category.id_comp, Category.comp_id]
  exact h.symm

/-- The composition law of the unit comparison, over a free morphism. -/
private theorem scalarEta_comp_core {c₁ c₂ : C} (g : c₂ ⟶ c₁) (y : P.obj ⟨op c₁⟩)
    {Z : P.obj ⟨op c₂⟩} (k : Z ⟶ (scalarActionRestr P g).obj y) (a : O.obj (op c₂))
    (ha : a = 1 * O.map g.op 1)
    (m : (D.scal c₂ 1).obj Z ⟶ (D.scal c₂ a).obj Z)
    (hm : m = eqToHom (congrArg (fun u => (D.scal c₂ u).obj Z)
      (show (1 : O.obj (op c₂)) = a by rw [ha, map_one, _root_.one_mul])))
    (t : (D.scal c₂ a).obj Z ⟶
      (D.scal c₂ 1).obj ((scalarActionRestr P g).obj ((D.scal c₁ 1).obj y)))
    (ht : t = eqToHom (congrArg (fun u => (D.scal c₂ u).obj Z) ha) ≫
      (D.scal c₂ (1 * O.map g.op 1)).map k ≫ 𝟙 _ ≫
      (D.mul c₂ 1 (O.map g.op 1)).hom.app ((scalarActionRestr P g).obj y) ≫ 𝟙 _ ≫
      (D.scal c₂ 1).map ((D.rho g 1).inv.app y) ≫ 𝟙 _ ≫ 𝟙 _) :
    (𝟙 _ ≫ (D.one c₂).hom.app Z ≫ 𝟙 _ ≫ 𝟙 _) ≫ k =
      (m ≫ t) ≫ 𝟙 _ ≫
        (𝟙 _ ≫ (D.one c₂).hom.app ((scalarActionRestr P g).obj ((D.scal c₁ 1).obj y)) ≫
          𝟙 _ ≫ 𝟙 _) ≫
        𝟙 _ ≫ (scalarActionRestr P g).map (𝟙 _ ≫ (D.one c₁).hom.app y ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ := by
  subst hm ht
  subst ha
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hnat := (D.one c₂).hom.naturality ((D.rho g 1).inv.app y)
  simp only [Functor.id_map] at hnat
  have hrho : (D.rho g 1).inv.app y ≫ (scalarActionRestr P g).map ((D.one c₁).hom.app y) =
      eqToHom (congrArg (fun z => (D.scal c₂ z).obj ((scalarActionRestr P g).obj y))
        (map_one (O.map g.op).hom)) ≫ (D.one c₂).hom.app ((scalarActionRestr P g).obj y) := by
    rw [← D.rho_one g y, Iso.inv_hom_id_app_assoc]
  have hslide : ∀ {u v : O.obj (op c₂)} (h : u = v),
      (D.scal c₂ u).map k ≫
          eqToHom (congrArg (fun z => (D.scal c₂ z).obj ((scalarActionRestr P g).obj y)) h) =
        eqToHom (congrArg (fun z => (D.scal c₂ z).obj Z) h) ≫ (D.scal c₂ v).map k := by
    intro u v h
    subst h
    simp
  have hk := (D.one c₂).hom.naturality k
  simp only [Functor.id_map] at hk
  rw [reassoc_of% hnat, reassoc_of% (D.one_mul c₂ (O.map g.op 1) ((scalarActionRestr P g).obj y)),
    hrho, eqToHom_trans_assoc, eqToHom_trans_assoc,
    reassoc_of% (hslide (u := 1 * O.map g.op 1) (v := 1)
      (by rw [_root_.one_mul]; exact map_one (O.map g.op).hom)),
    hk, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Abstract

section Concrete

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) (d : Arrow (SheafOfModules.{w} O))

/-- The action of sections of `O`, by pushforward along multiplication, on the quotient
stack of an arrow of sheaves of modules. -/
def moduleScalarAction : ScalarAction O.obj
    (abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map d.hom)) where
  scal c s := moduleScalar d.hom c s
  mul c s t := moduleScalarMul d.hom c s t
  one c := moduleScalarOne d.hom c
  rho f s := scalarRestrictionIso d.hom f s
  mul_assoc c := (scalar_ring_laws_aux J O d c).1
  one_mul c := (scalar_ring_laws_aux J O d c).2.1
  mul_one c := (scalar_ring_laws_aux J O d c).2.2
  rho_mul f s t x := (rho_laws_aux J O d).1 _ _ f s t x
  rho_one f x := (rho_laws_aux J O d).2.1 _ _ f x
  rho_id c s x := (rho_laws_aux J O d).2.2.1 c s x
  rho_comp f g s x := (rho_laws_aux J O d).2.2.2 _ _ _ f g s x

/-- The Picard stack diagram of the scalar action of an arrow of sheaves of modules. -/
def scalarDiagram : PicardStackDiagram (Grothendieck (scalarMonoids O.obj)) where
  diagram := scalarActionDiagram O.obj _ (moduleScalarAction J O d)
  monoidal X := quotientPicardMonoidal J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
    ⟨op X.as.base.unop⟩
  symmetric X := quotientPicardSymmetric J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
    ⟨op X.as.base.unop⟩

/-- The strong monoidal structures on the transitions of the scalar diagram. -/
def scalarDiagramTransition : (scalarDiagram J O d).Transition := by
  intro X Y f
  letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d.hom)) c
  letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
    fun c s => scalarChosenBraided d.hom c s
  letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
    fun g => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
      g.op.toLoc
  let t : O.obj.obj (op Y.as.base.unop) := f.as.fiber
  letI i₁ : (R J O d f.as.base.unop).Monoidal :=
    quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom)) f.as.base.toLoc
  letI i₂ : (S J O d Y.as.base.unop t).Monoidal := (scalarChosenBraided d.hom _ t).toMonoidal
  exact Functor.Monoidal.instComp (R J O d f.as.base.unop) (S J O d Y.as.base.unop t)

private theorem whisker_id_comp {B : Type*} [Bicategory B] {a b c e : B} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ e} {g' : e ⟶ c} (θ : f ≫ g ⟶ f' ≫ g') :
    Bicategory.whiskerRight (𝟙 f) g ≫ θ = θ ≫ Bicategory.whiskerLeft f' (𝟙 g') := by simp

/-- The comparison of the transition of the scalar diagram along a pure restriction with
quotient restriction: the unit comparison of the scalar action. -/
private def scalarDiagramEtaNat {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((R J O d f.as.unop ⋙ S J O d Y.as.unop 1) ⋙ 𝟭 (Q J O d Y.as.unop)) ≅
      (𝟭 (Q J O d X.as.unop) ⋙ R J O d f.as.unop) :=
  (Functor.rightUnitor _) ≪≫ (Functor.isoWhiskerLeft _ (moduleScalarOne d.hom Y.as.unop)) ≪≫
    (Functor.rightUnitor _) ≪≫ (Functor.leftUnitor _).symm

/-- The comparison from the reindexing of the scalar diagram along pure restrictions to the
quotient diagram, as a strong transformation with identity components. -/
private def scalarDiagramEtaStrong : Pseudofunctor.StrongTrans
    ((multiplicativeScalarRestrictionSection O.obj).toFunctor.toPseudofunctor.comp
      (scalarDiagram J O d).diagram)
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).diagram where
  app X := (𝟭 (Q J O d X.as.unop)).toCatHom
  naturality f := Cat.Hom.isoMk (scalarDiagramEtaNat J O d f)
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    exact whisker_id_comp _
  naturality_id := by
    intro X
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    refine scalarEta_id_core O.obj _ (moduleScalarAction J O d) (c := X.as.unop) _ _ ?hm _ ?ht
    case hm => exact scalarEta_map₂Iso_app _ _ _
    case ht =>
      exact scalarActionTid_hom_app O.obj _ (moduleScalarAction J O d) _ x
  naturality_comp := by
    intro X Y Z f g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    refine scalarEta_comp_core O.obj _ (moduleScalarAction J O d) g.as.unop
      ((scalarActionRestr (abelianQuotientStack J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) f.as.unop).obj x) _ _
      (scalarAction_fiber_comp O.obj
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor).map f.as)
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor).map g.as))
      _ ?hm _ ?ht
    case hm => exact scalarEta_map₂Iso_app _ _ _
    case ht =>
      exact scalarActionTcomp_hom_app O.obj _ (moduleScalarAction J O d)
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor).map f.as)
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor).map g.as) x

/-- The comparison from the reindexing of the scalar diagram along pure restrictions to the
quotient diagram of the underlying arrow of abelian sheaves. -/
def scalarDiagramEta :
    ((scalarDiagram J O d).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (scalarDiagramTransition J O d))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d)) where
  toStrongTrans := scalarDiagramEtaStrong J O d
  braided X := by
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
    exact (inferInstance : (𝟭 (Q J O d X.as.unop)).Braided)
  naturalityMonoidal f := by
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
      fun c s => scalarChosenBraided d.hom c s
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Monoidal :=
      fun c s => (scalarChosenBraided d.hom c s).toMonoidal
    letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
      fun g => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        g.op.toLoc
    letI : ∀ U : C, NatTrans.IsMonoidal (moduleScalarOne d.hom U).hom :=
      fun U => scalarChosenOneMonoidal d.hom U
    change NatTrans.IsMonoidal (scalarDiagramEtaNat J O d f).hom
    unfold scalarDiagramEtaNat
    simp only [Iso.trans_hom]
    have h1 : NatTrans.IsMonoidal
        (R J O d f.as.unop ⋙ S J O d _ 1).rightUnitor.hom := inferInstance
    have h2 : NatTrans.IsMonoidal
        ((R J O d f.as.unop).isoWhiskerLeft (moduleScalarOne d.hom _)).hom := by
      rw [Functor.isoWhiskerLeft_hom]
      infer_instance
    have h3 : NatTrans.IsMonoidal (R J O d f.as.unop).rightUnitor.hom := inferInstance
    have h4 : NatTrans.IsMonoidal (R J O d f.as.unop).leftUnitor.symm.hom := by
      rw [Iso.symm_hom]
      infer_instance
    have h34 := NatTrans.IsMonoidal.comp (R J O d f.as.unop).rightUnitor.hom
      (R J O d f.as.unop).leftUnitor.symm.hom
    have h234 := NatTrans.IsMonoidal.comp
      ((R J O d f.as.unop).isoWhiskerLeft (moduleScalarOne d.hom _)).hom
      ((R J O d f.as.unop).rightUnitor.hom ≫ (R J O d f.as.unop).leftUnitor.symm.hom)
    exact NatTrans.IsMonoidal.comp _ _

/-- The comparison of the scalar diagram with the quotient diagram is an equivalence. -/
theorem scalarDiagramEta_isEquivalence :
    PicardStackDiagram.IsEquivalence (scalarDiagramEta J O d) := by
  apply PicardStackDiagram.isEquivalence_of_app_isEquivalence
  intro X
  exact (inferInstance : (𝟭 (Q J O d X.as.unop)).IsEquivalence)

end Concrete

end HodgeAtoms.Stack
