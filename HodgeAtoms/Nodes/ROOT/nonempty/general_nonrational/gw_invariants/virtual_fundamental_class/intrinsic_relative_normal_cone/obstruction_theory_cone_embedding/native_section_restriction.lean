module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

open Pseudofunctor.CoGrothendieck (ι)

theorem nativeLift_sectionIso {Base : Scheme.{0}}
    {Y N V : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y} {πV : StackInGroupoids.Hom V Y}
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) (σ : φ ≫ πV ≅ πN)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) :
    ∃ i : scalarSectionOnTest πN p T s ⋙ atTest(HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ, T) ≅
        atTest(φ, T) ⋙ scalarSectionOnTest πV p T s,
      ∀ z, (i.hom.app z).snd = 𝟙 (atTest(φ, T).obj z) := by
  let e := HodgeAtoms.actionDomainMapSectionIso (πX := p) φ σ T s
  have he := HodgeAtoms.actionDomainMapSectionIso_hom_snd (πX := p) φ σ T s
  refine ⟨NatIso.ofComponents e ?_, he⟩
  intro x y k
  have ext : ∀ {a b : (actionDomain Y V πV p).obj ⟨op T⟩} (i j : a ⟶ b),
      i.snd = j.snd → i = j := by
    intro a b i j hij
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · exact Discrete.hom_eq (X := _) (Y := _)
      · apply (cancel_mono b.iso.hom).mp
        exact i.w.trans ((congrArg (fun t => a.iso.hom ≫ atTest(πV, T).map t) hij).trans j.w.symm)
    · exact hij
  apply ext
  change atTest(φ, T).map k ≫ (e y).hom.snd = (e x).hom.snd ≫ atTest(φ, T).map k
  unfold e
  erw [he y, he x, Category.id_comp, Category.comp_id]

theorem nativeLift_sectionImage {N V D E : Type*} [Category* N] [Category* V]
    [Category* D] [Category* E] (a : D ⥤ N) (b : E ⥤ V) (f : N ⥤ V) (g : D ⥤ E)
    (u : N ⥤ D) (v : V ⥤ E) (γ : a ⋙ f ≅ g ⋙ b) (i : u ⋙ g ≅ f ⋙ v) :
    ∃ m : (u ⋙ a) ⋙ f ≅ f ⋙ v ⋙ b,
      ∀ z, m.hom.app z = γ.hom.app (u.obj z) ≫ b.map (i.hom.app z) := by
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft u γ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i b ≪≫
    Functor.associator _ _ _, fun z => ?_⟩
  simp

theorem nativeLift_sectionTotal {D E V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {a : D ⟶ V} (g : D ⟶ E) (b : E ⟶ V) (γ : a ≅ g ≫ b)
    (T : Scheme.{0}) (x : D.obj ⟨op T⟩) {y : E.obj ⟨op T⟩}
    (k : atTest(g, T).obj x ≅ y)
    (m : atTest(a, T).obj x ⟶ atTest(b, T).obj y)
    (hm : m = (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)).hom.app x ≫ atTest(b, T).map k.hom) :
    (ι V T).map m = (totalModificationComponent γ ((ι D T).obj x)).hom ≫
      (map b).map ((ι E T).mapIso k).hom := by
  subst m
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.mapIso_hom, coGrothendieck_map_ι_map]
  rfl

theorem nativeLift_sectionProjection {Base : Scheme.{0}}
    {Y N V : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y} {πV : StackInGroupoids.Hom V Y}
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) (σ : φ ≫ πV ≅ πN)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(N, T))
    (k : atTest(HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ, T).obj
        ((scalarSectionOnTest πN p T s).obj z) ≅
      (scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z))
    (hk : k.hom.snd = 𝟙 (atTest(φ, T).obj z)) :
    let qV := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)
    qV.map ((ι (actionDomain Y V πV p) T).mapIso k).hom =
      𝟙 ((ι V.toSchPseudofunctor T).obj (atTest(φ, T).obj z)) := by
  intro qV
  unfold qV
  erw [CategoryTheory.Functor.mapIso_hom, coGrothendieck_map_ι_map]
  change (ι V.toSchPseudofunctor T).map k.hom.snd = _
  exact (congrArg (ι V.toSchPseudofunctor T).map hk).trans
    ((ι V.toSchPseudofunctor T).map_id _)

set_option cleanup.letToHave false in
theorem nativeLift_atScalar {Base : Scheme.{0}}
    {Y N V : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y} {πV : StackInGroupoids.Hom V Y}
    (A : PointedContractingA1Action Y N πN p)
    (B : PointedContractingA1Action Y V πV p)
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) (σ : φ ≫ πV ≅ πN)
    (γ : A.action ≫ φ ≅ HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ ≫ B.action) :
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let qV := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)
  ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), ∃ actMod :
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s,
    ∀ (z : fibre(N, T)),
      let x := (ι (actionDomain Y N πN p) T).obj ((scalarSectionOnTest πN p T s).obj z)
      let y := (ι (actionDomain Y V πV p) T).obj
        ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z))
      ∃ k : (map g).obj x ≅ y, HEq (qV.map k.hom) (𝟙 ((ι V.toSchPseudofunctor T).obj (atTest(φ, T).obj z))) ∧
        (ι V.toSchPseudofunctor T).map (actMod.hom.app z) =
          (totalModificationComponent γ x).hom ≫ (map B.action).map k.hom := by
  intro g qV
  intro T
  intro s
  obtain ⟨i, hi⟩ := nativeLift_sectionIso (p := p) φ σ T s
  obtain ⟨m, hm⟩ := nativeLift_sectionImage atTest(A.action, T) atTest(B.action, T)
    atTest(φ, T) atTest(g, T) (scalarSectionOnTest πN p T s) (scalarSectionOnTest πV p T s)
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)) i
  refine ⟨m, ?_⟩
  intro z x y
  exact ⟨(ι (actionDomain Y V πV p) T).mapIso (i.app z),
    heq_of_eq (nativeLift_sectionProjection (p := p) φ σ T s z (i.app z) (hi z)),
    nativeLift_sectionTotal g B.action γ T _ (i.app z) _ (hm z)⟩

end HodgeAtoms.Stack
