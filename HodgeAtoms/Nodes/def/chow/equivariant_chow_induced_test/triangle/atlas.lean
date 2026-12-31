module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.marked.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

/-- Pulling a quotient evaluation back to the marked atlas gives the
underlying map of the cocone. -/
theorem quotientEvaluation_atlas_comp (Z : FppfSliceStack S)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    let D := StackOver.ofSliceMap hPA.1 Z.property.1 hPA.2 Z.property.2 d
    Nonempty (@Iso ((OnBase X).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor) _
      ((stackActionQuotientAtlasMap G X A).left ≫ D.left)
      (coherentActionUnderlyingMap G X A Z (trivialCoherentAction (yonedaGrp.obj G) Z.val) c).left) := by
  dsimp only
  rw [coherentActionUnderlyingMap_eq]
  obtain ⟨qA, hqA⟩ := exists_identityEvaluationCocone_concrete G X A
  obtain ⟨i⟩ := quotientEvaluation_coconeIso G (X := X) (A := A) qA hqA Z c d hd
  let PA := stackActionQuotientSlicePresentation G X A
  let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
  let J : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ
      LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) :=
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let P : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ
      LocallyDiscrete (Over S)ᵒᵖ :=
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
  let eA : J.comp A.action = X.val := A.restrict
  let ePA : J.comp (P.comp PA.1) = PA.1 := identityLabelProjection G PA.1
  let eQ : J.comp (P.comp Z.val) = Z.val := identityLabelProjection G Z.val
  let jA : X.val ⟶ PA.1 := Eq.mp
    (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eA ePA)
    (J.whiskerLeft qA)
  let kA : StackOver.Hom (OnBase X) (stackActionQuotient G X A) :=
    StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 jA
  let D := StackOver.ofSliceMap hPA.1 Z.property.1 hPA.2 Z.property.2 d
  let jQ : X.val ⟶ Z.val :=
    eA ▸ eQ ▸ (J.whiskerLeft c)
  have transport2_eq : ∀ {C1 C2 D1 D2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (eC : C1 = C2) (eD : D1 = D2) (x : C1 ⟶ D1),
      Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eD) x =
        eC ▸ eD ▸ x := by
    intro C1 C2 D1 D2 eC eD x
    cases eC; cases eD; rfl
  have transport_comp : ∀ {C1 C2 D1 D2 E1 E2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (eC : C1 = C2) (eD : D1 = D2) (eE : E1 = E2) (f : C1 ⟶ D1) (g : D1 ⟶ E1),
      Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eE) (f ≫ g) =
        Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eD) f ≫
        Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eD eE) g := by
    intro C1 C2 D1 D2 E1 E2 eC eD eE f g
    cases eC; cases eD; cases eE; rfl
  have iso_cast : ∀ {C1 C2 D1 D2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (eC : C1 = C2) (eD : D1 = D2) {f g : C1 ⟶ D1} (e : f ≅ g),
      Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eD) f ≅
        Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eC eD) g := by
    intro C1 C2 D1 D2 eC eD f g e
    cases eC; cases eD; exact e
  have cast_app : ∀ {F1 F2 H1 H2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (e1 : F1 = F2) (e2 : H1 = H2) (γ : F1 ⟶ H1) (a : LocallyDiscrete (Over S)ᵒᵖ),
      HEq ((Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) e1 e2) γ).app a)
        (γ.app a) := by
    intro F1 F2 H1 H2 e1 e2 γ a
    cases e1; cases e2; rfl
  have cast_nat : ∀ {F1 F2 H1 H2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (e1 : F1 = F2) (e2 : H1 = H2) (γ : F1 ⟶ H1)
      {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      HEq ((Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) e1 e2) γ).naturality f)
        (γ.naturality f) := by
    intro F1 F2 H1 H2 e1 e2 γ a b f
    cases e1; cases e2; rfl
  let α : J.comp A.action ⟶ J.comp (P.comp PA.1) := J.whiskerLeft qA
  let γ : J.comp (P.comp PA.1) ⟶ J.comp (P.comp Z.val) :=
    J.whiskerLeft (P.whiskerLeft d)
  let β : J.comp A.action ⟶ J.comp (P.comp Z.val) := J.whiskerLeft c
  have hγ_eq : Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) ePA eQ) γ = d := by
    apply strongTrans_ext_heq
    · intro a
      apply eq_of_heq
      exact (cast_app ePA eQ γ a).trans (HEq.rfl : HEq (γ.app a) (d.app a))
    · intro a b f
      exact (cast_nat ePA eQ γ f).trans (HEq.rfl : HEq (γ.naturality f) (d.naturality f))
  let whiskLeftIso : J.whiskerLeft (qA ≫ P.whiskerLeft d) ≅ J.whiskerLeft c :=
    { hom := Pseudofunctor.whiskerLeft₂ J i.hom
      inv := Pseudofunctor.whiskerLeft₂ J i.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, i.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, i.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  let eJ : α ≫ γ ≅ β :=
    (Pseudofunctor.whiskerLeftComp J qA (P.whiskerLeft d)).symm ≪≫ whiskLeftIso
  have eJ_cast : Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eA eQ) (α ≫ γ) ≅
      Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eA eQ) β :=
    iso_cast eA eQ eJ
  have hcomp : Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eA eQ) (α ≫ γ) =
      jA ≫ d := by
    rw [transport_comp eA ePA eQ α γ, hγ_eq]
  have hβ_eq : Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D) eA eQ) β = jQ :=
    transport2_eq eA eQ β
  have e_slice : Nonempty (jA ≫ d ≅ jQ) :=
    ⟨(eqToIso hcomp).symm ≪≫ eJ_cast ≪≫ eqToIso hβ_eq⟩
  obtain ⟨e_slice⟩ := e_slice
  obtain ⟨e_iso⟩ := StackOver.ofSliceMap_iso_of_iso X.property.1 Z.property.1
    X.property.2 Z.property.2 e_slice
  let kcomp := StackOver.ofSliceMapComp X.property.1 hPA.1 Z.property.1
    X.property.2 hPA.2 Z.property.2
    jA d (jA ≫ d) (Pseudofunctor.CoGrothendieck.mapCompIso jA d).symm (fun _ => rfl)
  obtain ⟨hm⟩ := marked_unit_evaluation_iso G X A qA hqA
  obtain ⟨hm'⟩ := StackOver.ofSliceMap_iso_of_iso X.property.1 hPA.1 X.property.2 hPA.2 hm
  obtain ⟨ha⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists X.property.1 hPA.1 X.property.2 hPA.2
    (stackActionQuotient_unit_marked_exists G X A).choose
  let a : (OnBase X).X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor :=
    (stackActionQuotientAtlasMap G X A).left
  let b : (OnBase X).X.toSchPseudofunctor ⟶ (stackActionQuotient G X A).X.toSchPseudofunctor := kA.left
  let f : (stackActionQuotient G X A).X.toSchPseudofunctor ⟶ (OnBase Z).X.toSchPseudofunctor := D.left
  have hb : a ≅ b := ha.symm ≪≫ hm'.symm
  exact ⟨Bicategory.whiskerRightIso hb f ≪≫ kcomp ≪≫ e_iso⟩

end HodgeAtoms.Stack
