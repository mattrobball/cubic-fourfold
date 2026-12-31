module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory AlgebraicGeometry

namespace HodgeAtoms.Stack

open AddMonObj

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "Act" a:arg v:arg c:arg => Limits.prod.lift v c ≫ a

local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The translation formula of a tangent action on a normal cone. -/
theorem isNormalConeTangentAction_translation {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i))
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj)
    (act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase))
    (h : IsNormalConeTangentAction i e j W d act)
    (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
    (c : T ⟶ Over.mk i.normalConeToBase) :
    (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
      j.app (op T) (Act act v c)) =
      ((PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
      (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
        j.app (op T) c) := by
  obtain ⟨-, -, -, -, -, -, _, _, -, -, -, h, -⟩ := h
  refine (h T v c).trans ?_
  have hv : ((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app (op T)
      (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).hom.app (op T) v) = v :=
    CategoryTheory.congr_fun
      (Iso.hom_inv_id_app ((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)) (op T)) v
  exact congrArg (fun x => ((PB T).map d ≫ totalSpaceDualHomEquiv W T x ≫
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
    (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from j.app (op T) c)) hv

/-- Constructor for `IsNormalConeTangentAction` from its components. -/
theorem isNormalConeTangentAction_of_components {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i))
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj)
    (act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase))
    (hemb : IsNormalConeDegreeOneEmbedding i e j)
    (hA : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      ((pullbackSectionsPresheaf U).obj (FiniteLocallyFreeSheaf.dual W)))
    (hB : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      (LinearForms i.conormal.obj (UnitModule U)))
    (hY : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      (yoneda.obj (Over.mk i.normalConeToBase)))
    (hcompat : ∀ {T T' : Over U} (u : T' ⟶ T)
      (s t : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U))
      (r : Γ(T.left, ⊤)),
      let B := LinearForms i.conormal.obj (UnitModule U)
      let bMap := fun (x : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U)) =>
        show (PB T').obj i.conormal.obj ⟶ (PB T').obj (UnitModule U) from
          B.map u.op x
      bMap (s + t) = bMap s + bMap t ∧
      bMap (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
        bMap s ≫ Scheme.Modules.globalSectionsSmul _ (u.left.appTop r))
    (hδ : ∃ δ' : (pullbackSectionsPresheaf U).obj (FiniteLocallyFreeSheaf.dual W) ⟶
        LinearForms i.conormal.obj (UnitModule U), ∀ (T : Over U)
      (v w : UnitModule T.left ⟶ (PB T).obj (FiniteLocallyFreeSheaf.dual W).obj)
      (r : Γ(T.left, ⊤)),
      δ'.app (op T) v =
        ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) v) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ∧
      ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) (v + w)) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) =
        ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) v) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) w) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ∧
      ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) (v ≫ Scheme.Modules.globalSectionsSmul _ r)) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) =
        ((PB T).map d ≫ totalSpaceDualHomEquiv W T
          (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
            (op T) v) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
          Scheme.Modules.globalSectionsSmul _ r)
    (hγ : ∃ (vertex : Over.mk (𝟙 U) ⟶ Over.mk i.normalConeToBase)
      (γ : Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U) ⨯ (Over.mk i.normalConeToBase) ⟶
        (Over.mk i.normalConeToBase)),
      (∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (r : Γ(T.left, ⊤)),
        (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
          j.app (op T) (Act γ
            (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
              (AffineSpace.homOfVector_over _ _)) c)) =
          (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
            j.app (op T) c) ≫ Scheme.Modules.globalSectionsSmul _ r) ∧
      (show (PB (Over.mk (𝟙 U))).obj i.conormal.obj ⟶
          (PB (Over.mk (𝟙 U))).obj (UnitModule U) from
        j.app (op (Over.mk (𝟙 U))) vertex) = 0 ∧
      Mono j ∧
      (∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
          (c : T ⟶ Over.mk i.normalConeToBase),
        (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
          j.app (op T) (Act act v c)) =
          ((PB T).map d ≫
            totalSpaceDualHomEquiv W T
              (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
                (op T) (((totalSpaceHomIso U).app
                  (FiniteLocallyFreeSheaf.dual W)).hom.app (op T) v)) ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
          (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
            j.app (op T) c)) ∧
      (∀ (T : Over U) (v w : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
          (c : T ⟶ Over.mk i.normalConeToBase) (r : Γ(T.left, ⊤)),
        Act act (0 : T ⟶ Total (FiniteLocallyFreeSheaf.dual W)) c = c ∧
        Act act (v + w) c = Act act v (Act act w c) ∧
        Act γ (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
            (AffineSpace.homOfVector_over _ _)) (Act act v c) =
          Act act
            (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
              (op T) (((totalSpaceHomIso U).app
                (FiniteLocallyFreeSheaf.dual W)).hom.app (op T) v ≫
                Scheme.Modules.globalSectionsSmul _ r))
            (Act γ (Over.homMk (AffineSpace.homOfVector T.hom
              (fun _ : PUnit.{u + 1} => r)) (AffineSpace.homOfVector_over _ _)) c)) ∧
      ∀ act' : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
          (Over.mk i.normalConeToBase),
        (∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
            (c : T ⟶ Over.mk i.normalConeToBase),
          (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
            j.app (op T) (Act act' v c)) =
            ((PB T).map d ≫
              totalSpaceDualHomEquiv W T
                (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app
                  (op T) (((totalSpaceHomIso U).app
                    (FiniteLocallyFreeSheaf.dual W)).hom.app (op T) v)) ≫
              (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
            (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
              j.app (op T) c)) →
        act' = act) :
    IsNormalConeTangentAction i e j W d act :=
  ⟨hemb, hA, hB, hY, hcompat, hδ, hγ⟩


/-- Extract the degree-one embedding law from `IsNormalConeTangentAction`. -/
theorem IsNormalConeTangentAction.degreeOneEmbedding
    {U P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    (h : IsNormalConeTangentAction i e j W d act) :
    IsNormalConeDegreeOneEmbedding i e j :=
  h.1

/-- Extract the fppf sheaf property of conormal linear forms from `IsNormalConeTangentAction`. -/
theorem IsNormalConeTangentAction.isSheaf_linearForms
    {U P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    (h : IsNormalConeTangentAction i e j W d act) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U) (LinearForms i.conormal.obj (UnitModule U)) :=
  h.2.2.1

/-- Extract additivity of restriction on conormal linear forms from `IsNormalConeTangentAction`. -/
theorem IsNormalConeTangentAction.linearForms_map_add
    {U P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    (h : IsNormalConeTangentAction i e j W d act)
    {T T' : Over U} (u : T' ⟶ T)
    (s t : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U)) :
    (show (PB T').obj i.conormal.obj ⟶ (PB T').obj (UnitModule U) from
      (LinearForms i.conormal.obj (UnitModule U)).map u.op (s + t)) =
    (show (PB T').obj i.conormal.obj ⟶ (PB T').obj (UnitModule U) from
      (LinearForms i.conormal.obj (UnitModule U)).map u.op s) +
    (show (PB T').obj i.conormal.obj ⟶ (PB T').obj (UnitModule U) from
      (LinearForms i.conormal.obj (UnitModule U)).map u.op t) :=
  (h.2.2.2.2.1 u s t 0).1

/-- Extract the vertex, scalar multiplication, and degree-one action law from
`IsNormalConeTangentAction`. -/
theorem IsNormalConeTangentAction.exists_vertex_scaling_and_action_law
    {U P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    (h : IsNormalConeTangentAction i e j W d act) :
    let C := Over.mk i.normalConeToBase
    let line := Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U)
    let linePt := fun (T : Over U) (r : Γ(T.left, ⊤)) =>
      Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
        (AffineSpace.homOfVector_over _ _)
    let jAt := fun (T : Over U) (c : T ⟶ C) =>
      show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from j.app (op T) c
    ∃ (vertex : Over.mk (𝟙 U) ⟶ C) (γ : line ⨯ C ⟶ C),
      (∀ (T : Over U) (c : T ⟶ C) (r : Γ(T.left, ⊤)),
        jAt T (Act γ (linePt T r) c) = jAt T c ≫ Scheme.Modules.globalSectionsSmul _ r) ∧
      jAt (Over.mk (𝟙 U)) vertex = 0 ∧
      (∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W)) (c : T ⟶ C),
        jAt T (Act act v c) =
          (PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv + jAt T c) := by
  obtain ⟨vertex, γ, hγ, hvertex, _, hact, _, _⟩ := h.2.2.2.2.2.2
  refine ⟨vertex, γ, hγ, hvertex, fun T v c => ?_⟩
  have h1 := hact T v c
  have hev : ((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).inv.app (op T)
      (((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).hom.app (op T) v) = v :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app ((totalSpaceHomIso U).app (FiniteLocallyFreeSheaf.dual W)).hom_inv_id (op T)) v
  simpa only [hev] using h1

/-- The tangent-action data for one comparison of the cone with the glued associated graded
spectrum give such data for every other comparison, by transport along the automorphism of the
cone relating them. -/
theorem IsNormalConeTangentAction.exists_of_comparison
    {U P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    (h : IsNormalConeTangentAction i e j W d act)
    (e' : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i)) :
    ∃ (j' : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U))
      (act' : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
        (Over.mk i.normalConeToBase)),
      IsNormalConeTangentAction i e' j' W d act' := by
  obtain ⟨hemb, hA, hB, hC, hadd, hδ, vertex, γ, hγ, hvertex, hmono, hact, hlaws, huniq⟩ := h
  obtain ⟨φ, hφ⟩ : ∃ φ : Over.mk i.normalConeToBase ≅ Over.mk i.normalConeToBase,
      φ.hom ≫ e.hom = e'.hom := ⟨e' ≪≫ e.symm, by simp⟩
  have conj : ∀ {X T : Over U} (m : X ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase)
      (v : T ⟶ X) (c : T ⟶ Over.mk i.normalConeToBase),
      Limits.prod.lift v c ≫ (Limits.prod.map (𝟙 X) φ.hom ≫ m ≫ φ.inv) =
        (Limits.prod.lift v (c ≫ φ.hom) ≫ m) ≫ φ.inv := by
    intro X T m v c
    rw [Limits.prod.lift_map_assoc, Category.comp_id, Category.assoc]
  refine ⟨yoneda.map φ.hom ≫ j,
    Limits.prod.map (𝟙 _) φ.hom ≫ act ≫ φ.inv, ?_⟩
  unfold IsNormalConeTangentAction
  intros
  refine ⟨?_, hA, hB, hC, hadd, hδ, vertex ≫ φ.inv,
    Limits.prod.map (𝟙 _) φ.hom ≫ γ ≫ φ.inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun T x y hxy => (cancel_mono φ.hom).1 (hemb.injective T hxy), ?_⟩
    intro C D T c V χ hc x
    have hc' : (c ≫ φ.hom).left ≫ e.hom.left = c.left ≫ e'.hom.left := by
      rw [← hφ, Over.comp_left, Over.comp_left, Category.assoc]
    exact hemb.chart_eval T (c ≫ φ.hom) V χ (by rw [reassoc_of% hc']; exact hc) x
  · intro T c r
    rw [conj γ]
    change j.app (op T) ((_ ≫ φ.inv) ≫ φ.hom) = _
    rw [Category.assoc, φ.inv_hom_id, Category.comp_id]
    exact hγ T (c ≫ φ.hom) r
  · have hv : (vertex ≫ φ.inv) ≫ φ.hom = vertex := by
      rw [Category.assoc, φ.inv_hom_id, Category.comp_id]
    exact (congrArg (fun x => j.app (op (Over.mk (𝟙 U))) x) hv).trans hvertex
  · haveI := hmono
    exact mono_comp _ _
  · intro T v c
    rw [conj act]
    change j.app (op T) ((_ ≫ φ.inv) ≫ φ.hom) = _
    rw [Category.assoc, φ.inv_hom_id, Category.comp_id]
    exact hact T v (c ≫ φ.hom)
  · intro T v w c r
    obtain ⟨h0, h1, h2⟩ := hlaws T v w (c ≫ φ.hom) r
    refine ⟨?_, ?_, ?_⟩
    · rw [conj act, h0, Category.assoc, φ.hom_inv_id, Category.comp_id]
    · rw [conj act, conj act, conj act, Category.assoc (Limits.prod.lift w (c ≫ φ.hom) ≫ act),
        φ.inv_hom_id, Category.comp_id, h1]
    · rw [conj act, conj γ, conj γ, conj act,
        Category.assoc (Limits.prod.lift v (c ≫ φ.hom) ≫ act), φ.inv_hom_id, Category.comp_id,
        Category.assoc (Limits.prod.lift _ (c ≫ φ.hom) ≫ γ), φ.inv_hom_id, Category.comp_id, h2]
  · intro act' hact'
    have hb : Limits.prod.map (𝟙 _) φ.inv ≫ act' ≫ φ.hom = act := by
      refine huniq _ fun T v c => ?_
      rw [Limits.prod.lift_map_assoc, Category.comp_id, ← Category.assoc]
      refine (hact' T v (c ≫ φ.inv)).trans ?_
      congr 1
      change j.app (op T) ((c ≫ φ.inv) ≫ φ.hom) = _
      rw [Category.assoc, φ.inv_hom_id, Category.comp_id]
    rw [← hb]
    simp only [Category.assoc, φ.hom_inv_id, Limits.prod.map_map_assoc, Category.id_comp]
    exact ((congrArg (· ≫ act' ≫ 𝟙 _) Limits.prod.map_id_id).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm

end HodgeAtoms.Stack
