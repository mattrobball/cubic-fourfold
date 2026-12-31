module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws.api
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import StacksFrontier.CategoryTheory.Monoidal.InternalEndPoints
import StacksFrontier.AlgebraicGeometry.Descent.FpqcHomSheafRefinement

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

/-- If every translate of a point of the normal cone by a tangent vector exists, then these
translates form the tangent action on the normal cone. -/
theorem normalConeTangentActionOfPoints {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i))
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj)
    (hemb : IsNormalConeDegreeOneEmbedding i e (normalConeCanonicalDegreeOne i))
    (hpts : ∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
      (c : T ⟶ Over.mk i.normalConeToBase), ∃ c' : T ⟶ Over.mk i.normalConeToBase,
        (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
          (normalConeCanonicalDegreeOne i).app (op T) c') =
          ((PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
          (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
            (normalConeCanonicalDegreeOne i).app (op T) c)) :
    ∃ act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
        Over.mk i.normalConeToBase,
      (∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
        (c : T ⟶ Over.mk i.normalConeToBase),
        (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
          (normalConeCanonicalDegreeOne i).app (op T) (Act act v c)) =
          ((PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
          (show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
            (normalConeCanonicalDegreeOne i).app (op T) c)) ∧
      IsNormalConeTangentAction i e (normalConeCanonicalDegreeOne i) W d act := by
  let C : Over U := Over.mk i.normalConeToBase
  let E : Over U := Total (FiniteLocallyFreeSheaf.dual W)
  let j := normalConeCanonicalDegreeOne i
  let jAt := fun (T : Over U) (c : T ⟶ C) =>
    show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from j.app (op T) c
  let tv := fun (T : Over U) (v : T ⟶ E) =>
    show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
      (PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv
  have hinj : ∀ (T : Over U) (c₁ c₂ : T ⟶ C), jAt T c₁ = jAt T c₂ → c₁ = c₂ :=
    fun T c₁ c₂ h => normalConeCanonicalDegreeOne_injective i T h
  have hjnat : ∀ {T T' : Over U} (w : T' ⟶ T) (c : T ⟶ C),
      jAt T' (w ≫ c) = (LinearForms i.conormal.obj (UnitModule U)).map w.op (jAt T c) := by
    intro T T' w c
    exact CategoryTheory.congr_fun ((normalConeCanonicalDegreeOne i).naturality w.op) c
  have htvnat : ∀ {T T' : Over U} (w : T' ⟶ T) (v : T ⟶ E),
      tv T' (w ≫ v) = (LinearForms i.conormal.obj (UnitModule U)).map w.op (tv T v) := by
    intro T T' w v
    let M' := (FiniteLocallyFreeSheaf.toQuasicoherent U).obj
      (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual W))
    let m : i.conormal.obj ⟶ M'.obj := d ≫ (FiniteLocallyFreeSheaf.evalIso W).hom.hom
    have hform : ∀ (S : Over U) (x : S ⟶ E), tv S x = (PB S).map m ≫
        (relativeSpecSymmetricAlgebraPullbackHomEquiv M' S x ≫
          (Scheme.Modules.pullbackObjUnitIso S.hom).inv) := by
      intro S x
      simp only [tv]
      rw [totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp]
      refine Eq.trans ?_ (congrArg (· ≫ (relativeSpecSymmetricAlgebraPullbackHomEquiv M' S x ≫
        (Scheme.Modules.pullbackObjUnitIso S.hom).inv))
        ((PB S).map_comp d (FiniteLocallyFreeSheaf.evalIso W).hom.hom)).symm
      exact (congrArg ((PB S).map d ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    rw [hform, hform]
    refine Eq.trans ?_ (modulePresheafHom_map_precomp (UnitModule U) m w _).symm
    exact congrArg ((PB T').map m ≫ ·) (relativeSpecLinearForm_comp M' w v rfl)
  let F := FiniteLocallyFreeSheaf.dual W
  let eTotal := (totalSpaceHomIso U).app F
  have hhi : ∀ (T : Over U) (v : T ⟶ E), eTotal.inv.app (op T) (eTotal.hom.app (op T) v) = v :=
    fun T v => CategoryTheory.congr_fun (Iso.hom_inv_id_app eTotal (op T)) v
  have hih : ∀ (T : Over U) (s : UnitModule T.left ⟶ (PB T).obj F.obj),
      eTotal.hom.app (op T) (eTotal.inv.app (op T) s) = s :=
    fun T s => CategoryTheory.congr_fun (Iso.inv_hom_id_app eTotal (op T)) s
  have hH : ∀ (T : Over U) (x : T ⟶ E),
      eTotal.hom.app (op T) x = totalSpaceHomEquiv F T x :=
    fun T x => totalSpaceHomIso_hom_app_app F (op T) x
  have hinv : ∀ (T : Over U) (x : T ⟶ E),
      eTotal.inv.app (op T) (totalSpaceHomEquiv F T x) = x :=
    fun T x => (congrArg (fun s => eTotal.inv.app (op T) s) (hH T x).symm).trans (hhi T x)
  have hadd : ∀ (T : Over U) (v w : T ⟶ E), tv T (v + w) = tv T v + tv T w := by
    intro T v w
    have hsum : totalSpaceHomEquiv F T (v + w) =
        totalSpaceHomEquiv F T v + totalSpaceHomEquiv F T w :=
      totalSpaceHomEquiv_lift_comp_add F v w
    have h : totalSpaceDualHomEquiv W T (v + w) =
        totalSpaceDualHomEquiv W T v + totalSpaceDualHomEquiv W T w := by
      rw [totalSpaceDualHomEquiv_eq_uncurry', totalSpaceDualHomEquiv_eq_uncurry',
        totalSpaceDualHomEquiv_eq_uncurry']
      change MonoidalClosed.uncurry' (totalSpaceHomEquiv F T (v + w) ≫ _) ≫ _ = _
      rw [hsum, Preadditive.add_comp, Stacks.CategoryTheory.MonoidalClosed.uncurry'_add,
        Preadditive.add_comp]
    simp only [tv, h, Preadditive.add_comp, Preadditive.comp_add]
  have hzero : ∀ T : Over U, tv T (0 : T ⟶ E) = 0 := by
    intro T
    have h := hadd T 0 0
    rw [_root_.add_zero] at h
    exact _root_.left_eq_add.mp h
  have hsmul : ∀ (T : Over U) (a : T ⟶ E) (r : Γ(T.left, ⊤)),
      tv T (eTotal.inv.app (op T)
          (eTotal.hom.app (op T) a ≫ Scheme.Modules.globalSectionsSmul _ r)) =
        tv T a ≫ Scheme.Modules.globalSectionsSmul _ r := by
    intro T a r
    let b : T ⟶ E := eTotal.inv.app (op T)
      (eTotal.hom.app (op T) a ≫ Scheme.Modules.globalSectionsSmul _ r)
    have hb : totalSpaceHomEquiv F T b =
        totalSpaceHomEquiv F T a ≫ Scheme.Modules.globalSectionsSmul _ r :=
      (hH T b).symm.trans ((hih T _).trans
        (congrArg (· ≫ Scheme.Modules.globalSectionsSmul _ r) (hH T a)))
    have h : totalSpaceDualHomEquiv W T b =
        totalSpaceDualHomEquiv W T a ≫ Scheme.Modules.globalSectionsSmul _ r := by
      rw [totalSpaceDualHomEquiv_eq_uncurry', totalSpaceDualHomEquiv_eq_uncurry']
      change MonoidalClosed.uncurry' (totalSpaceHomEquiv F T b ≫ _) ≫ _ =
        (MonoidalClosed.uncurry' (totalSpaceHomEquiv F T a ≫ _) ≫ _) ≫ _
      rw [hb, Category.assoc, Scheme.Modules.globalSectionsSmul_naturality,
        ← Scheme.Modules.ihom_map_globalSectionsSmul, ← Category.assoc,
        MonoidalClosed.uncurry'_natural_right, Category.assoc,
        Scheme.Modules.globalSectionsSmul_naturality, Category.assoc]
    change tv T b = _
    simp only [tv, h, Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  -- the translate of the universal point
  obtain ⟨act, hact⟩ := hpts (E ⨯ C) prod.fst prod.snd
  have htrans : ∀ (T : Over U) (v : T ⟶ E) (c : T ⟶ C),
      jAt T (Act act v c) = tv T v + jAt T c := by
    intro T v c
    have hU : jAt (E ⨯ C) act = tv (E ⨯ C) prod.fst + jAt (E ⨯ C) prod.snd := hact
    rw [hjnat (Limits.prod.lift v c) act, hU]
    refine (modulePresheafHom_map_add _ _ _ _ _).trans ?_
    rw [← htvnat, ← hjnat, prod.lift_fst, prod.lift_snd]
  refine ⟨act, htrans, ?_⟩
  have hY : Presheaf.IsSheaf (Scheme.fppfTopology.over U) (yoneda.obj C) := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hA : Presheaf.IsSheaf (Scheme.fppfTopology.over U) ((pullbackSectionsPresheaf U).obj F) := by
    refine (Presheaf.isSheaf_of_iso_iff eTotal).1 ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj E)
  have hB : Presheaf.IsSheaf (Scheme.fppfTopology.over U)
      (LinearForms i.conormal.obj (UnitModule U)) := by
    have : i.conormal.obj.IsQuasicoherent := i.conormal.property
    have h := Stacks.AlgebraicGeometry.isSheaf_presheafHom' i.conormal.obj (UnitModule U)
    rw [isSheaf_iff_isSheaf_of_type] at h ⊢
    exact Presieve.isSheaf_of_le _
      (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology U) h
  obtain ⟨vertex, scale, hscale, hvertex⟩ := normalConeCanonicalDegreeOne_vertex_scaling i
  have hmono : Mono j := by
    have : ∀ T, Mono (j.app T) := fun T => by
      rw [CategoryTheory.mono_iff_injective]
      exact normalConeCanonicalDegreeOne_injective i T.unop
    exact NatTrans.mono_of_mono_app j
  refine isNormalConeTangentAction_of_components i e j W d act hemb hA hB hY
    (fun w s t r => ⟨modulePresheafHom_map_add _ _ w s t, modulePresheafHom_map_smul _ _ w s r⟩) ?_ ?_
  · let tv' : (pullbackSectionsPresheaf U).obj F ⟶ LinearForms i.conormal.obj (UnitModule U) :=
      { app := fun T => TypeCat.ofHom fun s => tv T.unop (eTotal.inv.app T s)
        naturality := fun X Y φ => by
          ext s
          have h := CategoryTheory.congr_fun (eTotal.inv.naturality φ) s
          change tv Y.unop (eTotal.inv.app Y (((pullbackSectionsPresheaf U).obj F).map φ s)) =
            (LinearForms i.conormal.obj (UnitModule U)).map φ (tv X.unop (eTotal.inv.app X s))
          rw [show eTotal.inv.app Y (((pullbackSectionsPresheaf U).obj F).map φ s) =
              φ.unop ≫ eTotal.inv.app X s from h]
          exact htvnat φ.unop _ }
    refine ⟨tv', fun T v w r => ⟨rfl, ?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ : ∃ a : T ⟶ E, totalSpaceHomEquiv F T a = v :=
        (totalSpaceHomEquiv F T).surjective v
      obtain ⟨b, hb⟩ : ∃ b : T ⟶ E, totalSpaceHomEquiv F T b = w :=
        (totalSpaceHomEquiv F T).surjective w
      subst ha hb
      have hab : totalSpaceHomEquiv F T (a + b) =
          totalSpaceHomEquiv F T a + totalSpaceHomEquiv F T b :=
        totalSpaceHomEquiv_lift_comp_add F a b
      rw [← hab]
      exact (congrArg (tv T) (hinv T (a + b))).trans ((hadd T a b).trans
        (congrArg₂ (· + ·) (congrArg (tv T) (hinv T a)) (congrArg (tv T) (hinv T b))).symm)
    · have h := hsmul T (eTotal.inv.app (op T) v) r
      rw [hih] at h
      exact h
  · refine ⟨vertex, scale, hscale, hvertex, hmono, ?_, ?_, ?_⟩
    · intro T v c
      exact (htrans T v c).trans (congrArg (tv T · + jAt T c) (hhi T v).symm)
    · intro T v w c r
      refine ⟨?_, ?_, ?_⟩
      · apply hinj T
        rw [htrans, hzero, _root_.zero_add]
      · apply hinj T
        rw [htrans, htrans, htrans, hadd, _root_.add_assoc]
      · apply hinj T
        rw [show jAt T (Act scale (Over.homMk (AffineSpace.homOfVector T.hom
              (fun _ : PUnit.{u + 1} => r)) (AffineSpace.homOfVector_over _ _)) (Act act v c)) =
            jAt T (Act act v c) ≫ Scheme.Modules.globalSectionsSmul _ r from hscale T _ r,
          htrans, htrans, hsmul,
          show jAt T (Act scale (Over.homMk (AffineSpace.homOfVector T.hom
              (fun _ : PUnit.{u + 1} => r)) (AffineSpace.homOfVector_over _ _)) c) =
            jAt T c ≫ Scheme.Modules.globalSectionsSmul _ r from hscale T c r,
          Preadditive.add_comp]
    · intro act' hact'
      have h := hinj (E ⨯ C) (Act act' prod.fst prod.snd) (Act act prod.fst prod.snd) (by
        refine (hact' (E ⨯ C) prod.fst prod.snd).trans ?_
        refine Eq.trans ?_ (htrans (E ⨯ C) prod.fst prod.snd).symm
        exact congrArg (tv (E ⨯ C) · + jAt (E ⨯ C) prod.snd) (hhi _ _))
      have hid : Limits.prod.lift (prod.fst : E ⨯ C ⟶ E) (prod.snd : E ⨯ C ⟶ C) = 𝟙 _ := by
        apply prod.hom_ext <;> simp
      rwa [hid, Category.id_comp, Category.id_comp] at h

end HodgeAtoms.Stack
