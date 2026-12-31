module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Subobject.MonoOver
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For any base scheme `B` and any separated `B`-scheme `U` of finite type (locally of finite type
and quasi-compact), the representable stack `h_U` over `B` (with structure morphism
`schemeStackMap U.hom`) is a separated Deligne–Mumford stack of finite type over `B`. -/
@[blueprint "scheme_stack_over_dm_ft"]
theorem schemeStackOver_dm_ft {B : Scheme.{u}} (U : Over B)
    [IsSeparated U.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] :
    let X : StackOver B := ⟨schemeStack U.left, schemeStackMap U.hom⟩
    IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
  classical
  intro X
  have hgpd : ∀ V : Scheme.{u}, IsGroupoidValued (schemeStack V).toSchPseudofunctor :=
    fun V T => isGroupoid (yoneda.obj V) T
  have hDiag : ∀ (V : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack V) X.X),
      IsRepresentableWith (fun _ _ _ => True) a := by
    intro V a
    refine ⟨hgpd V, hgpd U.left, fun T t => ?_⟩
    let f : V ⟶ U.left := yoneda.preimage (homOfStrongTrans a)
    let g : T ⟶ U.left := yoneda.preimage (homOfStrongTrans t)
    have hf : yoneda.map f = homOfStrongTrans a := yoneda.map_preimage _
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hp : IsPullback (yoneda.map (pullback.fst f g)) (yoneda.map (pullback.snd f g))
        (homOfStrongTrans a) (homOfStrongTrans t) := by
      rw [← hf, ← hg]
      exact (IsPullback.of_hasPullback f g).map yoneda
    obtain ⟨R, -, -⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj V) (Y := AlgSpace.ofScheme.obj U.left)
      (m := a) (t := t) (IsAlgebraicSpace.yoneda_obj (pullback f g)) hp
    exact ⟨R, trivial⟩
  let idMap : (schemeStack U.left).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    𝟙 (schemeStack U.left).toSchPseudofunctor
  have hidHom : homOfStrongTrans idMap = 𝟙 (yoneda.obj U.left) := by
    ext b x
    rfl
  have hIdRep : ∀ (P : MorphismProperty Scheme.{u}), (∀ T : Scheme.{u}, P (𝟙 T)) →
      IsRepresentableWith (HoldsViaSome P) idMap := by
    intro P hP
    refine ⟨hgpd U.left, hgpd U.left, fun T t => ?_⟩
    have hp : IsPullback (homOfStrongTrans t) (𝟙 (yoneda.obj T))
        (homOfStrongTrans idMap) (homOfStrongTrans t) := by
      rw [hidHom]
      exact (IsPullback.of_id_fst (f := homOfStrongTrans t)).flip
    obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U.left) (Y := AlgSpace.ofScheme.obj U.left)
      (m := idMap) (t := t) (IsAlgebraicSpace.yoneda_obj T) hp
    let e : yoneda.obj T ≅ R.space := (eqToIso he).symm
    let π : EtalePresentation R.space :=
      ⟨T, e.hom, (EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))).comp_iso e⟩
    refine ⟨R, π, ?_⟩
    have hcomp : π.a ≫ R.toBase = yoneda.map (𝟙 T) := by
      rw [htoBase, yoneda.map_id]
      simp [π, e]
    change P (yoneda.preimage (π.a ≫ R.toBase))
    rw [hcomp, yoneda.preimage_map]
    exact hP T
  let A : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨U.left, idMap, hIdRep @Smooth (fun _ => inferInstance),
      hIdRep @Surjective (fun _ => inferInstance)⟩
  have hAlg : IsAlgebraicStack X.X := ⟨hDiag, ⟨A⟩⟩
  have hDM : IsDeligneMumford X.X :=
    ⟨hAlg, U.left, idMap, hIdRep @Etale (fun _ => inferInstance),
      hIdRep @Surjective (fun _ => inferInstance)⟩
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
    have hatlas : X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) = U.hom := by
      change 𝟙 U.left ≫ U.hom = U.hom
      exact Category.id_comp U.hom
    refine ⟨hAlg, A, ?_, ?_⟩
    · change QuasiCompact (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
      rw [hatlas]
      infer_instance
    · change LocallyOfFiniteType (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
      rw [hatlas]
      infer_instance
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack X := by
    refine ⟨hAlg, ?_⟩
    intro T a b hab R
    let f : T ⟶ U.left := yoneda.preimage (homOfStrongTrans a)
    let g : T ⟶ U.left := yoneda.preimage (homOfStrongTrans b)
    have hf : yoneda.map f = homOfStrongTrans a := yoneda.map_preimage _
    have hg : yoneda.map g = homOfStrongTrans b := yoneda.map_preimage _
    have hfg : f ≫ U.hom = g ≫ U.hom := by
      have hfa : f = pt (yoneda.obj U.left)
          ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
        have h := congrArg (fun φ : yoneda.obj T ⟶ yoneda.obj U.left => φ.app (op T) (𝟙 T)) hf
        simp [homOfStrongTrans] at h
        exact h
      have hgb : g = pt (yoneda.obj U.left)
          ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
        have h := congrArg (fun φ : yoneda.obj T ⟶ yoneda.obj U.left => φ.app (op T) (𝟙 T)) hg
        simp [homOfStrongTrans] at h
        exact h
      rw [hfa, hgb]
      exact hab
    have hpb : IsPullback R.toSource R.toBase (yoneda.map f) (yoneda.map g) := by
      rw [hf, hg]
      have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))) (p q : M ⟶ N), p = q :=
        fun _ _ _ _ p q => Subsingleton.elim p q
      let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))}, pt F M = pt F N → (M ≅ N) :=
        fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
      refine IsPullback.of_forall_isPullback_app fun s => ?_
      have := R.isEquivalence s
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext x
        exact hom_eq (yoneda.obj U.left) ((R.equiv s).obj
          (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩)).iso.hom
      · rintro x y ⟨h₁, h₂⟩
        let n : (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨x⟩⟩) ⟶
            (R.equiv s).obj (show ULift.{u + 1} (Discrete (R.space.obj s)) from ⟨⟨y⟩⟩) :=
          { fst := homOfEq (yoneda.obj T) h₁
            snd := homOfEq (yoneda.obj T) h₂
            w := sub (yoneda.obj U.left) s.unop _ _ _ _ }
        exact hom_eq R.space ((R.equiv s).preimage n)
      · intro x y hxy
        let c : CategoricalPullback (a.app ⟨s⟩).toFunctor (b.app ⟨s⟩).toFunctor :=
          ⟨(show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨x⟩⟩),
            (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj s)) from ⟨⟨y⟩⟩),
            isoEq (yoneda.obj U.left) s.unop hxy⟩
        let i := (R.equiv s).asEquivalence.counitIso.app c
        exact ⟨pt R.space (T := s.unop) ((R.equiv s).asEquivalence.inverse.obj c),
          hom_eq (yoneda.obj T) i.hom.fst, hom_eq (yoneda.obj T) i.hom.snd⟩
    let Z : Scheme.{u} := pullback (pullback.diagonal U.hom) (pullback.lift f g hfg)
    let ι : Z ⟶ T := pullback.snd (pullback.diagonal U.hom) (pullback.lift f g hfg)
    have hιf : pullback.fst (pullback.diagonal U.hom) (pullback.lift f g hfg) = ι ≫ f := by
      have h := pullback.condition (f := pullback.diagonal U.hom) (g := pullback.lift f g hfg)
      simpa [ι] using h =≫ pullback.fst U.hom U.hom
    have hιg : pullback.fst (pullback.diagonal U.hom) (pullback.lift f g hfg) = ι ≫ g := by
      have h := pullback.condition (f := pullback.diagonal U.hom) (g := pullback.lift f g hfg)
      simpa [ι] using h =≫ pullback.snd U.hom U.hom
    have hι_eq : ι ≫ f = ι ≫ g := hιf.symm.trans hιg
    have hZpb : IsPullback
        (yoneda.map (pullback.fst (pullback.diagonal U.hom) (pullback.lift f g hfg)))
        (yoneda.map ι) (yoneda.map (pullback.diagonal U.hom))
        (yoneda.map (pullback.lift f g hfg)) :=
      (IsPullback.of_hasPullback (pullback.diagonal U.hom) (pullback.lift f g hfg)).map yoneda
    have hUpb : IsPullback (yoneda.map (pullback.fst U.hom U.hom))
        (yoneda.map (pullback.snd U.hom U.hom)) (yoneda.map U.hom) (yoneda.map U.hom) :=
      (IsPullback.of_hasPullback U.hom U.hom).map yoneda
    have hisom_eq : R.isomToBase ≫ yoneda.map f = R.isomToBase ≫ yoneda.map g := by
      change (equalizer.ι R.toSource R.toBase ≫ R.toBase) ≫ yoneda.map f =
        (equalizer.ι R.toSource R.toBase ≫ R.toBase) ≫ yoneda.map g
      rw [Category.assoc, Category.assoc, ← equalizer.condition_assoc, hpb.w]
    let e_hom : R.isomSpace ⟶ yoneda.obj Z :=
      hZpb.lift (R.isomToBase ≫ yoneda.map f) R.isomToBase (by
        apply hUpb.hom_ext
        · rw [Category.assoc, ← Functor.map_comp, pullback.diagonal_fst, yoneda.map_id,
            Category.comp_id, Category.assoc, ← Functor.map_comp, pullback.lift_fst]
        · rw [Category.assoc, ← Functor.map_comp, pullback.diagonal_snd, yoneda.map_id,
            Category.comp_id, Category.assoc, ← Functor.map_comp, pullback.lift_snd]
          exact hisom_eq)
    have he_hom_fst : e_hom ≫ yoneda.map (pullback.fst (pullback.diagonal U.hom)
        (pullback.lift f g hfg)) = R.isomToBase ≫ yoneda.map f := hZpb.lift_fst _ _ _
    have he_hom_snd : e_hom ≫ yoneda.map ι = R.isomToBase := hZpb.lift_snd _ _ _
    let r_map : yoneda.obj Z ⟶ R.space :=
      hpb.lift (yoneda.map ι) (yoneda.map ι) (by simp [← Functor.map_comp, hι_eq])
    let e_inv : yoneda.obj Z ⟶ R.isomSpace :=
      equalizer.lift r_map (by simp [r_map])
    have he_hom_inv : e_hom ≫ e_inv = 𝟙 R.isomSpace := by
      apply equalizer.hom_ext
      change ((e_hom : equalizer R.toSource R.toBase ⟶ yoneda.obj Z) ≫
          equalizer.lift r_map _) ≫ equalizer.ι R.toSource R.toBase =
        𝟙 (equalizer R.toSource R.toBase) ≫ equalizer.ι R.toSource R.toBase
      rw [Category.assoc, equalizer.lift_ι, Category.id_comp]
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, he_hom_snd]
        exact (equalizer.condition R.toSource R.toBase).symm
      · rw [Category.assoc, hpb.lift_snd, he_hom_snd]
        rfl
    have he_inv_hom : e_inv ≫ e_hom = 𝟙 (yoneda.obj Z) := by
      apply hZpb.hom_ext
      · rw [Category.assoc, he_hom_fst, Category.id_comp, hιf, Functor.map_comp]
        change (equalizer.lift r_map _ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase) ≫
          yoneda.map f = _
        rw [← Category.assoc, equalizer.lift_ι, hpb.lift_snd]
      · rw [Category.assoc, he_hom_snd, Category.id_comp]
        change equalizer.lift r_map _ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = _
        rw [← Category.assoc, equalizer.lift_ι, hpb.lift_snd]
    let e : R.isomSpace ≅ yoneda.obj Z := ⟨e_hom, e_inv, he_hom_inv, he_inv_hom⟩
    have he : e.hom ≫ yoneda.map ι = R.isomToBase := he_hom_snd
    have : IsClosedImmersion (pullback.diagonal U.hom) := inferInstance
    have : IsClosedImmersion ι :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (pullback.diagonal U.hom) (pullback.lift f g hfg)) inferInstance
    have : IsProper ι := ((IsClosedImmersion.iff_isProper_and_mono (f := ι)).1 inferInstance).1
    have hProperι : IsProperHom (yoneda.map ι) :=
      (scheme_agreement ι).2.2.2.2.2.2.2.2.mpr inferInstance
    have he_inv : e.inv ≫ R.isomToBase = yoneda.map ι := by rw [← he]; simp
    obtain ⟨hsepq, ⟨hqcq, hlftq⟩, hucq⟩ := hProperι
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · unfold IsSeparatedHom at hsepq ⊢
      let q := R.isomToBase
      let q' := yoneda.map ι
      let pbIso : pullback q q ≅ pullback q' q' :=
        { hom := pullback.map q q q' q' e.hom e.hom (𝟙 _) (by simpa using he.symm)
            (by simpa using he.symm)
          inv := pullback.map q' q' q q e.inv e.inv (𝟙 _) (by simpa using he_inv.symm)
            (by simpa using he_inv.symm)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      have hpbfst : pbIso.hom ≫ pullback.fst q' q' = pullback.fst q q ≫ e.hom := by
        simp [pbIso]
      have hpbsnd : pbIso.hom ≫ pullback.snd q' q' = pullback.snd q q ≫ e.hom := by
        simp [pbIso]
      have hdiag : e.hom ≫ pullback.diagonal q' = pullback.diagonal q ≫ pbIso.hom := by
        apply pullback.hom_ext
        · calc
            e.hom ≫ pullback.diagonal q' ≫ pullback.fst q' q' = e.hom := by simp
            _ = pullback.diagonal q ≫ (pullback.fst q q ≫ e.hom) := by simp
            _ = pullback.diagonal q ≫ (pbIso.hom ≫ pullback.fst q' q') := by rw [← hpbfst]
            _ = pullback.diagonal q ≫ pbIso.hom ≫ pullback.fst q' q' := by rw [← Category.assoc]
        · calc
            e.hom ≫ pullback.diagonal q' ≫ pullback.snd q' q' = e.hom := by simp
            _ = pullback.diagonal q ≫ (pullback.snd q q ≫ e.hom) := by simp
            _ = pullback.diagonal q ≫ (pbIso.hom ≫ pullback.snd q' q') := by rw [← hpbsnd]
            _ = pullback.diagonal q ≫ pbIso.hom ≫ pullback.snd q' q' := by rw [← Category.assoc]
      have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
        MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
      exact (MorphismProperty.arrow_mk_iso_iff
        (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk e pbIso hdiag)).2 hsepq
    · intro V hV s
      let pbIso : pullback R.isomToBase (yoneda.map s) ≅ pullback (yoneda.map ι) (yoneda.map s) :=
        { hom := pullback.map R.isomToBase (yoneda.map s) (yoneda.map ι) (yoneda.map s)
            e.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp)
          inv := pullback.map (yoneda.map ι) (yoneda.map s) R.isomToBase (yoneda.map s)
            e.inv (𝟙 _) (𝟙 _) (by simpa using he_inv.symm) (by simp)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      have : IsIso pbIso.hom := pbIso.isIso_hom
      let H := (pointsMap_isHomeomorph pbIso.hom).homeomorph
      exact @Homeomorph.compactSpace _ _ _ _ (hqcq V hV s) H.symm
    · obtain ⟨π', hπ'⟩ := hlftq
      refine ⟨⟨π'.U, π'.a ≫ e.inv, π'.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
      rw [show (π'.a ≫ e.inv) ≫ R.isomToBase = π'.a ≫ yoneda.map ι by rw [Category.assoc, he_inv]]
      exact hπ'
    · intro T' s
      let pbIso : pullback R.isomToBase (yoneda.map s) ≅ pullback (yoneda.map ι) (yoneda.map s) :=
        { hom := pullback.map R.isomToBase (yoneda.map s) (yoneda.map ι) (yoneda.map s)
            e.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp)
          inv := pullback.map (yoneda.map ι) (yoneda.map s) R.isomToBase (yoneda.map s)
            e.inv (𝟙 _) (𝟙 _) (by simpa using he_inv.symm) (by simp)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      have hproj : pbIso.hom ≫ pullback.snd (yoneda.map ι) (yoneda.map s) =
          pullback.snd R.isomToBase (yoneda.map s) := by
        simp [pbIso]
      have hcomp : Points.map (pullback.snd (yoneda.map ι) (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd R.isomToBase (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd (yoneda.map ι) (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [← pointsMap_comp, hproj]
      rw [← hcomp]
      have : IsIso pbIso.hom := pbIso.isIso_hom
      exact (hucq T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
  exact ⟨hDM, hSep, hFT⟩

end HodgeAtoms.Stack
