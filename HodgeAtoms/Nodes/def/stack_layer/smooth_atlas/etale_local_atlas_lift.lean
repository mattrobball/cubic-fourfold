module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import Mathlib.CategoryTheory.Bicategory.Basic

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Strengthened étale-local atlas lift recording the covering maps and their joint
surjectivity: over every test scheme `T`, the displayed étale affine schemes live over
`T` by scheme morphisms, and every point of `T` is hit. -/
theorem SmoothAtlas.etaleLocalAtlasLiftEta (F : StackInGroupoids.{u})
    (V : SmoothAtlas F.toSchPseudofunctor) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) F) :
    ∃ (W : T → Scheme.{u}) (hW : ∀ x : T, W x ⟶ T) (s : ∀ x : T, W x ⟶ V.U),
      (∀ x, Etale (hW x)) ∧
      (∀ z : T, ∃ w : W z, hW z w = z) ∧
      (∀ x, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (hW x))) ∧
      (∀ x : T, ∃ (R : SpaceRep (schemeStackMap (hW x)) (Pseudofunctor.StrongTrans.id _))
        (y : Points R.space), Points.map R.toBase y = schemePoint T x) ∧
      ∀ x, Nonempty ((show (schemeStack (W x)).toSchPseudofunctor ⟶ F.toSchPseudofunctor from
          (schemeStackMap (s x)).vcomp V.map) ≅
        (show (schemeStack (W x)).toSchPseudofunctor ⟶ F.toSchPseudofunctor from
          (schemeStackMap (hW x)).vcomp t)) := by
  obtain ⟨R, π, hSm, hSu⟩ := V.atlasPullback_smooth_surj_etale_presentation F t
  set fpres : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hfpresdef
  have hfpres : yoneda.map fpres = π.a ≫ R.toBase := yoneda.map_preimage _
  haveI : Smooth fpres := hSm
  have key : ∀ x : T, ∃ (W : Scheme.{u}) (hW : W ⟶ T), Etale hW ∧
      ∃ (w : W), hW w = x ∧ ∃ σ : W ⟶ π.U, σ ≫ fpres = hW := by
    intro x
    obtain ⟨y0, hy0⟩ := hSu.surj x
    obtain ⟨W, hW, hEt, w, hw, σ, hσ⟩ := exists_etale_section_of_smooth fpres y0
    exact ⟨W, hW, hEt, w, by rw [hw, hy0], σ, hσ⟩
  choose W hW hEt wpt hwpt σ hσ using key
  have hhom : ∀ {Y X : Scheme.{u}} (φ : Y ⟶ X),
      homOfStrongTrans (schemeStackMap φ) = yoneda.map φ := by
    intro Y X φ
    ext b x
    rfl
  have hrep : ∀ {Y X : Scheme.{u}} (φ : Y ⟶ X) [Etale φ],
      IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap φ) := by
    intro Y X φ hφ
    have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
      fun W T => isGroupoid (yoneda.obj W) T
    refine ⟨hgpd Y, hgpd X, fun S t => ?_⟩
    let g : S ⟶ X := yoneda.preimage (homOfStrongTrans t)
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hp : IsPullback (yoneda.map (Limits.pullback.fst φ g))
        (yoneda.map (Limits.pullback.snd φ g))
        (homOfStrongTrans (schemeStackMap φ)) (homOfStrongTrans t) := by
      rw [hhom φ, ← hg]
      exact (IsPullback.of_hasPullback φ g).map yoneda
    obtain ⟨R', he, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj X)
      (m := schemeStackMap φ) (t := t)
      (IsAlgebraicSpace.yoneda_obj (Limits.pullback φ g)) hp
    let e : yoneda.obj (Limits.pullback φ g) ≅ R'.space := (eqToIso he).symm
    let π' : EtalePresentation R'.space :=
      ⟨Limits.pullback φ g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
    refine ⟨R', π', ?_⟩
    have hcomp : π'.a ≫ R'.toBase = yoneda.map (Limits.pullback.snd φ g) := by
      rw [htoBase]
      simp [π', e]
    change Etale (yoneda.preimage (π'.a ≫ R'.toBase))
    rw [hcomp, yoneda.preimage_map]
    infer_instance
  have hsurj : ∀ z : T, ∃ w : W z, hW z w = z := fun z => ⟨wpt z, hwpt z⟩
  refine ⟨W, hW, fun x => R.toSource.app (op (W x)) (π.a.app (op (W x)) (σ x)),
    hEt, hsurj, ?_, ?_, ?_⟩
  · intro x
    haveI := hEt x
    exact hrep (hW x)
  · intro x
    have hid : homOfStrongTrans
        (Pseudofunctor.StrongTrans.id (Pseudofunctor.ofPresheaf (yoneda.obj T))) =
        𝟙 (yoneda.obj T) := by
      ext b y
      rfl
    have hp : IsPullback (yoneda.map (Limits.pullback.fst (hW x) (𝟙 T)))
        (yoneda.map (Limits.pullback.snd (hW x) (𝟙 T)))
        (homOfStrongTrans (schemeStackMap (hW x)))
        (homOfStrongTrans (Pseudofunctor.StrongTrans.id _)) := by
      rw [hhom (hW x), hid]
      exact (IsPullback.of_hasPullback (hW x) (𝟙 T)).map yoneda
    obtain ⟨R', e, htoBase⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj (W x)) (Y := AlgSpace.ofScheme.obj T)
      (m := schemeStackMap (hW x))
      (t := Pseudofunctor.StrongTrans.id _)
      (IsAlgebraicSpace.yoneda_obj (Limits.pullback (hW x) (𝟙 T))) hp
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := hW x) (g := 𝟙 T)
      (wpt x) x (by simpa using hwpt x)
    have hcancel : Points.map (eqToHom e)
        (Points.map (eqToHom e.symm) (schemePoint (Limits.pullback (hW x) (𝟙 T)) z)) =
        schemePoint (Limits.pullback (hW x) (𝟙 T)) z := by
      rw [← pointsMap_comp]
      simp [pointsMap_id]
    have hy : Points.map R'.toBase
        (Points.map (eqToHom e.symm) (schemePoint (Limits.pullback (hW x) (𝟙 T)) z)) =
        schemePoint T x := by
      rw [htoBase, pointsMap_comp, hcancel, schemePoint_map, hz2]
    exact ⟨R', _, hy⟩
  · intro x
    set s : W x ⟶ V.U := R.toSource.app (op (W x)) (π.a.app (op (W x)) (σ x)) with hsdef
    have hs_app : ∀ {b : Scheme.{u}ᵒᵖ} (z : b.unop ⟶ W x),
        R.toSource.app b ((yoneda.map (σ x) ≫ π.a).app b z) = z ≫ s := by
      intro b z
      have hpz : (yoneda.map (σ x) ≫ π.a).app b z =
          R.space.map z.op (π.a.app (op (W x)) (σ x)) := by
        have hn := NatTrans.naturality_apply π.a z.op (σ x)
        simpa using hn
      rw [hpz, NatTrans.naturality_apply]
      rfl
    have ht_app : ∀ {b : Scheme.{u}ᵒᵖ} (z : b.unop ⟶ W x),
        R.toBase.app b ((yoneda.map (σ x) ≫ π.a).app b z) = z ≫ hW x := by
      intro b z
      have hcomp : (yoneda.map (σ x) ≫ π.a) ≫ R.toBase = yoneda.map (hW x) := by
        calc (yoneda.map (σ x) ≫ π.a) ≫ R.toBase
            = yoneda.map (σ x) ≫ (π.a ≫ R.toBase) := Category.assoc _ _ _
          _ = yoneda.map (σ x) ≫ yoneda.map fpres := by rw [← hfpres]
          _ = yoneda.map (σ x ≫ fpres) := (yoneda.map_comp _ _).symm
          _ = yoneda.map (hW x) := by rw [hσ x]
      have h := congrArg (fun φ : yoneda.obj (W x) ⟶ yoneda.obj T => φ.app b z) hcomp
      simpa using h
    have hs_eq : (yoneda.map (σ x) ≫ π.a) ≫ R.toSource = yoneda.map s := by
      ext b z
      simpa using hs_app z
    have ht_eq : (yoneda.map (σ x) ≫ π.a) ≫ R.toBase = yoneda.map (hW x) := by
      ext b z
      simpa using ht_app z
    set μ : (schemeStack (W x)).toSchPseudofunctor ⟶
        Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      Pseudofunctor.ofPresheafMap (yoneda.map (σ x) ≫ π.a) with hμdef
    have hμs : μ ≫ HodgeAtoms.Stack.ofPresheafHom R.toSource ≅ schemeStackMap s :=
      (Pseudofunctor.ofPresheafMapComp (yoneda.map (σ x) ≫ π.a) R.toSource).symm ≪≫
        eqToIso (congrArg Pseudofunctor.ofPresheafMap hs_eq)
    have hμt : μ ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase ≅ schemeStackMap (hW x) :=
      (Pseudofunctor.ofPresheafMapComp (yoneda.map (σ x) ≫ π.a) R.toBase).symm ≪≫
        eqToIso (congrArg Pseudofunctor.ofPresheafMap ht_eq)
    have hEfst : R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t ≅
        HodgeAtoms.Stack.ofPresheafHom R.toSource := by
      have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x y : (schemeStack V.U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
        let x' : ULift.{u + 1} (Discrete ((yoneda.obj V.U).obj b.as)) := x
        let y' : ULift.{u + 1} (Discrete ((yoneda.obj V.U).obj b.as)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
      let v := R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t
      let w := HodgeAtoms.Stack.ofPresheafHom R.toSource
      have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
          (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
      exact Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
          (by intros; exact thin b _ _ _ _)))
        (by intros; ext x; exact thin _ _ _ _ _)
    -- The isomorphism is assembled in the bicategory from the representation equivalence.
    refine ⟨?_⟩
    calc (schemeStackMap s) ≫ V.map
        ≅ (μ ≫ HodgeAtoms.Stack.ofPresheafHom R.toSource) ≫ V.map :=
          Bicategory.whiskerRightIso hμs.symm
            (show Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V.U) ⟶
              F.toSchPseudofunctor from V.map)
      _ ≅ μ ≫ (HodgeAtoms.Stack.ofPresheafHom R.toSource ≫ V.map) := α_ μ _ _
      _ ≅ μ ≫ ((R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t) ≫ V.map) :=
          Bicategory.whiskerLeftIso μ (Bicategory.whiskerRightIso hEfst.symm V.map)
      _ ≅ μ ≫ (R.bicategoricalEquivalence.hom ≫
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t ≫ V.map)) :=
          Bicategory.whiskerLeftIso μ (α_ _ _ _)
      _ ≅ (μ ≫ R.bicategoricalEquivalence.hom) ≫
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t ≫ V.map) :=
          (α_ μ _ _).symm
      _ ≅ (μ ≫ R.bicategoricalEquivalence.hom) ≫
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.map t ≫ t) :=
          Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso V.map t)
      _ ≅ μ ≫ (R.bicategoricalEquivalence.hom ≫
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.map t ≫ t)) :=
          α_ _ _ _
      _ ≅ μ ≫ ((R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.map t) ≫ t) :=
          Bicategory.whiskerLeftIso μ (α_ _ _ _).symm
      _ ≅ μ ≫ (HodgeAtoms.Stack.ofPresheafHom R.toBase ≫ t) :=
          Bicategory.whiskerLeftIso μ
            (Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase t)
      _ ≅ (μ ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase) ≫ t := (α_ μ _ _).symm
      _ ≅ (schemeStackMap (hW x)) ≫ t := Bicategory.whiskerRightIso hμt t

/-- Étale-locally on any test scheme `T`, a scheme point `t : h_T ⟶ F` lifts through a smooth
atlas `V`: there is a family of schemes over `T`, étale and jointly surjective, over each of
which `t` is identified with a scheme morphism to the atlas scheme followed by the atlas map
(Stacks Project, Tag 05UL; the étale-local sections are Tag 055U). -/
@[blueprint "def.stack_layer.smooth_atlas.etale_local_atlas_lift"]
theorem SmoothAtlas.etaleLocalAtlasLift (F : StackInGroupoids.{u})
    (V : SmoothAtlas F.toSchPseudofunctor) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) F) :
    ∃ (W : T → Scheme.{u})
      (q : ∀ x : T, StackInGroupoids.Hom (schemeStack (W x)) (schemeStack T))
      (s : ∀ x : T, W x ⟶ V.U),
      (∀ x, IsRepresentableWith (HoldsViaSome @Etale) (q x)) ∧
      (∀ x : T, ∃ (R : SpaceRep (q x) (Pseudofunctor.StrongTrans.id _))
        (y : Points R.space), Points.map R.toBase y = schemePoint T x) ∧
      ∀ x, Nonempty ((show (schemeStack (W x)).toSchPseudofunctor ⟶ F.toSchPseudofunctor from
          (schemeStackMap (s x)).vcomp V.map) ≅
        (show (schemeStack (W x)).toSchPseudofunctor ⟶ F.toSchPseudofunctor from
          (q x).vcomp t)) := by
  obtain ⟨W, hW, s, -, -, hq, hjoint, hlift⟩ := V.etaleLocalAtlasLiftEta F t
  exact ⟨W, fun x => schemeStackMap (hW x), s, hq, hjoint, hlift⟩

end HodgeAtoms.Stack
