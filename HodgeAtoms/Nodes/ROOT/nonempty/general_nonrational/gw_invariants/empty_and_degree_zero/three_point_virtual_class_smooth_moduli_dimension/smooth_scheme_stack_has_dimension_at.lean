module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open Opposite Limits TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The Stacks and Tau Ceti encodings of the local Krull dimension at a point agree: both are the
infimum of the dimensions of the open neighbourhoods. -/
private lemma topologicalKrullDimAt_eq_TauCeti {X : Type*} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  show (⨅ U : {U : Set X // x ∈ U ∧ IsOpen U}, topologicalKrullDim U.val) =
    ⨅ U : {U : Set X // IsOpen U ∧ x ∈ U}, topologicalKrullDim U.val
  apply le_antisymm
  · refine le_iInf fun U => ?_
    obtain ⟨U, hU, hx⟩ := U
    exact iInf_le _ (⟨U, hx, hU⟩ : {U : Set X // x ∈ U ∧ IsOpen U})
  · refine le_iInf fun U => ?_
    obtain ⟨U, hx, hU⟩ := U
    exact iInf_le _ (⟨U, hU, hx⟩ : {U : Set X // IsOpen U ∧ x ∈ U})

/-- If a scheme is smooth of relative dimension `d` over the spectrum of a field, then its
scheme stack has dimension `d` at every geometric point. -/
@[blueprint "smooth_scheme_stack_has_dimension_at"]
theorem smoothSchemeStack_hasDimensionAt {k : Type u} [Field k] {Y : Scheme.{u}} {d : ℕ}
    (f : Y ⟶ Spec (CommRingCat.of k))
    (hf : SmoothOfRelativeDimension d f) :
    let S := Spec (CommRingCat.of k)
    let YStack : StackOver S := schemeOverStack (Over.mk f)
    ∀ x : GeometricPoint YStack.X, HasDimensionAt YStack x (d : ℤ) := by
  classical
  dsimp only
  -- The scheme stack of `Y` over `Spec k` is `⟨schemeStack Y, schemeStackMap f⟩`.
  let 𝒳 : StackOver (Spec (CommRingCat.of k)) := ⟨schemeStack Y, schemeStackMap f⟩
  change ∀ x : GeometricPoint 𝒳.X, HasDimensionAt 𝒳 x (d : ℤ)
  intro x
  letI := hf
  -- The identity atlas of the scheme stack.
  let idMap : (schemeStack Y).toSchPseudofunctor.StrongTrans (schemeStack Y).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.id _
  have hIdHom : homOfStrongTrans idMap = 𝟙 (yoneda.obj Y) := by
    ext b y
    rfl
  have hGpd : IsGroupoidValued (schemeStack Y).toSchPseudofunctor := fun _ => inferInstance
  -- The identity map is representable with any property that holds for identities.
  have hRep (P : MorphismProperty Scheme.{u}) (hId : ∀ W : Scheme.{u}, P (𝟙 W)) :
      IsRepresentableWith (HoldsViaSome P) idMap := by
    refine ⟨hGpd, hGpd, fun T t => ?_⟩
    let g : T ⟶ Y := yoneda.preimage (homOfStrongTrans t)
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hp : IsPullback (yoneda.map g) (𝟙 (yoneda.obj T))
        (homOfStrongTrans idMap) (homOfStrongTrans t) := by
      simpa [hIdHom, hg] using (IsPullback.of_id_snd (f := yoneda.map g))
    obtain ⟨R, he, hto⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj Y)
      (m := idMap) (t := t) (IsAlgebraicSpace.yoneda_obj T) hp
    let e : yoneda.obj T ≅ R.space := (eqToIso he).symm
    let π : EtalePresentation R.space :=
      ⟨T, e.hom, (EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))).comp_iso e⟩
    refine ⟨R, π, ?_⟩
    have hπ : π.a ≫ R.toBase = yoneda.map (𝟙 T) := by
      rw [hto, yoneda.map_id]
      simp [π, e]
    have hpre : yoneda.preimage (π.a ≫ R.toBase) = 𝟙 T :=
      (congrArg yoneda.preimage hπ).trans (yoneda.preimage_map (𝟙 T))
    exact hpre.symm ▸ hId T
  have hSmoothId : MorphismProperty.ContainsIdentities @Smooth :=
    HasRingHomProperty.containsIdentities (P := @Smooth) (fun R _ => RingHom.Smooth.id R)
  let A : SmoothAtlas 𝒳.X.toSchPseudofunctor :=
    ⟨Y, idMap, hRep @Smooth (fun W => hSmoothId.id_mem W),
      hRep @Surjective (fun _ => inferInstance)⟩
  -- The atlas structure map is `f`, hence locally of finite type.
  have hstr : 𝒳.atlasStr A = f := by
    have hobj : (idMap.app (.mk (op Y))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Y ⟶ Y)) from ⟨⟨𝟙 Y⟩⟩) =
        (show ULift.{u + 1} (Discrete (Y ⟶ Y)) from ⟨⟨𝟙 Y⟩⟩) := rfl
    have hmap : homOfStrongTrans (schemeStackMap f) = yoneda.map f := by
      ext b y
      rfl
    change pt (yoneda.obj (Spec (CommRingCat.of k)))
      (((schemeStackMap f).app (.mk (op Y))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Y ⟶ Y)) from ⟨⟨𝟙 Y⟩⟩)) = f
    have heval : pt (yoneda.obj (Spec (CommRingCat.of k)))
        (((schemeStackMap f).app (.mk (op Y))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Y ⟶ Y)) from ⟨⟨𝟙 Y⟩⟩)) =
        (homOfStrongTrans (schemeStackMap f)).app (op Y) (𝟙 Y) := rfl
    rw [heval, hmap]
    rfl
  have hFT : LocallyOfFiniteType (𝒳.atlasStr A) := by
    rw [hstr]
    haveI : Smooth f := SmoothOfRelativeDimension.smooth d f
    infer_instance
  -- The geometric point gives a scheme map `g : Spec K ⟶ Y`.
  let K := x.K
  let g : Spec (CommRingCat.of K) ⟶ Y := yoneda.preimage (homOfStrongTrans x.point)
  have hg : yoneda.map g = homOfStrongTrans x.point := yoneda.map_preimage _
  -- The fibre of the identity atlas over `x` is represented by `Spec K`.
  let T := Spec (CommRingCat.of K)
  let p₁ : yoneda.obj T ⟶ yoneda.obj Y := yoneda.map g
  let p₂ : yoneda.obj T ⟶ yoneda.obj T := 𝟙 _
  have hp : IsPullback p₁ p₂ (homOfStrongTrans idMap) (homOfStrongTrans x.point) := by
    rw [hIdHom, hg.symm]
    exact IsPullback.of_id_snd (f := p₁)
  have sub : ∀ (F : SchemePresheaf.{u}) (W : Scheme.{u})
      (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op W))) (p q : M ⟶ N),
      p = q := fun _ _ _ _ p q => Subsingleton.elim p q
  let isoEq : ∀ (F : SchemePresheaf.{u}) (W : Scheme.{u})
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op W))},
      pt F M = pt F N → (M ≅ N) :=
    fun F W _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F W _ _ _ _, sub F W _ _ _ _⟩
  have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
  have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj T).obj b),
      (homOfStrongTrans idMap).app b (p₁.app b z) =
        (homOfStrongTrans x.point).app b (p₂.app b z) := fun b z =>
    ConcreteCategory.congr_hom (hb b).1 z
  let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ :=
    fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
        CategoricalPullback (idMap.app ⟨b⟩).toFunctor (x.point.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)), mk (p₂.app b (pt _ (T := b.unop) z)),
        isoEq (yoneda.obj Y) b.unop (hc b (pt _ (T := b.unop) z))⟩
      map := fun {z z'} k =>
        { fst := homOfEq (yoneda.obj Y) (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
          snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
          w := sub (yoneda.obj Y) b.unop _ _ _ _ }
      map_id := fun _ => CategoricalPullback.hom_ext (sub _ _ _ _ _ _) (sub _ _ _ _ _ _)
      map_comp := fun _ _ => CategoricalPullback.hom_ext (sub _ _ _ _ _ _) (sub _ _ _ _ _ _) }
  let R : SpaceRep idMap x.point :=
    { space := yoneda.obj T
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj T
      equiv := E
      isEquivalence := fun b =>
        { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
          full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
            ((hb b).2.1 _ _ ⟨hom_eq (yoneda.obj Y) k.fst, hom_eq (yoneda.obj T) k.snd⟩),
            CategoricalPullback.hom_ext (sub _ _ _ _ _ _) (sub _ _ _ _ _ _)⟩⟩
          essSurj := ⟨fun c => by
            obtain ⟨z, hz₁, hz₂⟩ := (hb b).2.2 (pt (yoneda.obj Y) (T := b.unop) c.fst)
              (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq (yoneda.obj Y) c.iso.hom)
            exact ⟨mk z, ⟨CategoricalPullback.mkIso (isoEq (yoneda.obj Y) b.unop hz₁)
              (isoEq (yoneda.obj T) b.unop hz₂) (sub (yoneda.obj Y) b.unop _ _ _ _)⟩⟩⟩ }
      naturality := fun {b b'} u => NatIso.ofComponents
        (fun z => CategoricalPullback.mkIso
          (isoEq (yoneda.obj Y) b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
          (isoEq (yoneda.obj T) b'.unop (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
          (sub (yoneda.obj Y) b'.unop _ _ _ _))
        (fun _ => CategoricalPullback.hom_ext (sub _ _ _ _ _ _) (sub _ _ _ _ _ _)) }
  -- The witnesses: lift `u`, fibre point `ξ = 𝟙`, dimensions `a = d`, `b = 0`.
  let ξ : R.space.obj (op T) := 𝟙 T
  let c : CategoricalPullback (idMap.app ⟨op T⟩).toFunctor (x.point.app ⟨op T⟩).toFunctor :=
    (R.equiv (op T)).obj (mk ξ)
  let u : Spec (CommRingCat.of K) ⟶ A.U := pt (yoneda.obj Y) c.fst
  rw [hasDimensionAt_def]
  refine ⟨A, hFT, u, ?φ, R, ξ, ?iso, d, 0, ?dim, ?sdim, ?arith⟩
  · -- φ : the atlas sends the lift to the geometric point
    exact c.iso
  · -- the fibre representation sends ξ to the pullback object `{fst := u, snd := 𝟙, iso := φ}`
    exact ⟨Iso.refl _⟩
  · -- dimension of the atlas at the lift
    have hdim := Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field d f
      (u.base (IsLocalRing.closedPoint K))
    rw [topologicalKrullDimAt_eq_TauCeti] at hdim
    simpa [A, K] using hdim
  · -- dimension of the fibre `Spec K` is zero
    refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))⟩,
      IsLocalRing.closedPoint K, ?_, ?_⟩
    · -- the point of the fibre is the class of `ξ = 𝟙`
      rw [pointsMap_id]
      apply Points.sound
      have hL : IsSpecOfField (Spec (T.residueField (IsLocalRing.closedPoint K))) := by
        refine ⟨T.residueField (IsLocalRing.closedPoint K), ?_, ⟨Iso.refl _⟩⟩
        exact @Field.toIsField _ (Scheme.instFieldCarrierResidueField (X := T) (IsLocalRing.closedPoint K))
      refine ⟨Spec (T.residueField (IsLocalRing.closedPoint K)), hL, 𝟙 _,
        T.fromSpecResidueField (IsLocalRing.closedPoint K), ?_⟩
      simp [ξ, Category.id_comp]
      first
        | exact (Category.comp_id _).symm
        | (erw [Category.comp_id])
    · have h0 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 0
        (𝟙 T) (IsLocalRing.closedPoint K)
      have h1 := (topologicalKrullDimAt_eq_TauCeti (X := ↥T) (IsLocalRing.closedPoint K)).symm.trans h0
      simpa using h1
  · -- arithmetic
    simp

end HodgeAtoms

