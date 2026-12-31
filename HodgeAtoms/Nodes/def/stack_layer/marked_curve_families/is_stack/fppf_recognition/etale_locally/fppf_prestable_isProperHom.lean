module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.absolute_relocalized_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesGroupoid
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Properness descends from the given fppf prestable models by Stacks 0422, applied on
a bounded site containing an étale atlas and a schematic refinement of the cover. -/
@[blueprint "fppf_prestable_isProperHom"]
theorem fppf_prestable_isProperHom {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i))) :
    IsProperHom π := by
  classical
  have : Scheme.fppfPrecoverage.{u}.HasIsos := Scheme.hasIsos_fppfPrecoverage
  have : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  have hle : Scheme.etalePrecoverage.{u} ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
    at hcover
  obtain ⟨R, hR, hRle⟩ := hcover
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨𝒞, rfl⟩ := hR
  have hfac (k : 𝒞.I₀) : ∃ (i : ι) (g : 𝒞.X k ⟶ U i), 𝒞.f k = g ≫ f i :=
    (Sieve.mem_ofArrows_iff U f _).mp (hRle _ _ (Presieve.ofArrows.mk k))
  choose idx g hg using hfac
  choose 𝒰 h𝒰 using fun k => (F (idx k)).etaleLocally
  let 𝒟 (k : 𝒞.I₀) : Scheme.Cover Scheme.fppfPrecoverage (𝒞.X k) :=
    { toPreZeroHypercover := ((𝒰 k).pullback₁ (g k)).toPreZeroHypercover
      mem₀ := hle _ ((𝒰 k).pullback₁ (g k)).mem₀ }
  let 𝒲 : Scheme.Cover Scheme.fppfPrecoverage T := 𝒞.bind 𝒟
  have hW : (∀ x : T, ∃ i, x ∈ Set.range (𝒲.f i)) ∧
      ∀ i, Flat (𝒲.f i) ∧ LocallyOfFinitePresentation (𝒲.f i) :=
    (Scheme.presieve₀_mem_precoverage_iff (P := @Flat ⊓ @LocallyOfFinitePresentation)
      𝒲.toPreZeroHypercover).mp 𝒲.mem₀
  -- One member through each point gives a small covering family.
  choose j hj using hW.1
  let V (x : T) := 𝒲.X (j x)
  let w (x : T) : V x ⟶ T := 𝒲.f (j x)
  have hmodels (x : T) : ∃ (P : PointedPrestableFamily (V x) n)
      (b : yoneda.obj P.total ⟶ X), IsPullback b (yoneda.map P.toBase) π (yoneda.map (w x)) := by
    change ∃ (P : PointedPrestableFamily (𝒲.X (j x)) n)
      (b : yoneda.obj P.total ⟶ X),
        IsPullback b (yoneda.map P.toBase) π (yoneda.map (𝒲.f (j x)))
    rcases j x with ⟨k, i⟩
    obtain ⟨P, e₀, he₀, -⟩ := h𝒰 k i
    let q : (F (idx k)).space.left.obj ⟶ yoneda.obj (U (idx k)) :=
      (F (idx k)).space.hom.hom
    let e : pullback q (yoneda.map ((𝒰 k).f i)) ≅ yoneda.obj P.total := e₀
    have he : e.hom ≫ yoneda.map P.toBase = pullback.snd q (yoneda.map ((𝒰 k).f i)) := he₀
    have he' : e.inv ≫ pullback.snd q (yoneda.map ((𝒰 k).f i)) = yoneda.map P.toBase := by
      rw [← he, e.inv_hom_id_assoc]
    have hP : IsPullback (e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)))
        (yoneda.map P.toBase) q (yoneda.map ((𝒰 k).f i)) := by
      refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl he'
      rw [Category.assoc, pullback.condition, ← Category.assoc, he']
    let c := pullback.fst (g k) ((𝒰 k).f i)
    let d := pullback.snd (g k) ((𝒰 k).f i)
    have hbase : yoneda.map d ≫ (yoneda.map ((𝒰 k).f i) ≫ yoneda.map (f (idx k))) =
        yoneda.map (c ≫ 𝒞.f k) := by
      simp only [← yoneda.map_comp]
      apply congrArg yoneda.map
      rw [hg k, ← Category.assoc, ← pullback.condition, Category.assoc]
    have hh := ((IsPullback.of_hasPullback P.toBase d).map yoneda).paste_horiz
      (hP.paste_horiz (ha (idx k)))
    change IsPullback _ _ π
      (yoneda.map d ≫ (yoneda.map ((𝒰 k).f i) ≫ yoneda.map (f (idx k)))) at hh
    rw [hbase] at hh
    exact ⟨P.pullback d, _, hh⟩
  choose P b hb using hmodels
  obtain ⟨A, a₀, ha₀⟩ := hX.exists_etaleAtlas
  let bounds : Set Scheme.{u} := {Stacks.AlgebraicGeometry.integerBase, T, A} ∪ Set.range V ∪
    Set.range (fun x => (P x).total)
  have : Small.{u} bounds := by dsimp only [bounds]; infer_instance
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing bounds
  have hZ : B.Contains Stacks.AlgebraicGeometry.integerBase := hB _ (by simp [bounds])
  have hT : B.Contains T := hB _ (by simp [bounds])
  have hA : B.Contains A := hB _ (by simp [bounds])
  have hV (x : T) : B.Contains (V x) := hB _ (by
    exact Or.inl (Or.inr ⟨x, rfl⟩))
  have hP (x : T) : B.Contains (P x).total := hB _ (Or.inr ⟨x, rfl⟩)
  let atlas : EtalePresentation X := ⟨A, a₀, ha₀⟩
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ
  let gT : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
  let T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Over.mk gT
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B T hT X hX π atlas hA
  let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT := ⟨_, hG⟩
  let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ gT).obj G
  let r := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hZ T₀ D
  obtain ⟨eX, heX⟩ := absolute_relocalized_restriction B hZ T hT X π hG
  apply (StacksBridge.isProperHom_iff_isProper_spaceRestriction
    B Stacks.AlgebraicGeometry.integerBase hZ T₀ X hX π atlas hA hG).2
  change Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hZ r.hom
  let V₀ (x : T) : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ :=
    Stacks.AlgebraicGeometry.siteObject B Stacks.AlgebraicGeometry.integerBase hZ (hV x) (specULiftZIsTerminal.from (V x))
  let Y₀ (x : T) : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ :=
    Stacks.AlgebraicGeometry.siteObject B Stacks.AlgebraicGeometry.integerBase hZ (hP x) (specULiftZIsTerminal.from (P x).total)
  let w₀ (x : T) : V₀ x ⟶ T₀ :=
    Over.homMk (ObjectProperty.homMk (w x))
      (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
  let q₀ (x : T) : Y₀ x ⟶ V₀ x :=
    Over.homMk (ObjectProperty.homMk (P x).toBase)
      (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
  -- Restrict the cartesian squares as presheaves, identifying the represented corners
  -- using full faithfulness of the inclusion of bounded schemes over the terminal base.
  let hK : K.FullyFaithful :=
    { preimage := fun l => Over.homMk (ObjectProperty.homMk l)
        (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
      map_preimage := fun _ => rfl
      preimage_map := fun _ => Over.OverMorphism.ext rfl }
  let eY (Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) : yoneda.obj Y ≅ K.op ⋙ yoneda.obj (K.obj Y) :=
    NatIso.ofComponents (fun W => (hK.homEquiv (X := W.unop) (Y := Y)).toIso) (by
      intro W W' l
      ext m
      exact K.map_comp l.unop m)
  let restrict := (Functor.whiskeringLeft _ _ (Type u)).obj K.op
  have heY {Y Z : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (l : Y ⟶ Z) :
      (eY Y).hom ≫ restrict.map (yoneda.map (K.map l)) = yoneda.map l ≫ (eY Z).hom := by
    ext W m
    exact (K.map_comp m l).symm
  have hr : eX.hom ≫ restrict.map π = r.hom ≫ (eY T₀).hom := by
    ext W x
    exact heX W.unop x
  let b₀ (x : T) : yoneda.obj (Y₀ x) ⟶ D.obj.left :=
    (eY (Y₀ x)).hom ≫ restrict.map (b x) ≫ eX.inv
  have hb₀ (x : T) :
      IsPullback (b₀ x) (yoneda.map (q₀ x)) r.hom (yoneda.map (w₀ x)) := by
    have h := (hb x).map restrict
    refine h.of_iso' (eY (Y₀ x)) eX (eY (V₀ x)) (eY T₀) ?_ (heY (q₀ x)) hr (heY (w₀ x))
    simp [b₀]
  have hw (x : T) : Flat (w x) ∧ LocallyOfFinitePresentation (w x) := hW.2 (j x)
  exact Stacks.AlgebraicGeometry.SpacesDescent.of_forall_isPullback_of_isLocalAtTarget (hS := hZ)
    (Stacks.AlgebraicGeometry.Space.properProperty B Stacks.AlgebraicGeometry.integerBase hZ) D.property r.hom V₀ w₀
    (fun x => (hw x).1) (fun x => (hw x).2) (fun x => ⟨x, hj x⟩)
    (fun x => yoneda.obj (Y₀ x)) (fun x => Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase hZ (Y₀ x))
    b₀ (fun x => yoneda.map (q₀ x)) hb₀
    (fun x => Stacks.AlgebraicGeometry.Space.isProper_yoneda_map B Stacks.AlgebraicGeometry.integerBase hZ (q₀ x)
      (show IsProper (P x).toBase from inferInstance))

end HodgeAtoms.Stack
