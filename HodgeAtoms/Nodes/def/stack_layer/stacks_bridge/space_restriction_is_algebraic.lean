module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import StacksFrontier.AlgebraicGeometry.Spaces.OpenCover
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S}

/-- The membership condition of a section of the restriction, applied to a restriction of it. -/
private theorem q_map_eq {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : (spaceRestriction B S hS F q).toFunctor.obj (op X)) {W : Scheme.{u}}
    (p : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X) :
    q.app (op W) (F.map p.op x.1) = p ≫ B.inclusion.map X.hom := by
  rw [NatTrans.naturality_apply]
  change p ≫ q.app _ x.1 = _
  exact congrArg (p ≫ ·) ((mem_spaceRestriction_iff B S hS F q (op X) x.1).1 x.2)

/-- A pullback square of presheaves on all schemes, of two sections of the restriction, restricts
to a pullback square on the big fppf site of `S`, with the same scheme and maps. -/
theorem restrict_isPullback {X T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (x : (spaceRestriction B S hS F q).toFunctor.obj (op X))
    (t : (spaceRestriction B S hS F q).toFunctor.obj (op T))
    {W : Scheme.{u}} (p₁ : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)
    (p₂ : W ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)
    (hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂) (yonedaEquiv.symm x.1)
      (yonedaEquiv.symm t.1)) :
    B.Contains W ∧
    ∃ (W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (fst : W' ⟶ X) (snd : W' ⟶ T),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W' = W ∧
      HEq ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fst) p₁ ∧
      HEq ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd) p₂ ∧
      (∀ P : MorphismProperty Scheme.{u}, P p₂ → P ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd)) ∧
      IsPullback (yoneda.map fst) (yoneda.map snd) (yonedaEquiv.symm x)
        (yonedaEquiv.symm t) := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  -- the square commutes in `F`
  have hw : F.map p₁.op x.1 = F.map p₂.op t.1 := by
    have := hpb.w
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at this
    exact yonedaEquiv.symm.injective this
  have hq : p₁ ≫ B.inclusion.map X.hom = p₂ ≫ B.inclusion.map T.hom := by
    rw [← q_map_eq x p₁, ← q_map_eq t p₂, hw]
  -- the scheme `W` lies in `B`: it is a monomorphism into `X ×_S T`
  have hW : B.Contains W := by
    let m := pullback.lift p₁ p₂ hq
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ p₁ = k' ≫ p₁ := by
        simpa [m] using congrArg (· ≫ pullback.fst _ _) hk
      have e₂ : k ≫ p₂ = k' ≫ p₂ := by
        simpa [m] using congrArg (· ≫ pullback.snd _ _) hk
      exact Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z))) (x₁ := k) (y₁ := k')
        e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ X.left.property T.left.property)
  let W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hW (p₂ ≫ B.inclusion.map T.hom)
  let snd : W' ⟶ T := Over.homMk (ObjectProperty.homMk p₂) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; rfl))
  let fst : W' ⟶ X := Over.homMk (ObjectProperty.homMk p₁) (B.inclusion.map_injective (by
    rw [Functor.map_comp]; exact hq))
  have hfst : ι.map fst = p₁ := rfl
  have hsnd : ι.map snd = p₂ := rfl
  refine ⟨hW, W', fst, snd, rfl, ?_, ?_, fun P hP => hP, ?_⟩
  · exact HEq.rfl
  · exact HEq.rfl
  have w : yoneda.map fst ≫ yonedaEquiv.symm x = yoneda.map snd ≫ yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
    exact congrArg _ (Subtype.ext hw)
  refine Stacks.CategoryTheory.Presheaf.isPullback_of_forall_app w (fun Y => ?_)
  have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app Y) w, ?_, ?_⟩
  · rintro h h' ⟨e₁, e₂⟩
    apply ι.map_injective
    refine Types.ext_of_isPullback hY ?_ ?_
    · change ι.map h ≫ p₁ = ι.map h' ≫ p₁
      rw [← hfst, ← ι.map_comp, ← ι.map_comp]
      exact congrArg ι.map e₁
    · change ι.map h ≫ p₂ = ι.map h' ≫ p₂
      rw [← hsnd, ← ι.map_comp, ← ι.map_comp]
      exact congrArg ι.map e₂
  · intro f g e
    have e' : F.map (ι.map f).op x.1 = F.map (ι.map g).op t.1 := congrArg Subtype.val e
    obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY (ι.map f) (ι.map g) e'
    change k ≫ p₁ = ι.map f at hk₁
    change k ≫ p₂ = ι.map g at hk₂
    let h : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k) (B.inclusion.map_injective (by
      rw [Functor.map_comp]
      change k ≫ p₂ ≫ B.inclusion.map T.hom = _
      rw [← Category.assoc, hk₂, ← Over.w g]
      rfl))
    refine ⟨h, ι.map_injective ?_, ι.map_injective ?_⟩
    · change ι.map (h ≫ fst) = ι.map f
      rw [ι.map_comp, hfst, ← hk₁]
      rfl
    · change ι.map (h ≫ snd) = ι.map g
      rw [ι.map_comp, hsnd, ← hk₂]
      rfl

/-- The restriction of an fppf sheaf on all schemes is a sheaf on the big fppf site of `S`. -/
private theorem isSheaf_spaceRestriction (hF : Presheaf.IsSheaf Scheme.fppfTopology F) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) (spaceRestriction B S hS F q).toFunctor := by
  have : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} := bigFppfOver_toScheme_isContinuous_fppf B S hS
  have hF' := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} F hF
  have hY := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} (yoneda.obj S)
    (Scheme.fppfTopology.{u}.yoneda.obj S).property
  rw [isSheaf_iff_isSheaf_of_type] at hF' hY ⊢
  rw [Subfunctor.isSheaf_iff _ hF']
  intro X s hs
  rw [mem_spaceRestriction_iff]
  refine (hY _ hs).isSeparatedFor.ext (fun Y f hf => ?_)
  have h1 := (mem_spaceRestriction_iff B S hS F q (op Y) _).1 hf
  have h2 := NatTrans.naturality_apply q ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f).op s
  have h3 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ q.app _ s = B.inclusion.map Y.hom :=
    h2.symm.trans h1
  change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ q.app _ s =
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ B.inclusion.map X.unop.hom
  rw [h3, ← Over.w f]
  rfl

/-- An étale presentation `π` of `F` whose scheme lies in `B` gives a chart of the restriction of
`F` to the big fppf site of `S`: an object `V` of that site whose scheme is `π.U` (over `S`
through `π.a ≫ q`) and a section `x` of the restriction over `V`, such that every property of
morphisms of schemes respecting isomorphisms which holds of `π.a` after every base change by a
scheme holds of `x` after every base change by an object of the site. -/
theorem exists_chart_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj S)
    (π : EtalePresentation F) (hπ : B.Contains π.U) :
    ∃ (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : (spaceRestriction B S hS F q).toFunctor.obj (op V))
      (e : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V ≅ π.U),
      e.hom ≫ yonedaEquiv (π.a ≫ q) = B.inclusion.map V.hom ∧
      ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso], MorphismProperty.presheaf P π.a →
        MorphismProperty.presheaf (P.inverseImage (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))
          (yonedaEquiv.symm x) := by
  let U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hπ (yonedaEquiv (π.a ≫ q))
  let x₀ : (spaceRestriction B S hS F q).toFunctor.obj (op U') :=
    ⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
      (mem_spaceRestriction_iff B S hS F q (op U') _).2 rfl⟩
  refine ⟨U', x₀, Iso.refl _, by simp [U'], ?_⟩
  intro P _ hP
  refine MorphismProperty.relative.of_exists (fun T g => ?_)
  obtain ⟨W, p₂, fstT, hpb⟩ := hP.rep (yonedaEquiv.symm (yonedaEquiv g).1)
  have hP2 := hP.property _ fstT p₂ hpb
  rw [← yoneda.map_preimage fstT] at hpb
  have hpb' : IsPullback (yoneda.map (yoneda.preimage fstT)) (yoneda.map p₂)
      (yonedaEquiv.symm x₀.1) (yonedaEquiv.symm (yonedaEquiv g).1) := by
    simpa [x₀] using hpb
  obtain ⟨-, W', fst, snd, -, -, -, hP', h⟩ := restrict_isPullback x₀ (yonedaEquiv g) _ p₂ hpb'
  exact ⟨W', yoneda.map fst, snd, by simpa using h, hP' P hP2⟩

/-- Let `F` be a TauCeti algebraic space (a presheaf of sets on all schemes) over a scheme `S`
of the big fppf site `B` (through `q : F ⟶ h_S`), with an étale presentation by a scheme of
`B`. Then its restriction to the big fppf site of `S` is an algebraic space over `S` in the
sense of StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_is_algebraic"]
theorem isAlgebraicSpace_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj S) (π : EtalePresentation F) (hπ : B.Contains π.U) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (spaceRestriction B S hS F q).toFunctor := by
  refine ⟨isSheaf_spaceRestriction hF.isSheaf, ?_, ?_⟩
  · refine Stacks.AlgebraicGeometry.Space.relativelyRepresentable_diag_of_forall (fun X u Y v => ?_)
    obtain ⟨W, p₂, fstT, hpb⟩ := hF.representableDiagonal.relativelyRepresentable
      (yonedaEquiv.symm (yonedaEquiv u).1) (yonedaEquiv.symm (yonedaEquiv v).1)
    rw [← yoneda.map_preimage fstT] at hpb
    obtain ⟨-, W', fst, snd, -, -, -, -, h⟩ :=
      restrict_isPullback (yonedaEquiv u) (yonedaEquiv v) _ p₂ hpb
    refine ⟨W', snd, yoneda.map fst, ?_⟩
    simpa using h
  · obtain ⟨U', x₀, -, -, key⟩ := exists_chart_spaceRestriction B S hS F q π hπ
    exact ⟨U', yonedaEquiv.symm x₀, key _ π.isEtaleAtlas.surjective,
      key _ π.isEtaleAtlas.etale⟩

end HodgeAtoms.Stack.StacksBridge
