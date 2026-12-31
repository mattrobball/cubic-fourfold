module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.is_groupoid_valued
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-!
# A smooth atlas of `[P/G]` of finite type over the base

For the quotient stack `[P/G]` of a group scheme `G` over a scheme `S` acting on a scheme `P` that
is of finite type over `S`, there is a smooth atlas whose atlas scheme is `P` itself and whose
structure map to `S` is quasi-compact and locally of finite type.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Pseudofunctor.StrongTrans
open scoped MonObj

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The trivial-torsor object of `[P/G]` over `P`, assembled from
`def.stack_layer.quotient_stack.trivial_torsor`. -/
private noncomputable def quotientTrivialObj (G P : Over S) [GrpObj G] [ModObj G P]
    [Smooth G.hom] : QuotientStackObj G P P :=
  ⟨G ⊗ P, snd G P, TauCeti.freeModObj G P,
    (trivialTorsor_isFppfGTorsor G P).1, γ[G, P], (trivialTorsor_isFppfGTorsor G P).2.1⟩

/-- The atlas map `h_P ⟶ [P/G]` induced by Yoneda from the trivial-torsor object over `P`. -/
noncomputable def quotientAtlasMap (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    (schemeStack P.left).toSchPseudofunctor.StrongTrans
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)).X.toSchPseudofunctor :=
  ((TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv P.left
    (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).X).inverse).obj
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
      (quotientTrivialObj G P))

/-- A section of a torsor object pulls back to a section of its base change: if
`s ≫ x.π = t`, then `pullback.lift s (𝟙 _)` is a section of the pulled-back torsor,
and its `eps` leg is `s ≫ x.eps`. -/
private theorem pullbackObj_section {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (t : T' ⟶ T) (x : QuotientStackObj G P T) (s : T' ⟶ x.E) (hs : s ≫ x.π = t) :
    ∃ s' : T' ⟶ (QuotientStack.pullbackObj t x).E,
      s' ≫ (QuotientStack.pullbackObj t x).π = 𝟙 T' ∧
      s' ≫ (QuotientStack.pullbackObj t x).eps = s ≫ x.eps := by
  have hcompat : s ≫ x.π = 𝟙 T' ≫ t := by
    rw [Category.id_comp]
    exact hs
  refine ⟨pullback.lift s (𝟙 T') hcompat, ?_, ?_⟩
  · show pullback.lift s (𝟙 T') hcompat ≫ pullback.snd x.π t = 𝟙 T'
    exact pullback.lift_snd s (𝟙 T') hcompat
  · show pullback.lift s (𝟙 T') hcompat ≫ (pullback.fst x.π t ≫ x.eps) = s ≫ x.eps
    rw [← Category.assoc, pullback.lift_fst]

/-- A section of a torsor object transports along an equality of slice bases to a
section of the transported torsor object; the `eps` leg transports as a morphism. -/
private theorem section_transport {G P B B' : Over S} [GrpObj G] [ModObj G P]
    (h : B = B') (x : QuotientStackObj G P B) (s : B ⟶ x.E)
    (hπ : s ≫ x.π = 𝟙 B) (φ : B ⟶ P) (heps : s ≫ x.eps = φ) :
    ∃ s' : B' ⟶ (h ▸ x : QuotientStackObj G P B').E,
      s' ≫ (h ▸ x : QuotientStackObj G P B').π = 𝟙 B' ∧
      s' ≫ (h ▸ x : QuotientStackObj G P B').eps = (h ▸ φ : B' ⟶ P) := by
  cases h
  exact ⟨s, hπ, heps⟩

/-- If a fibre object of the slice extension at `P.left` is the `mk` presentation of
the pullback of `x` along the identity of `P`, and `s` is a section of `x` with both
legs the identity, then the torsor read off from that fibre object (transported to
the slice base `Over.mk (g a)`, as in `quotientPointRep`) has a section over
`P.left` whose two legs are the identity. -/
private theorem section_of_mk_pullback {G P : Over S} [GrpObj G] [ModObj G P]
    (x : QuotientStackObj G P P) (s : P ⟶ x.E)
    (hπ : s ≫ x.π = 𝟙 P) (heps : s ≫ x.eps = 𝟙 P)
    {a : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
        (quotientSlice G P)).Fiber P.left}
    (ha : a = HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
      (QuotientStack.pullbackObj (𝟙 P) x)) :
    ∃ s' : P.left ⟶
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq a).symm ▸
          a.1.fiber : QuotientStackObj G P
            (Over.mk (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              a))).E.left,
      s' ≫ ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
            a).symm ▸ a.1.fiber : QuotientStackObj G P
            (Over.mk (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              a))).π.left = 𝟙 P.left ∧
      s' ≫ ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
            a).symm ▸ a.1.fiber : QuotientStackObj G P
            (Over.mk (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              a))).eps.left = 𝟙 P.left := by
  subst ha
  obtain ⟨s₁, hs₁π, hs₁ε⟩ := pullbackObj_section (𝟙 P) x s hπ
  have hs₁ε' : s₁ ≫ (QuotientStack.pullbackObj (𝟙 P) x).eps = 𝟙 P := hs₁ε.trans heps
  have hbase : P = Over.mk (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk
          (F := quotientSlice G P) P.hom
          (QuotientStack.pullbackObj (𝟙 P) x))) :=
    HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk
        (F := quotientSlice G P) P.hom
        (QuotientStack.pullbackObj (𝟙 P) x))
  obtain ⟨s₂, hs₂π, hs₂ε⟩ := section_transport hbase
    (QuotientStack.pullbackObj (𝟙 P) x) s₁ hs₁π (𝟙 P) hs₁ε'
  have cast_left : ∀ {B B' : Over S} (h : B = B') (ψ : B ⟶ P),
      ((h ▸ ψ : B' ⟶ P)).left =
        eqToHom (congrArg Over.left h).symm ≫ ψ.left := by
    intro B B' h ψ
    cases h
    simp
  have eqToHom_self : ∀ {X : Scheme.{u}} (e : X = X), eqToHom e = 𝟙 X := by
    intro X e
    cases e
    simp
  refine ⟨s₂.left, ?_, ?_⟩
  · exact congrArg (fun f => f.left) hs₂π
  · trans ((hbase ▸ (𝟙 P) : _ ⟶ P)).left
    · exact congrArg (fun f => f.left) hs₂ε
    · rw [cast_left hbase (𝟙 P)]
      have hid : eqToHom (congrArg Over.left hbase).symm = 𝟙 P.left :=
        eqToHom_self _
      show eqToHom (congrArg Over.left hbase).symm ≫ (𝟙 P.left) = 𝟙 P.left
      rw [hid]
      simp

/-- The torsor classifying the quotient atlas map at the identity of `P` — the pullback
of the trivial torsor along the identity — has a section over `P.left` whose two legs
(`π` and `eps`) are the identity. -/
private theorem quotientAtlasMap_identityLift (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    ∃ s : P.left ⟶
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
            (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))).symm ▸
          (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)).1.fiber :
          QuotientStackObj G P (Over.mk
            (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))))).E.left,
      s ≫ ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
            (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))).symm ▸
          (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)).1.fiber :
          QuotientStackObj G P (Over.mk
            (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))))).π.left =
        𝟙 P.left ∧
      s ≫ ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
            (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))).symm ▸
          (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)).1.fiber :
          QuotientStackObj G P (Over.mk
            (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
              (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩))))).eps.left =
        𝟙 P.left := by
  let s₀ : P ⟶ G ⊗ P := CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P)
  obtain ⟨hs₀π, hs₀ε⟩ := (trivialTorsor_isFppfGTorsor G P).2.2
  have hsπ0 : s₀ ≫ (quotientTrivialObj G P).π = 𝟙 P := hs₀π
  have hsε0 : s₀ ≫ (quotientTrivialObj G P).eps = 𝟙 P := hs₀ε
  have ha : ((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩) =
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
        (QuotientStack.pullbackObj (𝟙 P) (quotientTrivialObj G P)) := by
    have e : ((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩) =
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
            (quotientSlice G P)).map (𝟙 P.left).op.toLoc).toFunctor.obj
          (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
            (quotientTrivialObj G P)) := rfl
    rw [e, sliceExtension_map_obj]
    exact (pullObj_mk (F := quotientSlice G P) (Y := P) (w₁ := P.hom)
      (f₁ := 𝟙 P) (x₁ := quotientTrivialObj G P)).symm
  exact section_of_mk_pullback (quotientTrivialObj G P) s₀ hsπ0 hsε0 ha

/-- The fibre object of the quotient atlas map at the identity of `P` — the pullback of the
trivial torsor along the identity — has a section over `P.left` whose two legs (`π`, read
with the fibre-base equality, and `eps`) are the identity. -/
theorem quotientAtlasMap_section (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    ∃ σ : P.left ⟶
        (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 P.left)))).1.fiber.E.left,
      σ ≫ ((((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 P.left)))).1.fiber.π.left ≫
          eqToHom (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 P.left)))).2) = 𝟙 P.left ∧
      σ ≫ (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 P.left)))).1.fiber.eps.left = 𝟙 P.left := by
  let s₀ : P ⟶ G ⊗ P := CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P)
  obtain ⟨hs₀π, hs₀ε⟩ := (trivialTorsor_isFppfGTorsor G P).2.2
  have hsπ0 : s₀ ≫ (quotientTrivialObj G P).π = 𝟙 P := hs₀π
  have hsε0 : s₀ ≫ (quotientTrivialObj G P).eps = 𝟙 P := hs₀ε
  have ha : ((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 P.left))) =
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
        (QuotientStack.pullbackObj (𝟙 P) (quotientTrivialObj G P)) := by
    have e : ((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 P.left))) =
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
            (quotientSlice G P)).map (𝟙 P.left).op.toLoc).toFunctor.obj
          (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
            (quotientTrivialObj G P)) := rfl
    rw [e, sliceExtension_map_obj]
    exact (pullObj_mk (F := quotientSlice G P) (Y := P) (w₁ := P.hom)
      (f₁ := 𝟙 P) (x₁ := quotientTrivialObj G P)).symm
  obtain ⟨s₁, hs₁π, hs₁ε⟩ := pullbackObj_section (𝟙 P) (quotientTrivialObj G P) s₀ hsπ0
  have hs₁ε' : s₁ ≫ (QuotientStack.pullbackObj (𝟙 P) (quotientTrivialObj G P)).eps = 𝟙 P :=
    hs₁ε.trans hsε0
  rw [ha]
  refine ⟨s₁.left, ?_, ?_⟩
  · have h2 : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
        (QuotientStack.pullbackObj (𝟙 P) (quotientTrivialObj G P)) :
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj
          (quotientSlice G P)).Fiber P.left)).2) = rfl :=
    rfl
    rw [h2]
    simp only [eqToHom_refl, Category.comp_id]
    exact congrArg (fun f => f.left) hs₁π
  · exact congrArg (fun f => f.left) hs₁ε'

/-- Two maps from a scheme stack `h_U` to a stack in groupoids are isomorphic when a
representation of their 2-fibre product has a point over `U` whose two projections to `h_U`
are the identity: the fibre-product object at that point carries an isomorphism between the
two maps' values at the identity, which lifts by 2-Yoneda. -/
theorem nonempty_iso_of_spaceRep_point {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (f g : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (R : SpaceRep f g)
    (z : R.space.obj (op U)) (h₁ : R.toSource.app (op U) z = 𝟙 U)
    (h₂ : R.toBase.app (op U) z = 𝟙 U) : Nonempty (f ≅ g) := by
  rw [SpaceRep.toSource_app] at h₁
  rw [SpaceRep.toBase_app] at h₂
  have hfst : ((R.equiv (op U)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op U))) from ⟨⟨z⟩⟩)).fst =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op U)).symm (𝟙 U) :=
    (Equiv.eq_symm_apply _).2 h₁
  have hsnd : (R.objOf z).snd =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op U)).symm (𝟙 U) :=
    (Equiv.eq_symm_apply _).2 h₂
  have hf : (StackInGroupoids.yonedaEquiv U X).functor.obj f =
      (f.app ⟨op U⟩).toFunctor.obj (R.objOf z).fst := by
    rw [StackInGroupoids.yonedaEquiv_functor]
    exact congrArg (f.app ⟨op U⟩).toFunctor.obj hfst.symm
  have hg : (StackInGroupoids.yonedaEquiv U X).functor.obj g =
      (g.app ⟨op U⟩).toFunctor.obj (R.objOf z).snd := by
    rw [StackInGroupoids.yonedaEquiv_functor]
    exact congrArg (g.app ⟨op U⟩).toFunctor.obj hsnd.symm
  exact ⟨(StackInGroupoids.yonedaEquiv U X).fullyFaithfulFunctor.preimageIso
    (eqToIso hf ≪≫ (R.objOf z).iso ≪≫ eqToIso hg.symm)⟩

/-- The atlas map is representable by algebraic spaces, smooth and surjective on étale
presentations: over a test object given by a torsor `y₀`, the fibre product is represented by
the total space of `y₀`, with structure map `y₀.π`. -/
theorem quotientAtlasMap_isRepresentable (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] :
    IsRepresentableWith (HoldsViaSome @Smooth) (quotientAtlasMap G P) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (quotientAtlasMap G P) := by
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G P
  have hF : IsGroupoidValued (schemeStack P.left).toSchPseudofunctor := fun _ => inferInstance
  have hG : IsGroupoidValued (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).X.toSchPseudofunctor :=
    quotientStack_isGroupoidValued G P
  obtain ⟨R₀, e₀, hsrc, hbase⟩ := hrep P.left (quotientAtlasMap G P)
  obtain ⟨s, hsπ, hsε⟩ := quotientAtlasMap_identityLift G P
  have hz₁ : R₀.toSource.app (op P.left) (e₀.inv.app (op P.left) s) = 𝟙 P.left := by
    have h := congrArg (fun φ => φ.app (op P.left) s) hsrc
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans hsε
  have hz₂ : R₀.toBase.app (op P.left) (e₀.inv.app (op P.left) s) = 𝟙 P.left := by
    have h := congrArg (fun φ => φ.app (op P.left) s) hbase
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans hsπ
  obtain ⟨i⟩ := nonempty_iso_of_spaceRep_point πP (quotientAtlasMap G P) R₀
    (e₀.inv.app (op P.left) s) hz₁ hz₂
  have key : ∀ (Pr : MorphismProperty Scheme.{u}),
      (∀ {T : Over S} (Q : QuotientStackObj G P T), Pr Q.π.left) →
        IsRepresentableWith (HoldsViaSome Pr) πP := by
    intro Pr hPr
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, e, -, hbase⟩ := hrep T t
    refine ⟨R, ⟨_, e.inv, Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩
    rw [hbase, Functor.preimage_map]
    exact hPr _
  exact ⟨isRepresentableWith_of_iso i (key _ fun Q => fppfTorsor_smooth (G := G) Q.π),
    isRepresentableWith_of_iso i (key _ fun Q => Q.isTorsor.isSurjective)⟩

/-- The structure map of the trivial-torsor atlas is the given map `P ⟶ S`. -/
theorem quotientAtlasMap_atlasStr (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) (quotientAtlasMap G P))
    (hs' : IsRepresentableWith (HoldsViaSome @Surjective) (quotientAtlasMap G P)) :
    (StackOver.ofSlice (quotientSlice G P)
      (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
      (quotientSlice_isStack G P)).atlasStr
      ⟨P.left, quotientAtlasMap G P, hs, hs'⟩ = P.hom := by
  have h1 : ∀ (b : Scheme.{u}) (u : b ⟶ P.left),
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
        (((quotientAtlasMap G P).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk u))) = u ≫ P.hom := by
    intro b u
    have e : ((quotientAtlasMap G P).app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk u)) =
        ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (quotientSlice G P)).map u.op.toLoc).toFunctor.obj
          (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk P.hom
            (quotientTrivialObj G P)) := rfl
    rw [e, sliceExtension_map_obj]
    rfl
  simp [StackOver.atlasStr, StackOver.str, StackOver.ofSlice, sliceToBase, h1]
  rfl

/-- For the quotient stack `[P/G]` with `P` of finite type over `S`, a smooth atlas whose
atlas scheme is `P` itself and whose structure map to `S` is quasi-compact and locally of
finite type. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas"]
theorem quotientStackByGroupScheme_finiteTypeAtlas (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] :
    ∃ A : SmoothAtlas
        (StackOver.ofSlice (quotientSlice G P)
          (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
          (quotientSlice_isStack G P)).X.toSchPseudofunctor,
      A.U = P.left ∧
      QuasiCompact
        ((StackOver.ofSlice (quotientSlice G P)
          (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
          (quotientSlice_isStack G P)).atlasStr A) ∧
      LocallyOfFiniteType
        ((StackOver.ofSlice (quotientSlice G P)
          (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
          (quotientSlice_isStack G P)).atlasStr A) := by
  refine ⟨⟨P.left, quotientAtlasMap G P, (quotientAtlasMap_isRepresentable G P).1,
    (quotientAtlasMap_isRepresentable G P).2⟩, rfl, ?_, ?_⟩
  · rw [quotientAtlasMap_atlasStr G P (quotientAtlasMap_isRepresentable G P).1
      (quotientAtlasMap_isRepresentable G P).2]
    infer_instance
  · rw [quotientAtlasMap_atlasStr G P (quotientAtlasMap_isRepresentable G P).1
      (quotientAtlasMap_isRepresentable G P).2]
    infer_instance

end HodgeAtoms.Stack
