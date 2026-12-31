module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api

/-! # Atlas facts from the conormal quotient atlas predicate

From `isConormalQuotientAtlas d Q atlas`, the chart atlas `atlas` of the stack `Q` is
2-isomorphic to the standard atlas of the conormal translation quotient, and is
representable smooth and surjective. -/

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The identity morphism of the stack of a scheme satisfies `HoldsViaSome P` when `P` holds for
identities of schemes. -/
theorem holdsViaSome_id {P : MorphismProperty Scheme.{u}} (hP : ∀ S : Scheme.{u}, P (𝟙 S))
    (S : Scheme.{u}) : HoldsViaSome P (𝟙 (yoneda.obj S)) := by
  refine ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, ?_⟩
  have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
  rw [hid]
  exact hP S

/-- A fibrewise equivalence of stacks in groupoids is representable with `HoldsViaSome P` when
`P` holds for identities of schemes. -/
theorem isRepresentableWith_of_fiberwiseEquiv_holdsViaSome {P : MorphismProperty Scheme.{u}}
    (hP : ∀ S : Scheme.{u}, P (𝟙 S)) {X Y : StackInGroupoids.{u}} (e : StackInGroupoids.Hom X Y)
    (he : e.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome P) e :=
  IsRepresentableWith.of_fiberwiseEquiv e he (HoldsViaSome P) (fun S => holdsViaSome_id hP S)

/-- Two maps from the stack of the conormal cone into the conormal translation quotient that
come from `isConormalQuotientAtlasAlong` witnesses are 2-isomorphic: their values at the
identity of the cone are both trivial torsors at that point. -/
theorem nonempty_iso_of_isConormalQuotientAtlasAlong
    {U : Scheme.{u}} {I V : QuasicoherentSheaf U} {d : I ⟶ V}
    {Q Q' : StackOver U}
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor}
    {atlas' : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q'.X.toSchPseudofunctor}
    {φ : StackOver.Hom Q (conormalTranslationQuotient d)}
    {φ' : StackOver.Hom Q' (conormalTranslationQuotient d)}
    (h : isConormalQuotientAtlasAlong d Q atlas φ)
    (h' : isConormalQuotientAtlasAlong d Q' atlas' φ') :
    Nonempty ((atlas ≫ φ.left) ≅ (atlas' ≫ φ'.left)) := by
  let C : Over U := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
  let T : Over U := Over.mk C.hom
  let x : T ⟶ C := Over.homMk (𝟙 C.left) (Category.id_comp C.hom)
  let G : Over U := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter V
  letI : ModObj G C := conormalTranslationAction d
  obtain ⟨triv₁, e₁, hπ₁, hγ₁, hε₁, ⟨i₁⟩⟩ := h.trivialTorsor T x
  obtain ⟨triv₂, e₂, hπ₂, hγ₂, hε₂, ⟨i₂⟩⟩ := h'.trivialTorsor T x
  have j := quotientStack_sliceExtension_mk_iso_of_trivializations T x triv₁ triv₂ e₁ e₂
    hπ₁ hπ₂ hγ₁ hγ₂ hε₁ hε₂
  exact ⟨strongTrans_iso_of_schemeStack_id (atlas ≫ φ.left) (atlas' ≫ φ'.left) (i₁ ≪≫ j ≪≫ i₂.symm)⟩

/-- The 2-isomorphism form of `nonempty_iso_of_isConormalQuotientAtlasAlong`. -/
noncomputable def strongTrans_iso_of_isConormalQuotientAtlasAlong
    {U : Scheme.{u}} {I V : QuasicoherentSheaf U} {d : I ⟶ V}
    {Q Q' : StackOver U}
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor}
    {atlas' : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q'.X.toSchPseudofunctor}
    {φ : StackOver.Hom Q (conormalTranslationQuotient d)}
    {φ' : StackOver.Hom Q' (conormalTranslationQuotient d)}
    (h : isConormalQuotientAtlasAlong d Q atlas φ)
    (h' : isConormalQuotientAtlasAlong d Q' atlas' φ') :
    (atlas ≫ φ.left) ≅ (atlas' ≫ φ'.left) :=
  (nonempty_iso_of_isConormalQuotientAtlasAlong h h').some

/-- The trivial torsor atlas of the conormal translation quotient satisfies the atlas condition,
with the identity as its witness morphism. -/
theorem quotientAtlasMap_isConormalQuotientAtlasAlong {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
    let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
    letI : GrpObj G := conormalTranslationGrpObjAdapter H
    letI : ModObj G cone := conormalTranslationAction d
    letI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
    letI : Smooth G.hom := (conormalGroup_smooth H hH).1
    letI : LocallyOfFiniteType G.hom := (conormalGroup_smooth H hH).2
    isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) (quotientAtlasMap G cone)
      (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) := by
  intro cone G
  letI : GrpObj G := conormalTranslationGrpObjAdapter H
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth H hH).1
  haveI : LocallyOfFiniteType G.hom := (conormalGroup_smooth H hH).2
  have hpoint : ∀ (T : Over U) (t : T ⟶ cone),
      ∃ (x : QuotientStackObj G cone T) (s : T ⟶ x.E), s ≫ x.π = 𝟙 T ∧ s ≫ x.eps = t ∧
        ((quotientAtlasMap G cone).app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left)) =
          SliceExtension.mk (F := quotientSlice G cone) T.hom x := by
    intro T t
    obtain ⟨Tl, Th, rfl⟩ : ∃ (Tl : Scheme.{0}) (h : Tl ⟶ U), T = Over.mk h :=
      ⟨T.left, T.hom, rfl⟩
    obtain ⟨f, hf, rfl⟩ : ∃ (f : Tl ⟶ cone.left) (hf : f ≫ cone.hom = Th), t = Over.homMk f hf :=
      ⟨t.left, Over.w t, Over.OverMorphism.ext rfl⟩
    subst hf
    obtain ⟨x, s, h1, h2, h3⟩ := quotientAtlasMap_point G cone f
    exact ⟨x, s, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · exact TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id _
  · obtain ⟨x, s, -, -, h3⟩ := quotientAtlasMap_point G cone (𝟙 cone.left)
    refine ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv cone.left
      (schemeStack U)).fullyFaithfulFunctor.preimageIso (eqToIso ?_)⟩
    change ((conormalTranslationQuotient d).toBase.app ⟨op cone.left⟩).toFunctor.obj
        (((quotientAtlasMap G cone).app ⟨op cone.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 cone.left)))) =
      ((schemeStackMap cone.hom).app ⟨op cone.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 cone.left)))
    rw [h3]
    rfl
  · intro _ _ _ T t point
    obtain ⟨x, s, h1, h2, h3⟩ := hpoint T t
    letI : ModObj G x.E := x.act
    haveI := x.isTorsor
    haveI : IsModHom G x.eps := x.isEquivariant
    letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
    haveI : IsModHom G (fppfTorsorSectionTrivializationIso (G := G) x.π s h1).hom :=
      fppfTorsorSectionTrivializationIso_isModHom (G := G) x.π s h1
    let i := fppfTorsorSectionTrivializationIso (G := G) x.π s h1
    have hm : (α_ G G T).inv ≫ (μ[G] ▷ T) ≫ i.hom = (G ◁ i.hom) ≫ γ[G, x.E] := by
      have h : γ[G, G ⊗ T] ≫ i.hom = (G ◁ i.hom) ≫ γ[G, x.E] := IsModHom.smul_hom
      rw [TauCeti.freeMod_smul] at h
      simpa only [Category.assoc] using h
    refine ⟨x, i.symm, ?_, ?_, ?_, ⟨eqToIso h3⟩⟩
    · rw [Iso.symm_hom, Iso.eq_inv_comp]
      exact fppfTorsorSectionTrivializationIso_hom_over (G := G) x.π s h1
    · have key : (G ◁ i.inv) ≫ (α_ G G T).inv ≫ (μ[G] ▷ T) ≫ i.hom = γ[G, x.E] := by
        rw [hm, ← MonoidalCategory.whiskerLeft_comp_assoc, i.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [Iso.symm_hom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        Iso.comp_inv_eq]
      simp only [Category.assoc]
      exact key.symm
    · have hi : i.hom = (G ◁ s) ≫ γ[G, x.E] := fppfTorsorSectionTrivializationIso_hom (G := G) x.π s h1
      have hε : γ[G, x.E] ≫ x.eps = (G ◁ x.eps) ≫ γ[G, cone] := IsModHom.smul_hom
      rw [Iso.symm_hom, Iso.eq_inv_comp, MonoidalCategory.id_tensorHom, hi, Category.assoc, hε,
        ← MonoidalCategory.whiskerLeft_comp_assoc, h2]

/-- The standard atlas of the conormal translation quotient, with the identity as its witness
morphism to the quotient. -/
theorem conormalTranslationQuotient_chartAtlas_identity {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
    ∃ (atlas : (schemeStack cone.left).toSchPseudofunctor ⟶
          (conormalTranslationQuotient d).X.toSchPseudofunctor),
      isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) atlas
        (𝟙 (StackOver.toOver (conormalTranslationQuotient d))) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) atlas ∧
      IsRepresentableWith (HoldsViaSome @Surjective) atlas := by
  intro cone
  let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter H
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth H hH).1
  haveI : LocallyOfFiniteType G.hom := (conormalGroup_smooth H hH).2
  have hrepr := quotientAtlasMap_isRepresentable G cone
  exact ⟨quotientAtlasMap G cone, quotientAtlasMap_isConormalQuotientAtlasAlong d hH,
    hrepr.1, hrepr.2⟩

/-- Right cancellation of a fibrewise equivalence: if `f ≫ e` is representable with `P` and
`e` is a fibrewise equivalence between endomorphisms of a stack, then `f` is representable
with `P`. -/
theorem isRepresentableWith_of_postcomp_fiberwiseEquiv {P : BaseHomProperty.{u}}
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y) (e : StackInGroupoids.Hom Y Z)
    (he : e.IsFiberwiseEquiv)
    (h : IsRepresentableWith P (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor)
      (f.vcomp e)) :
    IsRepresentableWith P (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor) f := by
  refine isRepresentableWith_of_comp_fullyFaithful f e Y.isGroupoid (fun T => ?_) h
  haveI : (e.app (.mk (op T))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).1 he T
  exact ⟨inferInstance, inferInstance⟩

/-- From `isConormalQuotientAtlas d Q atlas`, the atlas `atlas` is representable smooth and
surjective, provided the target `V` of `d` is finite locally free. -/
theorem isConormalQuotientAtlas_atlas_smooth_and_surjective
    {U : Scheme.{0}} {I V : QuasicoherentSheaf U} {d : I ⟶ V}
    (hV : Scheme.Modules.isFiniteLocallyFree U V.obj)
    {Q : StackOver U}
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor}
    (h : isConormalQuotientAtlas d Q atlas) :
    IsRepresentableWith (HoldsViaSome @Smooth) atlas ∧
      IsRepresentableWith (HoldsViaSome @Surjective) atlas := by
  obtain ⟨φ, hφ⟩ := isConormalQuotientAtlas_exists d Q atlas h
  have hstd := conormalTranslationQuotient_chartAtlas_identity d hV
  dsimp only at hstd
  obtain ⟨atlas0, hφ0, hs0, hj0⟩ := hstd
  have hidQ : Over.Hom.left (𝟙 (StackOver.toOver (conormalTranslationQuotient d)) :
      StackOver.Hom (conormalTranslationQuotient d) (conormalTranslationQuotient d)) =
      𝟙 (conormalTranslationQuotient d).X.toSchPseudofunctor := rfl
  have hr0 : (atlas0 ≫ Over.Hom.left (𝟙 (StackOver.toOver (conormalTranslationQuotient d)) :
      StackOver.Hom (conormalTranslationQuotient d) (conormalTranslationQuotient d))) ≅ atlas0 := by
    rw [hidQ]
    exact Pseudofunctor.StrongTrans.rightUnitor atlas0
  have iso : (atlas ≫ φ.left) ≅
      (atlas0 ≫ Over.Hom.left (𝟙 (StackOver.toOver (conormalTranslationQuotient d)) :
        StackOver.Hom (conormalTranslationQuotient d) (conormalTranslationQuotient d))) :=
    strongTrans_iso_of_isConormalQuotientAtlasAlong hφ hφ0
  have iso2 : (atlas ≫ φ.left) ≅ atlas0 := iso ≪≫ hr0
  constructor
  · exact isRepresentableWith_of_postcomp_fiberwiseEquiv atlas
      (φ.left : StackInGroupoids.Hom Q.X (conormalTranslationQuotient d).X) hφ.fiberwiseEquiv
      (isRepresentableWith_of_iso iso2.symm hs0)
  · exact isRepresentableWith_of_postcomp_fiberwiseEquiv atlas
      (φ.left : StackInGroupoids.Hom Q.X (conormalTranslationQuotient d).X) hφ.fiberwiseEquiv
      (isRepresentableWith_of_iso iso2.symm hj0)

end HodgeAtoms.Stack
