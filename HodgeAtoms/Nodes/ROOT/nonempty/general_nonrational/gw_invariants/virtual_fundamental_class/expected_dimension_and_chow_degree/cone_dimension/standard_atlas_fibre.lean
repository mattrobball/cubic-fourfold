module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_trivialization
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.total_space_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Fibres of the trivial torsor atlas of a conormal translation quotient -/

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The fibre of the trivial torsor atlas `h_P ⟶ [P/G]` over a test object is represented by the
total space of a torsor over the structure map of that object. -/
theorem quotientAtlasMap_exists_spaceRep_torsor {S : Scheme.{u}} (G P : Over S) [GrpObj G]
    [IsAffineHom G.hom] [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [ModObj G P] (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (quotientStackOver G P).X.toSchPseudofunctor) :
    ∃ (Q : QuotientStackObj G P (Over.mk (SliceExtension.g
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))))
      (R : SpaceRep (quotientAtlasMap G P) t) (e : R.space ≅ yoneda.obj Q.E.left),
      e.inv ≫ R.toBase = yoneda.map Q.π.left := by
  obtain ⟨πP, -, hrep, -⟩ := quotientPointRep G P
  -- the torsor of the atlas map at the identity has the identity as a section
  have conv : ∀ {B B' : Over S} (h : B' = B) (Q : QuotientStackObj G P B) {Z : Scheme.{u}}
      (σ : Z ⟶ Q.E.left), ∃ s : Z ⟶ (h ▸ Q).E.left,
        s ≫ (h ▸ Q).π.left = σ ≫ Q.π.left ≫ eqToHom (congrArg (fun W : Over S => W.left) h.symm) ∧
        s ≫ (h ▸ Q).eps.left = σ ≫ Q.eps.left := by
    intro B B' h Q Z σ
    subst h
    exact ⟨σ, by simp, rfl⟩
  obtain ⟨σ, hσπ, hσε⟩ := quotientAtlasMap_section G P
  obtain ⟨s, hsπ, hsε⟩ := conv
    (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq
      (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 P.left))))).symm
    (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 P.left)))).1.fiber σ
  obtain ⟨R₀, e₀, hsrc, hbase⟩ := hrep P.left (quotientAtlasMap G P)
  have hz₁ : R₀.toSource.app (op P.left) (e₀.inv.app (op P.left) s) = 𝟙 P.left := by
    have h := congrArg (fun φ => φ.app (op P.left) s) hsrc
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans (hsε.trans hσε)
  have hz₂ : R₀.toBase.app (op P.left) (e₀.inv.app (op P.left) s) = 𝟙 P.left := by
    have h := congrArg (fun φ => φ.app (op P.left) s) hbase
    simp only [NatTrans.comp_app, yoneda_map_app] at h
    exact h.trans (hsπ.trans hσπ)
  obtain ⟨i⟩ := nonempty_iso_of_spaceRep_point πP (quotientAtlasMap G P) R₀
    (e₀.inv.app (op P.left) s) hz₁ hz₂
  obtain ⟨R, e, -, hRbase⟩ := hrep T t
  have ρ := (Pseudofunctor.StrongTrans.rightUnitor πP).trans i
  have τ := Pseudofunctor.StrongTrans.rightUnitor t
  exact ⟨_, spaceRep_transport ρ τ (fun _ => Functor.FullyFaithful.id _) R, e, hRbase⟩

/-- Over an algebraically closed field `K`, every fibre of the trivial torsor atlas of the
conormal translation quotient has dimension equal to the rank of `V` at the image of the closed
point of `Spec K` in `U`. -/
theorem hasSpaceDimensionAt_fibre_quotientAtlasMap {U : Scheme.{0}}
    {I V : QuasicoherentSheaf U} (d : I ⟶ V) (hV : Scheme.Modules.isFiniteLocallyFree U V.obj)
    {K : Type} [Field K] [IsAlgClosed K] :
    let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
    let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
    letI : GrpObj G := conormalTranslationGrpObjAdapter V
    letI : ModObj G cone := conormalTranslationAction d
    letI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
    letI : Smooth G.hom := (conormalGroup_smooth V hV).1
    letI : LocallyOfFiniteType G.hom := (conormalGroup_smooth V hV).2
    ∀ (t : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
        (quotientStackOver G cone).X.toSchPseudofunctor)
      (R : SpaceRep (quotientAtlasMap G cone) t)
      (ξ : R.space.obj (op (Spec (CommRingCat.of K)))),
      HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩)
        (FiniteLocallyFreeSheaf.rank (⟨V.obj, hV⟩ : FiniteLocallyFreeSheaf U)
          ((SliceExtension.g ((t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
              ⟨⟨𝟙 _⟩⟩))).base (IsLocalRing.closedPoint K))) := by
  intro cone G
  letI : GrpObj G := conormalTranslationGrpObjAdapter V
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth V hV).1
  haveI : LocallyOfFiniteType G.hom := (conormalGroup_smooth V hV).2
  intro t R ξ
  obtain ⟨Q, R₁, e, -⟩ :=
    quotientAtlasMap_exists_spaceRep_torsor G cone (Spec (CommRingCat.of K)) t
  let g : Spec (CommRingCat.of K) ⟶ U :=
    SliceExtension.g ((t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
        ⟨⟨𝟙 _⟩⟩))
  -- the torsor over the field has a section
  letI : ModObj G Q.E := Q.act
  haveI := Q.isTorsor
  have hπsm : Smooth Q.π.left := fppfTorsor_smooth (G := G) Q.π
  have hπsurj : Surjective Q.π.left := Q.isTorsor.isSurjective
  obtain ⟨s, hs⟩ : ∃ s : Spec (CommRingCat.of K) ⟶ Q.E.left, s ≫ Q.π.left = 𝟙 _ := by
    have : LocallyOfFiniteType Q.π.left := inferInstance
    let f : Q.E.left ⟶ Spec (CommRingCat.of K) := Q.π.left
    have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType Q.π.left)
    have : JacobsonSpace Q.E.left := LocallyOfFiniteType.jacobsonSpace f
    have : Nonempty Q.E.left := by
      obtain ⟨y, -⟩ := Q.π.left.surjective (IsLocalRing.closedPoint K)
      exact ⟨y⟩
    have hne : (closedPoints Q.E.left).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have := closure_closedPoints (X := Q.E.left)
      rw [h, closure_empty] at this
      exact Set.empty_ne_univ this
    obtain ⟨p, hp⟩ := hne
    exact ⟨((pointEquivClosedPoint f).symm ⟨p, hp⟩).1, ((pointEquivClosedPoint f).symm ⟨p, hp⟩).2⟩
  let T : Over U := Over.mk g
  let s' : T ⟶ Q.E := Over.homMk s (by
    rw [← Over.w Q.π]
    change s ≫ Q.π.left ≫ g = g
    rw [← Category.assoc, hs, Category.id_comp])
  have hs' : s' ≫ Q.π = 𝟙 T := Over.OverMorphism.ext hs
  have triv : Q.E.left ≅ pullback G.hom g :=
    ((Over.forget U).mapIso (fppfTorsorSectionTrivializationIso (G := G) Q.π s' hs')).symm
  -- the group scheme is the total space of the dual bundle
  let EG : FiniteLocallyFreeSheaf U := ⟨V.obj, hV⟩
  let ED := FiniteLocallyFreeSheaf.dual EG
  let qcIso : V ≅ (FiniteLocallyFreeSheaf.toQuasicoherent U).obj ED.dual :=
    (FiniteLocallyFreeSheaf.toQuasicoherent U).mapIso (FiniteLocallyFreeSheaf.evalIso EG)
  let specIso : (relativeSpec U).obj (op ((symmetricAlgebra U).obj V)) ≅
      (totalSpaceScheme U).obj ED :=
    ((relativeSpec U).mapIso (((symmetricAlgebra U).mapIso qcIso).op)).symm
  let isoO : G ≅ (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj ED) :=
    (MorphismProperty.Over.forget _ _ U).mapIso specIso
  haveI hiso : IsIso isoO.hom.left := ((Over.forget U).mapIso isoO).isIso_hom
  have h1 : IsPullback isoO.hom.left G.hom ((totalSpaceScheme U).obj ED).hom (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w isoO.hom⟩
  have sq := (IsPullback.of_hasPullback G.hom g).paste_horiz h1
  rw [Category.comp_id] at sq
  have chg : pullback G.hom g ≅ pullback ((totalSpaceScheme U).obj ED).hom g := sq.isoPullback
  let E' : FiniteLocallyFreeSheaf (Spec (CommRingCat.of K)) :=
    (FiniteLocallyFreeSheaf.pullback g).obj ED
  let bc : ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E').left ≅
      pullback ((totalSpaceScheme U).obj ED).hom g :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso
      ((totalSpaceSchemeBaseChangeIso g).app ED)
  let tot : Q.E.left ≅ ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E').left :=
    triv ≪≫ chg ≪≫ bc.symm
  -- compare the two representations of the fibre
  obtain ⟨θ, hθ, -⟩ := exists_spaceRep_iso_of_fibre_equiv
    (𝟙 (TauCeti.Stack.twoFiberProduct.{1, 0} (quotientAtlasMap G cone) t))
    (fun _ => by
      change (𝟭 _).IsEquivalence
      infer_instance) R₁ R
  let cmp : yoneda.obj ((totalSpaceScheme (Spec (CommRingCat.of K))).obj E').left ≅ R.space :=
    (yoneda.mapIso tot).symm ≪≫ e.symm ≪≫ asIso θ
  have h := hasSpaceDimensionAt_of_presheaf_iso cmp
    (cmp.inv.app (op (Spec (CommRingCat.of K))) ξ)
    (hasSpaceDimensionAt_totalSpaceScheme_spec_field E' _)
  have hx : cmp.hom.app (op (Spec (CommRingCat.of K)))
      (cmp.inv.app (op (Spec (CommRingCat.of K))) ξ) = ξ := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, cmp.inv_hom_id]
    rfl
  have hr : E'.rank (IsLocalRing.closedPoint K) = EG.rank (g.base (IsLocalRing.closedPoint K)) := by
    exact (FiniteLocallyFreeSheaf.rank_pullback_apply g ED (IsLocalRing.closedPoint K)).trans
      (FiniteLocallyFreeSheaf.rank_dual_apply EG _)
  rw [hx, hr] at h
  exact h

/-- Every fibre of a conormal quotient atlas over a geometric point `y` of the quotient has
dimension equal to the rank of `V` at the point of `U` under any point of the cone lifting
`y`. -/
theorem hasSpaceDimensionAt_fibre_of_isConormalQuotientAtlas {U : Scheme.{0}}
    {I V : QuasicoherentSheaf U} {d : I ⟶ V} (hV : Scheme.Modules.isFiniteLocallyFree U V.obj)
    {Q : StackOver U}
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor}
    (hQ : isConormalQuotientAtlas d Q atlas)
    {K : Type} [Field K] [IsAlgClosed K]
    (y : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
      Q.X.toSchPseudofunctor)
    (R : SpaceRep atlas y) (ξ : R.space.obj (op (Spec (CommRingCat.of K))))
    (x : Spec (CommRingCat.of K) ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left)
    (hx : Nonempty ((atlas.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶
          ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left)) from ⟨⟨x⟩⟩) ≅
      (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
          ⟨⟨𝟙 _⟩⟩))) :
    HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩)
      (FiniteLocallyFreeSheaf.rank (⟨V.obj, hV⟩ : FiniteLocallyFreeSheaf U)
        ((x ≫ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.hom).base
          (IsLocalRing.closedPoint K))) := by
  obtain ⟨φ, hφ⟩ := isConormalQuotientAtlas_exists d Q atlas hQ
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
  let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
  letI : GrpObj G := conormalTranslationGrpObjAdapter V
  letI : ModObj G cone := conormalTranslationAction d
  haveI : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
  haveI : Smooth G.hom := (conormalGroup_smooth V hV).1
  haveI : LocallyOfFiniteType G.hom := (conormalGroup_smooth V hV).2
  have hφ0 := quotientAtlasMap_isConormalQuotientAtlasAlong d hV
  let atlas0 : (schemeStack cone.left).toSchPseudofunctor ⟶
      (quotientStackOver G cone).X.toSchPseudofunctor := quotientAtlasMap G cone
  have ρ : atlas ≫ φ.left ≅ atlas0 :=
    strongTrans_iso_of_isConormalQuotientAtlasAlong hφ hφ0 ≪≫
      Pseudofunctor.StrongTrans.rightUnitor atlas0
  let y' : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
      (quotientStackOver G cone).X.toSchPseudofunctor := y ≫ φ.left
  have hk : ∀ b : Scheme.{0}ᵒᵖ, (φ.left.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
    have := (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff φ.left).1
      hφ.fiberwiseEquiv b.unop
    exact Functor.FullyFaithful.ofFullyFaithful _
  let R' : SpaceRep atlas0 y' := spaceRep_transport ρ (Iso.refl y') hk R
  have h := hasSpaceDimensionAt_fibre_quotientAtlasMap d hV (K := K) y' R' ξ
  have hg : SliceExtension.g ((y'.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
        ⟨⟨𝟙 _⟩⟩)) = x ≫ cone.hom := by
    obtain ⟨hx⟩ := hx
    let κ : Scheme.{0}ᵒᵖ := op (Spec (CommRingCat.of K))
    let px : (schemeStack cone.left).toSchPseudofunctor.obj ⟨κ⟩ :=
      (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ cone.left)) from ⟨⟨x⟩⟩)
    have j : (y'.app ⟨κ⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from
            ⟨⟨𝟙 _⟩⟩) ≅ (atlas0.app ⟨κ⟩).toFunctor.obj px :=
      (φ.left.app ⟨κ⟩).toFunctor.mapIso hx.symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨κ⟩)).app px
    obtain ⟨o⟩ := hφ0.overBase
    have o' := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp o ⟨κ⟩)).app px
    have h1 := ((quotientStackOver G cone).toBase.app ⟨κ⟩).toFunctor.mapIso j
    have h2 := h1 ≪≫ o'
    have h3 := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) h2.hom
    exact h3
  rw [hg] at h
  exact h

end HodgeAtoms.Stack
