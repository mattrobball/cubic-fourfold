module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_independence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- In the universe lift of a fully faithful functor, isomorphic values come from isomorphic objects. -/
theorem nonempty_iso_of_catULift_map {C D : Cat.{0, 1}} (F : C ⟶ D) [F.toFunctor.Full] [F.toFunctor.Faithful]
    (a : C) (b : catULift.{1}.obj C)
    (h : Nonempty (@Iso (catULift.{1}.obj D) _ (ULiftHom.objUp.{1, 1} (F.toFunctor.obj a))
      ((catULift.{1}.map F).toFunctor.obj b))) :
    Nonempty (@Iso (catULift.{1}.obj C) _ (ULiftHom.objUp.{1, 1} a) b) := by
  obtain ⟨i⟩ := h
  let j : F.toFunctor.obj a ≅ F.toFunctor.obj (ULiftHom.objDown.{1, 1} b) :=
    (ULiftHom.down : ULiftHom.{1} D ⥤ D).mapIso i
  exact ⟨(ULiftHom.up : C ⥤ ULiftHom.{1} C).mapIso (F.toFunctor.preimageIso j)⟩

/-- Isomorphisms in a category and in its universe lift are the same. -/
theorem nonempty_iso_uliftHom_iff (X : Cat.{1, 1}) {a b : X} :
    Nonempty (@Iso (ULiftHom.{1} X) (@ULiftHom.category X X.str) a b) ↔ Nonempty (@Iso X X.str a b) :=
  ⟨fun h => ⟨(ULiftHom.down : ULiftHom.{1} X ⥤ X).mapIso h.some⟩,
    fun h => ⟨(ULiftHom.up : X ⥤ ULiftHom.{1} X).mapIso h.some⟩⟩

/-- Isomorphic objects are isomorphic in the universe lift. -/
theorem nonempty_iso_objUp {C : Cat.{0, 1}} {a b : C} (h : Nonempty (a ≅ b)) :
    Nonempty (@Iso (catULift.{1}.obj C) _ (ULiftHom.objUp.{1, 1} a) (ULiftHom.objUp.{1, 1} b)) :=
  ⟨(ULiftHom.up : C ⥤ ULiftHom.{1} C).mapIso h.some⟩

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The node of the glued curves in one presentation of the universal curve is the node in any other. -/
theorem OneNodeCutGluing.IsNode.transport {G : OneNodeCutGluing Y i₁ i₂ e x y g}
    {hM : IsDeligneMumford M(Y,k,β).X} {U U' : StableMapMarkedCotangentPresentation Y k β hM}
    {ν' : StackInGroupoids.Hom Q.X U'.U} (h : G.IsNode U' ν') (φ : StackInGroupoids.Hom U.U U'.U)
    (hφ : φ.IsFiberwiseEquiv) (h₁ : Cell(U.U,M(Y,k,β).X;φ.vcomp U'.π,U.π))
    (h₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := sliceExtension (tautologicalCurve Y k β).1) (G := U'.U.toSchPseudofunctor.comp catULift.{1}))
      (U.eU ≫ liftStrongTrans.{1} φ) U'.eU))
    (ν : StackInGroupoids.Hom Q.X U.U) (hν : Cell(Q.X,U'.U;ν.vcomp φ,ν')) : G.IsNode U ν := by
  let _ := degreeStableMapProperty_isClosed Y k β
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  obtain ⟨hν⟩ := hν
  refine G.isNode_of_point U ν ?_ fun T z ξ hξ s hs hs' => ?_
  · obtain ⟨c⟩ := h.nonempty_iso
    exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ν h₁.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) ν φ U'.π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hν U'.π ≪≫ c⟩
  · obtain ⟨c⟩ := (nonempty_iso_uliftHom_iff ((U'.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩)).1
      (h.point T z ξ hξ s hs hs')
    let pt := SliceExtension.mk (F := (tautologicalCurve Y k β).1) T.hom
        (tautologicalCurvePoint Y k β T (ULiftHom.objUp.{1, 1} ξ) s hs)
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hφ T.left
    refine (nonempty_iso_uliftHom_iff ((U.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩)).2
      (nonempty_iso_of_catULift_map (φ.app ⟨op T.left⟩) (at(ν,T.left).obj z)
      ((U.eU.app ⟨op T.left⟩).toFunctor.obj pt) ?_)
    obtain ⟨c₁⟩ := nonempty_iso_objUp
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hν ⟨op T.left⟩)).app z⟩
    exact ⟨c₁ ≪≫ c ≪≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h₂ ⟨op T.left⟩)).app pt).symm⟩

/-- **The class of a chosen node in a given smoothing family.** The virtual class of the stable maps with a chosen
node is computed by every presentation of the universal curve and every smoothing family that contains it. -/
theorem OneNodeCutGluing.IsNodeClass.exists_of_ambient {G : OneNodeCutGluing Y i₁ i₂ e x y g} {m : ℤ}
    {c : rationalChowGroup Q.X m} (h : G.IsNodeClass c) (hM : IsSeparatedDMFiniteType M(Y,k,β))
    (U : StableMapMarkedCotangentPresentation Y k β hM.1)
    (hC : IsSeparatedDMFiniteType ⟨U.U, U.π.vcomp M(Y,k,β).toBase⟩)
    (π : StackOver.Hom ⟨U.U, U.π.vcomp M(Y,k,β).toBase⟩ M(Y,k,β)) (hπ : π.left = U.π)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (A : GWSmoothingAmbient π) :
    let Z := StackOver.twoFibreProduct A.toTotal A.inc
    let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hC A.inc A.toTotal
    ∃ (hQ : IsSeparatedDMFiniteType Q) (u : StackOver.Hom Q Z)
      (_ : G.IsNode U (u.left.vcomp (StackOver.twoFibreProductFst A.toTotal A.inc).left))
      (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = m),
      c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
        (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _
          (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass Y k β d)))) := by
  intro Z hZ
  obtain ⟨hM', hQ, U', ν', hν', hC', π', hπ', flat', one', A', u', ⟨hu'⟩, uf, u₀, d, hd, hc⟩ := h.exists_data
  obtain ⟨φ, hφ, ⟨e₁⟩, e₂⟩ := trrPresentation_equiv_eU Y k β hM.1 U U'
  let C : StackOver S₀ := ⟨U.U, U.π.vcomp M(Y,k,β).toBase⟩
  let C' : StackOver S₀ := ⟨U'.U, U'.π.vcomp M(Y,k,β).toBase⟩
  have hb : φ.vcomp C'.toBase = C.toBase := hom_schemeStack_eq_of_iso
    ((Bicategory.associator (B := SchPseudofunctor.{0}) φ U'.π M(Y,k,β).toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁ M(Y,k,β).toBase)
  let eC : StackOver.Hom C C' := Over.homMk φ hb
  have hcell : Cell(C.X,M(Y,k,β).X;eC.left.vcomp π'.left,π.left) := by
    rw [hπ, hπ']
    exact ⟨e₁⟩
  obtain ⟨At, q, qe, ⟨c₃⟩, qf, q₀, qE⟩ := exists_transported_ambient hC hC' eC hφ hcell A'
    (d + ((1 : ℕ) : ℤ))
  obtain ⟨hZt, t, tp, te, ⟨tι⟩, tG⟩ := gwSmoothingAmbient_refinedGysin_independent hC hM A At hZ
  have te' := (StackInGroupoids.Hom.isFiberwiseEquiv_iff t.left).2 te
  obtain ⟨-, tf, t₀⟩ := equiv_isProper_flat_pureDimensionZero hZ hZt t te'
  let hZ' := twoFibreProduct_dmFiniteType A'.nodesDM A'.totalDM hC' A'.inc A'.toTotal
  obtain ⟨u₁, ⟨c₁⟩, u₁f, u₁₀, H₁⟩ := exists_flat_lift_of_equiv hQ hZt hZ' q qe qf q₀ u' uf u₀
  obtain ⟨u, ⟨c₂⟩, u₂f, u₂₀, H₂⟩ := exists_flat_lift_of_equiv hQ hZ hZt t te' tf t₀ u₁ u₁f u₁₀
  refine ⟨hQ, u, ?_, u₂f, u₂₀, d, hd, ?_⟩
  · refine hν'.transport φ hφ ⟨e₁⟩ e₂ _ ?_
    let fA := (StackOver.twoFibreProductFst A.toTotal A.inc).left
    let fT := (StackOver.twoFibreProductFst At.toTotal At.inc).left
    let fA' := (StackOver.twoFibreProductFst A'.toTotal A'.inc).left
    exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left tι.symm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) u.left t.left fT).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ fT) φ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) u₁.left fT φ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u₁.left c₃.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u₁.left q.left fA').symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁ fA' ≪≫ hu'⟩
  · let v := virtualFundamentalClass Y k β d
    let a := rationalChowFlatPullback hC hM π flat 1 one d v
    let a' := rationalChowFlatPullback hC' hM π' flat' 1 one' d v
    have h₃ := H₁ _ _ _ (qE a' a fun f z =>
      flatPullback_comp_of_cell hC hC' hM eC π' π f flat' flat 0 1 1 z one' one hcell rfl d _ rfl v a' HEq.rfl)
    have h₄ := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hZ hZt t te tp tf t₀ _
      (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _ a)
    have h₅ := H₂ _ _ (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _ a)
      ((heq_of_eq (congrArg _ (tG _ a).symm)).trans ((rationalChowReindex_heq _ _).symm.trans (heq_of_eq h₄)))
    rw [hc]
    exact eq_of_heq ((rationalChowReindex_heq _ _).trans ((h₅.trans h₃).symm.trans (rationalChowReindex_heq _ _).symm))

end HodgeAtoms
